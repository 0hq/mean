// Mean v0: a beta-only Calculus of Constructions checker (C++17).
#include <algorithm>
#include <cerrno>
#include <chrono>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <new>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace mean {

constexpr std::size_t SOURCE_LIMIT = 2000000;
constexpr std::size_t SCOPE_LIMIT = 160;
constexpr std::size_t OUTPUT_LIMIT = 2000000;
// Bound the native call stack even if --depth is raised.
constexpr unsigned NATIVE_DEPTH_LIMIT = 512;
constexpr std::uint32_t ARENA_LIMIT = 4000000;
using Id = std::uint32_t;
constexpr Id NONE = 0;

struct ResourceLimit : std::runtime_error {
    using std::runtime_error::runtime_error;
};
struct Invalid : std::runtime_error {
    Id proves;
    explicit Invalid(const char* message, Id p = NONE)
        : std::runtime_error(message), proves(p) {}
};

std::uint32_t add_checked(std::uint32_t a, std::uint32_t b) {
    if (a > std::numeric_limits<std::uint32_t>::max() - b)
        throw ResourceLimit("integer limit reached");
    return a + b;
}

enum class Tag : std::uint8_t { Prop, Type, Var, App, Lam, Pi };
struct Node {
    Id a;
    Id b;
    Tag tag;
    bool operator==(const Node& other) const noexcept {
        return tag == other.tag && a == other.a && b == other.b;
    }
};
struct NodeHash {
    std::size_t operator()(const Node& n) const noexcept {
        // Unsigned arithmetic wraps; equality still compares all fields.
        std::uint64_t x = static_cast<std::uint64_t>(n.a) *
                          0x9e3779b185ebca87ULL;
        x ^= static_cast<std::uint64_t>(n.b) * 0xc2b2ae3d27d4eb4fULL;
        x ^= static_cast<std::uint64_t>(n.tag) * 0x165667b19e3779f9ULL;
        return static_cast<std::size_t>(x ^ (x >> 32));
    }
};

// IDs, never references, survive vector growth. Every node is immutable and
// interned by its complete structure, so ID equality is structural equality.
class Arena {
    std::vector<Node> nodes_;
    std::unordered_map<Node, Id, NodeHash> index_;
public:
    Id prop;
    Id type;
    explicit Arena(std::uint32_t limit = ARENA_LIMIT) : limit_(limit) {
        nodes_.push_back({0, 0, Tag::Prop}); // ID zero is reserved for absence.
        prop = make(Tag::Prop);
        type = make(Tag::Type);
    }
    Id make(Tag tag, Id a = 0, Id b = 0) {
        Node key{a, b, tag};
        auto found = index_.find(key);
        if (found != index_.end()) return found->second;
        if (nodes_.size() > limit_)
            throw ResourceLimit("arena node limit reached");
        Id id = static_cast<Id>(nodes_.size());
        nodes_.push_back(key);
        index_.emplace(key, id);
        return id;
    }
    Node get(Id id) const { return nodes_.at(id); }
private:
    std::uint32_t limit_;
};

struct Budget {
    std::uint64_t remaining;
    unsigned depth;
    unsigned until_clock = 1024;
    std::chrono::steady_clock::time_point start =
        std::chrono::steady_clock::now();
    double seconds;
    void tick(unsigned d = 0) {
        if (!remaining || d > depth || d > NATIVE_DEPTH_LIMIT)
            throw ResourceLimit("step or nesting limit reached");
        --remaining;
        if (--until_clock == 0) {
            until_clock = 1024;
            auto elapsed = std::chrono::steady_clock::now() - start;
            if (std::chrono::duration<double>(elapsed).count() > seconds)
                throw ResourceLimit("time limit reached");
        }
    }
};

using Context = std::vector<Id>;

class Kernel {
    Arena& arena;
    Budget& budget;
    Id shift(Id t, std::uint32_t amount, std::uint32_t cutoff = 0,
             unsigned depth = 0) {
        budget.tick(depth);
        if (!amount) return t;
        Node n = arena.get(t);
        if (n.tag == Tag::Var)
            return n.a >= cutoff
                ? arena.make(Tag::Var, add_checked(n.a, amount)) : t;
        if (n.tag == Tag::Prop || n.tag == Tag::Type) return t;
        Id a = shift(n.a, amount, cutoff, depth + 1);
        auto bound = static_cast<std::uint32_t>(
            n.tag == Tag::Lam || n.tag == Tag::Pi);
        Id b = shift(n.b, amount, add_checked(cutoff, bound), depth + 1);
        return arena.make(n.tag, a, b);
    }
    Id substitute(Id t, Id value, std::uint32_t level = 0, unsigned depth = 0) {
        budget.tick(depth);
        Node n = arena.get(t);
        if (n.tag == Tag::Var) {
            if (n.a == level) return shift(value, level);
            return n.a > level ? arena.make(Tag::Var, n.a - 1) : t;
        }
        if (n.tag == Tag::Prop || n.tag == Tag::Type) return t;
        Id a = substitute(n.a, value, level, depth + 1);
        auto bound = static_cast<std::uint32_t>(
            n.tag == Tag::Lam || n.tag == Tag::Pi);
        Id b = substitute(n.b, value, add_checked(level, bound), depth + 1);
        return arena.make(n.tag, a, b);
    }
    Id whnf(Id t, unsigned depth = 0) {
        while (true) {
            budget.tick(depth);
            Node n = arena.get(t);
            if (n.tag != Tag::App) return t;
            Id f = whnf(n.a, depth + 1);
            Node fn = arena.get(f);
            if (fn.tag != Tag::Lam) return arena.make(Tag::App, f, n.b);
            t = substitute(fn.b, n.b);
        }
    }
    bool equal(Id a, Id b, unsigned depth = 0) {
        budget.tick(depth);
        if (a == b) return true;
        a = whnf(a, depth);
        b = whnf(b, depth);
        Node x = arena.get(a), y = arena.get(b);
        if (x.tag != y.tag) return false;
        if (x.tag == Tag::Prop || x.tag == Tag::Type || x.tag == Tag::Var)
            return a == b;
        return equal(x.a, y.a, depth + 1) && equal(x.b, y.b, depth + 1);
    }
    Id sort(Id t, Context& context, unsigned depth = 0) {
        Id s = whnf(infer(t, context, depth + 1), depth + 1);
        if (s != arena.prop && s != arena.type)
            throw Invalid("binder/axiom annotation is not a type");
        return s;
    }
    Id infer(Id t, Context& context, unsigned depth = 0) {
        budget.tick(depth);
        Node n = arena.get(t);
        if (n.tag == Tag::Prop) return arena.type;
        if (n.tag == Tag::Type) throw Invalid("Type has no type");
        if (n.tag == Tag::Var) {
            if (n.a >= context.size()) throw Invalid("unbound variable");
            return shift(context[context.size() - 1 - n.a],
                         add_checked(n.a, 1));
        }
        if (n.tag == Tag::Pi || n.tag == Tag::Lam) {
            sort(n.a, context, depth + 1);
            context.push_back(n.a);
            // A failure unwinds the check; this context is not reused.
            if (n.tag == Tag::Pi) {
                Id result = sort(n.b, context, depth + 1);
                context.pop_back();
                return result;
            }
            Id bt = infer(n.b, context, depth + 1);
            context.pop_back();
            Id result = arena.make(Tag::Pi, n.a, bt);
            sort(result, context, depth + 1);
            return result;
        }
        if (n.tag == Tag::App) {
            // Reduce inferred types, never arbitrary input.
            Id ft = whnf(infer(n.a, context, depth + 1), depth + 1);
            Node fn = arena.get(ft);
            if (fn.tag != Tag::Pi)
                throw Invalid("application of a non-function");
            Id at = infer(n.b, context, depth + 1);
            if (!equal(at, fn.a, depth + 1))
                throw Invalid("function argument has the wrong type");
            return substitute(fn.b, n.b);
        }
        throw Invalid("unknown term constructor");
    }
public:
    Kernel(Arena& a, Budget& b) : arena(a), budget(b) {}
    void validate_context(const Context& context) {
        Context prefix;
        for (Id a : context) {
            sort(a, prefix);
            prefix.push_back(a);
        }
    }
    void validate_claim(Id claim, const Context& assumptions) {
        validate_context(assumptions);
        Context context = assumptions;
        if (sort(claim, context) != arena.prop)
            throw Invalid("claim is a type/kind, not a proposition");
    }
    void check(Id term, Id claim, const Context& assumptions) {
        // As in mean.py, the claim is validated a second time during check.
        validate_claim(claim, assumptions);
        Context context = assumptions;
        Id inferred = infer(term, context);
        if (!equal(inferred, claim))
            throw Invalid("proof establishes a different statement", inferred);
    }
};

struct Build {
    Id term;
    Context context;
    std::size_t open_scopes;
};
Build build(Arena& arena, const std::string& source,
            const Context& initial = {}) {
    std::vector<std::size_t> pairs(source.size(), source.size()), openings;
    for (std::size_t i = 0; i < source.size(); ++i) {
        if (source[i] == '[') openings.push_back(i);
        else if (source[i] == ']' && !openings.empty()) {
            pairs[openings.back()] = i;
            openings.pop_back();
        }
    }
    struct Frame { std::vector<Id> stack; Id annotation; };
    Context tape = initial;
    std::vector<Id> stack;
    std::vector<Frame> frames;
    // At most SOURCE_LIMIT head movements, so int64_t cannot overflow.
    std::int64_t head = 0;
    for (std::size_t i = 0; i < source.size(); ++i) {
        switch (source[i]) {
        case '+': stack.push_back(arena.prop); break;
        case '>': ++head; break;
        case '<': --head; break;
        case '.':
            if (!tape.empty()) {
                auto n = static_cast<std::int64_t>(tape.size());
                auto index = static_cast<Id>(n - 1 - ((head % n + n) % n));
                stack.push_back(arena.make(Tag::Var, index));
            }
            break;
        case '[':
            if (stack.empty()) { i = pairs[i]; break; }
            if (tape.size() >= SCOPE_LIMIT)
                throw ResourceLimit("scope depth limit reached");
            {
                Id a = stack.back();
                stack.pop_back();
                frames.push_back({std::move(stack), a});
                tape.push_back(a);
                stack = {};
            }
            break;
        case ']':
            if (!frames.empty()) {
                Id body = stack.empty() ? arena.make(Tag::Var, 0)
                                        : stack.back();
                Frame frame = std::move(frames.back());
                frames.pop_back();
                tape.pop_back();
                stack = std::move(frame.stack);
                stack.push_back(arena.make(Tag::Lam, frame.annotation, body));
            }
            break;
        case '-':
            if (!stack.empty()) {
                Node n = arena.get(stack.back());
                if (n.tag == Tag::Lam)
                    stack.back() = arena.make(Tag::Pi, n.a, n.b);
            }
            break;
        case ',':
            if (stack.size() >= 2) {
                Id a = stack.back(); stack.pop_back();
                Id f = stack.back(); stack.pop_back();
                stack.push_back(arena.make(Tag::App, f, a));
            }
            break;
        }
    }
    return {stack.empty() ? NONE : stack.back(), std::move(tape),
            frames.size()};
}

// A single output budget covers all assumptions, the claim, and proof_proves.
void append_bounded(std::string& out, const std::string& s, std::size_t& left) {
    if (s.size() > left) throw ResourceLimit("output size limit reached");
    left -= s.size();
    out += s;
}
void pretty_into(const Arena& arena, Id t, unsigned names, unsigned depth,
                 std::string& out, std::size_t& left) {
    if (depth > 100) { append_bounded(out, "\xe2\x80\xa6", left); return; }
    Node n = arena.get(t);
    if (n.tag == Tag::Prop || n.tag == Tag::Type) {
        append_bounded(out, n.tag == Tag::Prop ? "Prop" : "Type", left);
        return;
    }
    if (n.tag == Tag::Var) {
        append_bounded(out, n.a < names ? "x" + std::to_string(names - 1 - n.a)
                                        : "@" + std::to_string(n.a), left);
        return;
    }
    if (n.tag == Tag::App) {
        append_bounded(out, "(", left);
        pretty_into(arena, n.a, names, depth + 1, out, left);
        append_bounded(out, " ", left);
        pretty_into(arena, n.b, names, depth + 1, out, left);
    } else {
        append_bounded(out,
                       std::string(n.tag == Tag::Lam ? "(fun x" : "(forall x") +
                       std::to_string(names) + " : ", left);
        pretty_into(arena, n.a, names, depth + 1, out, left);
        append_bounded(out, n.tag == Tag::Lam ? " => " : ", ", left);
        pretty_into(arena, n.b, names + 1, depth + 1, out, left);
    }
    append_bounded(out, ")", left);
}
std::string pretty(const Arena& arena, Id t, unsigned names,
                   std::size_t& left) {
    std::string out;
    pretty_into(arena, t, names, 0, out, left);
    return out;
}

unsigned utf8_length(unsigned c) {
    if (c < 0x80) return 1;
    if (c >= 0xc2 && c <= 0xdf) return 2;
    if (c >= 0xe0 && c <= 0xef) return 3;
    if (c >= 0xf0 && c <= 0xf4) return 4;
    return 0;
}

bool utf8_continuation(unsigned lead, unsigned byte, unsigned position) {
    if ((byte & 0xc0) != 0x80) return false;
    if (position != 1) return true;
    return !((lead == 0xe0 && byte < 0xa0) ||
             (lead == 0xed && byte >= 0xa0) ||
             (lead == 0xf0 && byte < 0x90) ||
             (lead == 0xf4 && byte >= 0x90));
}

// Decode incrementally and apply universal newline translation before counting.
// Only instruction characters are retained; all other Unicode is ignored.
std::string read_source(const std::string& path) {
    errno = 0;
    std::ifstream file(path, std::ios::binary);
    if (!file)
        throw std::runtime_error("cannot open file: " + path + ": " +
                                 std::strerror(errno));
    if (std::filesystem::is_directory(path))
        throw std::runtime_error("is a directory: " + path);
    std::string result;
    std::size_t count = 0;
    bool previous_cr = false;
    for (;;) {
        int ch = file.get();
        if (ch == std::char_traits<char>::eof()) {
            if (file.bad())
                throw std::runtime_error("error reading file: " + path);
            break;
        }
        unsigned c = static_cast<unsigned char>(ch);
        unsigned n = utf8_length(c);
        if (!n) throw std::runtime_error("invalid UTF-8");
        for (unsigned j = 1; j < n; ++j) {
            int next = file.get();
            if (next == std::char_traits<char>::eof()) {
                if (file.bad())
                    throw std::runtime_error("error reading file: " + path);
                throw std::runtime_error("invalid UTF-8");
            }
            unsigned d = static_cast<unsigned char>(next);
            if (!utf8_continuation(c, d, j))
                throw std::runtime_error("invalid UTF-8");
        }
        if (previous_cr && c == '\n') { previous_cr = false; continue; }
        previous_cr = c == '\r';
        if (++count > SOURCE_LIMIT)
            throw ResourceLimit("source size limit reached");
        if (n == 1 && c != 0 && std::strchr("+-<>[].,", static_cast<int>(c)))
            result.push_back(static_cast<char>(c));
    }
    return result;
}

// Preserve valid UTF-8 text, including paths in error messages. Escape invalid
// bytes individually so even a non-UTF-8 OS path produces valid JSON.
void json_string(std::ostream& out, const std::string& s) {
    static constexpr char hex[] = "0123456789abcdef";
    out << '"';
    for (std::size_t i = 0; i < s.size(); ++i) {
        unsigned c = static_cast<unsigned char>(s[i]);
        if (c == '"' || c == '\\') out << '\\' << static_cast<char>(c);
        else if (c == '\n') out << "\\n";
        else if (c == '\r') out << "\\r";
        else if (c == '\t') out << "\\t";
        else if (c >= 0x80) {
            unsigned n = utf8_length(c);
            bool valid = n != 0 && n <= s.size() - i;
            for (unsigned j = 1; valid && j < n; ++j) {
                unsigned d = static_cast<unsigned char>(s[i + j]);
                valid = utf8_continuation(c, d, j);
            }
            if (valid) {
                unsigned cp = c & ((1U << (7U - n)) - 1U);
                for (unsigned j = 1; j < n; ++j)
                    cp = (cp << 6) |
                         (static_cast<unsigned char>(s[i + j]) & 0x3fU);
                auto escape = [&](unsigned value) {
                    out << "\\u" << hex[(value >> 12) & 15]
                        << hex[(value >> 8) & 15]
                        << hex[(value >> 4) & 15] << hex[value & 15];
                };
                if (cp <= 0xffff) escape(cp);
                else {
                    cp -= 0x10000;
                    escape(0xd800 + (cp >> 10));
                    escape(0xdc00 + (cp & 0x3ff));
                }
                i += n - 1;
            } else out << "\\u00" << hex[c >> 4] << hex[c & 15];
        } else if (c < 0x20 || c == 0x7f) {
            out << "\\u00" << hex[c >> 4] << hex[c & 15];
        } else out << static_cast<char>(c);
    }
    out << '"';
}

struct Options {
    std::uint64_t steps = 2000000;
    unsigned depth = 160;
    double seconds = 10;
    std::string claim, proof;
};
Options parse_options(int argc, char** argv) {
    Options options;
    std::vector<std::string> positional;
    bool end_options = false;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (!end_options && arg == "--") { end_options = true; continue; }
        if (!end_options && (arg == "--help" || arg == "-h")) {
            std::cout << "usage: " << argv[0] << " [options] CLAIM PROOF\n"
                      << "Check a Mean proof under the claim's "
                         "explicit assumptions.\n"
                      << "options: --steps N --seconds N --depth N\n";
            std::exit(0);
        }
        std::size_t eq = arg.find('=');
        std::string opt = arg.substr(0, eq);
        if (!end_options && (opt == "--steps" || opt == "--depth" ||
                             opt == "--seconds")) {
            std::string value;
            if (eq != std::string::npos) value = arg.substr(eq + 1);
            else if (i + 1 < argc) value = argv[++i];
            else throw std::invalid_argument("missing option value");
            std::size_t end = 0;
            try {
                if (opt == "--seconds") {
                    options.seconds = std::stod(value, &end);
                } else {
                    std::size_t first =
                        !value.empty() && value[0] == '+' ? 1 : 0;
                    if (first == value.size() ||
                        !std::all_of(
                            value.begin() + static_cast<std::ptrdiff_t>(first),
                            value.end(),
                            [](char c) { return c >= '0' && c <= '9'; }))
                        throw std::invalid_argument("invalid integer");
                    auto n = std::stoull(value, &end);
                    if (opt == "--steps") options.steps = n;
                    else {
                        if (n > 10000) throw std::out_of_range("depth");
                        options.depth = static_cast<unsigned>(n);
                    }
                }
                if (end != value.size())
                    throw std::invalid_argument("trailing characters");
            } catch (const std::exception&) {
                throw std::invalid_argument("invalid value for " + opt);
            }
        } else if (!end_options && !arg.empty() && arg[0] == '-') {
            throw std::invalid_argument("unknown option: " + arg);
        } else positional.push_back(arg);
    }
    if (positional.size() != 2)
        throw std::invalid_argument("expected CLAIM and PROOF");
    if (!options.steps || !options.depth || !std::isfinite(options.seconds) ||
        options.seconds <= 0)
        throw std::invalid_argument(
            "budgets must be positive and seconds must be finite");
    options.claim = positional[0];
    options.proof = positional[1];
    return options;
}

int run(const Options& options) {
    Arena arena;
    std::vector<std::string> assuming;
    std::string claim_text, status, reason, hint, proves;
    bool has_claim = false, claim_stage = true;
    unsigned names = 0;
    std::size_t output_left = OUTPUT_LIMIT;
    int code = 0;
    try {
        Build claim = build(arena, read_source(options.claim));
        for (std::size_t i = 0; i < claim.context.size(); ++i)
            assuming.push_back(pretty(arena, claim.context[i],
                                      static_cast<unsigned>(i), output_left));
        if (!claim.term) throw Invalid("claim built nothing");
        Budget budget{options.steps, options.depth, 1024,
                      std::chrono::steady_clock::now(), options.seconds};
        Kernel kernel(arena, budget);
        names = static_cast<unsigned>(claim.context.size()); // <= SCOPE_LIMIT
        claim_text = pretty(arena, claim.term, names, output_left);
        has_claim = true;
        kernel.validate_claim(claim.term, claim.context);
        claim_stage = false;
        Build proof = build(arena, read_source(options.proof), claim.context);
        if (proof.open_scopes) throw Invalid("proof adds its own axioms");
        if (!proof.term) throw Invalid("proof built nothing");
        kernel.check(proof.term, claim.term, claim.context);
        status = "proved";
    } catch (const ResourceLimit& e) {
        status = "inconclusive"; reason = e.what(); code = 2;
    } catch (const Invalid& e) {
        status = "not proved"; reason = e.what(); code = 1;
        if (claim_stage)
            hint = "the first file must be the claim and the second the proof; "
                   "are they swapped?";
        if (e.proves) {
            try { proves = pretty(arena, e.proves, names, output_left); }
            catch (const ResourceLimit& limit) {
                status = "inconclusive"; reason = limit.what(); code = 2;
            }
        }
    } catch (const std::bad_alloc&) {
        status = "inconclusive"; reason = "memory limit reached"; code = 2;
    } catch (const std::length_error&) {
        status = "inconclusive"; reason = "memory limit reached"; code = 2;
    } catch (const std::exception& e) {
        status = "not proved"; reason = e.what(); code = 1;
    }
    std::cout << "{\"assuming\": [";
    for (std::size_t i = 0; i < assuming.size(); ++i) {
        if (i) std::cout << ", ";
        json_string(std::cout, assuming[i]);
    }
    std::cout << "]";
    if (has_claim) {
        std::cout << ", \"claim\": ";
        json_string(std::cout, claim_text);
    }
    std::cout << ", \"status\": "; json_string(std::cout, status);
    if (code) { std::cout << ", \"reason\": "; json_string(std::cout, reason); }
    if (!hint.empty()) {
        std::cout << ", \"hint\": ";
        json_string(std::cout, hint);
    }
    if (!proves.empty()) {
        std::cout << ", \"proof_proves\": ";
        json_string(std::cout, proves);
    }
    std::cout << "}\n";
    return code;
}
} // namespace mean

int main(int argc, char** argv) {
    try {
        return mean::run(mean::parse_options(argc, argv));
    } catch (const std::bad_alloc&) {
        std::cout << "{\"assuming\": [], \"status\": \"inconclusive\", "
                     "\"reason\": \"memory limit reached\"}\n";
        return 2;
    } catch (const std::exception& e) {
        std::cerr << "usage: " << argv[0] << " [options] CLAIM PROOF\n"
                  << argv[0] << ": error: " << e.what() << '\n';
        return 2;
    }
}
