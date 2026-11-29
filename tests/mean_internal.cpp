// Internal boundary checks: compile separately, without changing the CLI.
#define main mean_cli_main
#include "../mean.cpp"
#undef main
#include <cassert>

int main() {
    using namespace mean;
    Arena arena(3);
    assert(arena.make(Tag::Prop) == arena.prop);
    Id v = arena.make(Tag::Var, 7);
    assert(v == arena.make(Tag::Var, 7));
    bool limited = false;
    try { arena.make(Tag::Var, 8); }
    catch (const ResourceLimit&) { limited = true; }
    assert(limited);
    assert(add_checked(0xffffffffU - 1, 1) == 0xffffffffU);
    limited = false;
    try { (void)add_checked(0xffffffffU, 1); }
    catch (const ResourceLimit&) { limited = true; }
    assert(limited);
    assert((Node{1, 2, Tag::App} == Node{1, 2, Tag::App}));
    assert((!(Node{1, 2, Tag::App} == Node{2, 1, Tag::App})));
    struct CollisionHash {
        std::size_t operator()(const Node&) const { return 0; }
    };
    std::unordered_map<Node, int, CollisionHash> collisions;
    collisions.emplace(Node{1, 2, Tag::App}, 1);
    collisions.emplace(Node{2, 1, Tag::App}, 2);
    assert(collisions.size() == 2);
    assert((collisions.at(Node{1, 2, Tag::App}) == 1));
    Budget budget{1, 1, 1024, std::chrono::steady_clock::now(), 10};
    budget.tick();
    limited = false;
    try { budget.tick(); } catch (const ResourceLimit&) { limited = true; }
    assert(limited);
}
