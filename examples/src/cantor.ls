; Cantor's theorem: no f : A -> (A -> Prop) reaches every predicate on A.
; Constructive diagonal argument. No assumptions.
(def False Prop (forall (P Prop) P))
(def Not (-> Prop Prop) (lam (P Prop) (-> P False)))
(def Ex (forall (A Prop) (-> (-> A Prop) Prop))
  (lam (A Prop) (lam (P (-> A Prop))
    (forall (C Prop) (-> (forall (x A) (-> (P x) C)) C)))))
(def EqP (forall (A Prop) (-> (-> A Prop) (-> A Prop) Prop))
  (lam (A Prop) (lam (g (-> A Prop)) (lam (h (-> A Prop))
    (forall (Q (-> (-> A Prop) Prop)) (-> (Q g) (Q h)))))))
(theorem cantor
  (forall (A Prop) (forall (f (-> A A Prop))
    (Not (forall (g (-> A Prop)) (Ex A (lam (a A) (EqP A (f a) g)))))))
  (lam (A Prop) (lam (f (-> A A Prop))
    (lam (s (forall (g (-> A Prop)) (Ex A (lam (a A) (EqP A (f a) g)))))
      (s (lam (x A) (Not (f x x))) False
        (lam (a A) (lam (e (EqP A (f a) (lam (x A) (Not (f x x)))))
          ((lam (n (Not (f a a)))
             (n (e (lam (h (-> A Prop)) (-> (h a) (f a a))) (lam (z (f a a)) z) n)))
           (lam (h (f a a))
             (e (lam (k (-> A Prop)) (-> (f a a) (k a))) (lam (z (f a a)) z) h h))))))))))
