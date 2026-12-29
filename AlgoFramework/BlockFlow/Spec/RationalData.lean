import BlockFlow.Spec.RationalGather

/-!
# Structural helpers for finite scalar links

Pairs, vectors and pure comparisons carry related values. A list
sum scans the same index sequence and retains the scalar relation.
-/

namespace BlockFlow.Spec

open Engine

variable {A B C D : Type} {n : ℕ}

/-- Product representation for independently related components. -/
def ProductRep (ra : A → B → Prop) (rb : C → D → Prop) (a : A × C) (b : B × D) : Prop :=
  ra a.1 b.1 ∧ rb a.2 b.2

-- Sketch: A uniform initialized vector carries the given representation.
theorem VectorRep.replicate {rep : A → B → Prop} {a : A} {b : B} (h : rep a b) :
    VectorRep rep (Vector.replicate n a) (Vector.replicate n b) := by
  intro i; simpa [Method.readVector] using h

-- Sketch: Each conditional uses the same pure test.
theorem related_ite {rep : A → B → Prop} (p : Prop) [Decidable p]
    {a a' : A} {b b' : B} (h : rep a b) (h' : rep a' b') :
    rep (if p then a else a') (if p then b else b') := by
  by_cases hp : p <;> simp only [hp, if_true, if_false] <;> assumption

-- Sketch: If every indexed entry agrees, the functions agree.
theorem IndexedRep.eq {a b : Fin n → A} (h : IndexedRep Eq a b) : a = b := funext h

-- Sketch: Scan the shared key sequence, applying the exact addition
-- link at each visited entry.
theorem ratLink_sumFold {X : Type} (xs : List X) {a : X → ℚ} {b : X → ℝ}
    {z : ℚ} {w : ℝ} (hz : ScalarRep z w) (hf : ∀ x, ScalarRep (a x) (b x)) :
    RatLink ScalarRep
      (xs.foldlM (fun acc x => Method.ask (R := OpRet ℚ) (.add acc (a x))) z)
      (xs.foldlM (fun acc x => Method.ask (R := OpRet ℝ) (.add acc (b x))) w) :=
  RatLink.foldlM_same (fun _ _ x h => ratLink_add h (hf x)) hz xs

-- Sketch: Each related comparison returns the same bit. Substitute
-- that equality before evaluating the corresponding branches.
theorem RatLink.bind_eq {A B C : Type} {rep : B → C → Prop}
    {p : Method (OpRet ℚ) A} {q : Method (OpRet ℝ) A} (h : RatLink Eq p q)
    {f : A → Method (OpRet ℚ) B} {g : A → Method (OpRet ℝ) C}
    (hk : ∀ a, RatLink rep (f a) (g a)) : RatLink rep (p >>= f) (q >>= g) :=
  h.bind (fun a b he => he ▸ hk a)

end BlockFlow.Spec
