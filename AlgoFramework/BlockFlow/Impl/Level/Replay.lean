import BlockFlow.Impl.Finite.OuterDigits
import BlockFlow.Gen.BinaryReplayCursor
import BlockFlow.Impl.Level.RationalSigns

/-! # Replay laws for rational graph levels

The two-level interpreter first responds to rational queries,
then serves the remaining sign requests on the common indexed
binary tape. In particular an unsupported scalar stops the
current call at exactly the cursor reached so far.
-/

namespace BlockFlow.Impl.Level.Replay
open Engine BlockFlow.MaxFlow.Input BlockFlow.Gen

variable {A B : Type}

def digits (p : Method SignRet A) : Method BinaryReplay.Ret A :=
  p.left.link drawRandom

def run (xs : List ℕ) (p : Method (Ret ℚ) A) (i : ℕ) : Option A × ℕ :=
  BinaryReplay.run xs (digits (rationalSigns p)) i

theorem digits_bind (p : Method SignRet A) (f : A → Method SignRet B) :
    digits (p >>= f) = (digits p >>= fun a => digits (f a)) := by
  let inj : Method.Reduction SignRet FiniteRandomRet :=
    fun q => Method.ask (R := FiniteRandomRet) (.inl q)
  exact (congrArg (Method.link drawRandom) (Method.link_bind p f inj)).trans
    (Method.link_bind _ _ drawRandom)

theorem digits_map (p : Method SignRet A) (f : A → B) :
    digits (f <$> p) = f <$> digits p := by
  rw [← bind_pure_comp, ← bind_pure_comp,digits_bind]
  rfl

theorem done (xs : List ℕ) (a : A) (i : ℕ) :
    run xs (pure a) i = (some a,i) := rfl

-- Sketch: Both reductions distribute over a continuation.
-- On success replay resumes at exactly the returned index.
theorem bind (xs : List ℕ) {p : Method (Ret ℚ) A} {a : A} {i j : ℕ}
    (h : run xs p i = (some a,j)) (f : A → Method (Ret ℚ) B) :
    run xs (p >>= f) i = run xs (f a) j := by
  unfold run at *
  rw [rationalSigns_bind,signBind,digits_bind,BinaryReplay.run_bind,h]

theorem map (xs : List ℕ) {p : Method (Ret ℚ) A} {a : A} {i j : ℕ}
    (h : run xs p i = (some a,j)) (f : A → B) :
    run xs (f <$> p) i = (some (f a),j) := by
  rw [← bind_pure_comp,bind xs h]
  rfl

theorem failure (xs : List ℕ) {p : Method (Ret ℚ) A} {i j : ℕ}
    (h : run xs p i = (none,j)) (f : A → Method (Ret ℚ) B) :
    run xs (p >>= f) i = (none,j) := by
  unfold run at *
  rw [rationalSigns_bind,signBind,digits_bind,BinaryReplay.run_bind,h]
  rfl

end BlockFlow.Impl.Level.Replay
