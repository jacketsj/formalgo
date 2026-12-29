import BlockFlow.Spec.RationalMap
import BlockFlow.Spec.RationalData
import BlockFlow.Impl.Fair.RowsMeasure

/-!
# Rational simulation for fair routing

Specialize the finite interpreter to scalar requests and the tables
of the fair solver. No capacity or positivity hypotheses are needed
for the simulation.
-/

namespace BlockFlow.Impl.Fair.Rational

open Engine BlockFlow.Spec BlockFlow.Gen.CutCoords

variable {n m L : ℕ}

noncomputable def real (a : ℚ) : ℝ := a
noncomputable def pair (a : ℚ × ℚ) : ℝ × ℝ := (a.1, a.2)
noncomputable def box (u : BoxData ℚ m) : BoxData ℝ m :=
  ⟨tableMap real u.fwd, tableMap real u.back⟩

theorem default_real : real default = default := scalarRep_default

theorem default_pair : pair default = default :=
  Prod.ext default_real default_real

theorem const (a : ℚ) :
    Mapped real (Method.ask (OpQ.const a)) (Method.ask (OpQ.const a)) :=
  ratLink_const a

theorem add (a b : ℚ) :
    Mapped real (Method.ask (OpQ.add a b))
      (Method.ask (OpQ.add (real a) (real b))) :=
  ratLink_add (a := a) (b := b) rfl rfl

theorem sub (a b : ℚ) :
    Mapped real (Method.ask (OpQ.sub a b))
      (Method.ask (OpQ.sub (real a) (real b))) :=
  ratLink_sub (a := a) (b := b) rfl rfl

theorem mul (a b : ℚ) :
    Mapped real (Method.ask (OpQ.mul a b))
      (Method.ask (OpQ.mul (real a) (real b))) :=
  ratLink_mul (a := a) (b := b) rfl rfl

theorem div (a b : ℚ) :
    Mapped real (Method.ask (OpQ.div a b))
      (Method.ask (OpQ.div (real a) (real b))) :=
  ratLink_div (a := a) (b := b) rfl rfl

theorem le (a b : ℚ) :
    Mapped id (Method.ask (OpQ.le a b))
      (Method.ask (OpQ.le (real a) (real b))) :=
  ratLink_le (a := a) (b := b) rfl rfl

theorem abs (a : ℚ) :
    Mapped real (Method.ask (OpQ.abs a))
      (Method.ask (OpQ.abs (real a))) :=
  ratLink_abs (a := a) rfl

theorem gather {A B : Type} [Inhabited A] [Inhabited B] {φ : A → B}
    {f : Fin n → Method (OpRet ℚ) A} {g : Fin n → Method (OpRet ℝ) B}
    (hd : φ default = default) (h : ∀ i, Mapped φ (f i) (g i)) :
    Mapped (tableMap φ) (Method.gather f) (Method.gather g) := by
  exact (RatLink.gather (rep := fun a b => φ a = b) hd h).mono fun _ _ he => funext he

theorem gatherReal {f : Fin n → Method (OpRet ℚ) ℚ} {g : Fin n → Method (OpRet ℝ) ℝ}
    (h : ∀ i, Mapped real (f i) (g i)) :
    Mapped (tableMap real) (Method.gather f) (Method.gather g) :=
  gather default_real h

theorem sum {A : Type} (z : ℚ) (f : A → ℚ) (xs : List A) :
    Mapped real (sumListM z f xs) (sumListM (real z) (tableMap real f) xs) :=
  ratLink_sumFold xs (a := f) (z := z) rfl (fun _ => rfl)

end BlockFlow.Impl.Fair.Rational
