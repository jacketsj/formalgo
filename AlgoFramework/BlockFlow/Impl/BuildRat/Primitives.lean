import BlockFlow.Impl.Finite.Serialization.Cast
import BlockFlow.Spec.RationalMap

/-!
# Rational execution of the sparse builder primitives

Each arithmetic wrapper asks one scalar question. The rational
interpretation is total on this sublanguage, including zero divisors.
Array builders preserve all previous cells under the pointwise cast.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

noncomputable def liftQ (a : ℚ) : ℝ := a

theorem constant (a : ℚ) :
    Mapped liftQ (l3a_const a) (l3a_const a) := by
  exact RatLink.bind (ratLink_const a) (fun _ _ h => RatLink.pure h)

theorem add (a b : ℚ) :
    Mapped liftQ (l3a_add a b) (l3a_add a b) := by
  exact RatLink.bind (ratLink_add (a := a) (b := b) rfl rfl) (fun _ _ h => RatLink.pure h)

theorem sub (a b : ℚ) :
    Mapped liftQ (l3a_sub a b) (l3a_sub a b) := by
  exact RatLink.bind (ratLink_sub (a := a) (b := b) rfl rfl) (fun _ _ h => RatLink.pure h)

theorem mul (a b : ℚ) :
    Mapped liftQ (l3a_mul a b) (l3a_mul a b) := by
  exact RatLink.bind (ratLink_mul (a := a) (b := b) rfl rfl) (fun _ _ h => RatLink.pure h)

theorem div (a b : ℚ) :
    Mapped liftQ (l3a_div a b) (l3a_div a b) := by
  exact RatLink.bind (ratLink_div (a := a) (b := b) rfl rfl) (fun _ _ h => RatLink.pure h)

theorem abs (a : ℚ) :
    Mapped liftQ (l3a_abs a) (l3a_abs a) := by
  exact RatLink.bind (ratLink_abs (a := a) rfl) (fun _ _ h => RatLink.pure h)

theorem le (a b : ℚ) :
    Mapped id (l3a_le a b) (l3a_le a b) := by
  exact RatLink.bind (ratLink_le (a := a) (b := b) rfl rfl) (fun _ _ h => RatLink.pure h)

-- Sketch: Induct on the list of keys, transporting one functional
-- update at a time. Repeated keys are permitted.
theorem array {A B : Type} {φ : A → B}
    {f : Fin N → Method (OpRet ℚ) A} {g : Fin N → Method (OpRet ℝ) B}
    (h : ∀ i, Mapped φ (f i) (g i)) (a : Fin N → A) (is : List (Fin N)) :
    Mapped (tableMap φ) (l3a_buildFinArray f a is)
      (l3a_buildFinArray g (tableMap φ a) is) := by
  induction is generalizing a with
  | nil => exact Mapped.pure _
  | cons i is ih =>
    rw [l3a_buildFinArray, l3a_buildFinArray]
    refine (h i).bind fun x => ?_
    rw [← tableMap_update]
    exact ih _

end BlockFlow.Impl.BuildRat
