import BlockFlow.Applications.Circuit.Precision.FloatShareCode
import BlockFlow.Applications.Circuit.Precision.GridTransfer

/-! A finite normalized reverse gate. Saved forward values use
separated floating words. Adjoint and gradient tables use signed
parts on one common grid. The sum computes one share and its exact
complement; both updates use the current table, including when
two predecessor indices coincide.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid

variable {J n : Nat}

def bumpWords {n : Nat} (a : Vector Parts n) (i : Fin n) (z : Parts) : Vector Parts n :=
  a.set i.val (add a[i.val] z)

theorem map_bump {n : Nat} (S : Nat) (a : Vector Parts n) (i : Fin n) (z : Parts) :
    (bumpWords a i z).map (Engine.FixedGrid.value S) =
      Route.bump (a.map (Engine.FixedGrid.value S)) i (Engine.FixedGrid.value S z) := by
  simp [bumpWords,Route.bump,value_add]

theorem real_nonneg (b : Nat) (w : Words) : 0 ≤ real b w := by
  unfold real decode model scale
  positivity

theorem real_zero_iff (b : Nat) (w : Words) (h : Valid b w) : real b w = 0 ↔ w.2 = 0 := by
  constructor
  · intro hz
    rcases h with h | h
    · exact h
    · exact False.elim ((real_pos b h).ne' hz)
  · exact real_zero b

theorem share_le (b : Nat) (a c : Words) (ha : Valid b a) (hc : Valid b c) :
    shareWords (scale b,a,c) ≤ scale b := by
  have hh := share_bounds (real_nonneg b a) (real_nonneg b c)
  have hu := (grid_split b (real b a/(real b a+real b c)) hh.1 hh.2).2.1
  rw [← share_correct b a c ha hc] at hu
  have h := (div_le_one (show 0 < (scale b : ℝ) by unfold scale; positivity)).mp hu
  exact_mod_cast h

def backGate (b : Nat) (g : Gate J n) (v : Vector Words n)
    (a : Vector Parts n) (z : Vector Parts J) (t : Parts) :
    Vector Parts n × Vector Parts J :=
  match g with
  | .input j => (a,bumpWords z j t)
  | .constant _ _ => (a,z)
  | .add i j =>
    if v[i.val].2=0 ∧ v[j.val].2=0 then (a,z) else
      let p := shareWords (scale b,v[i.val],v[j.val])
      let l := transferWords (scale b) t p
      let r := transferWords (scale b) t (scale b-p)
      (bumpWords (bumpWords a i l) j r,z)
  | .mul i j =>
    if v[i.val].2=0 ∨ v[j.val].2=0 then (a,z) else
      (bumpWords (bumpWords a i t) j t,z)
  | .div i j =>
    if v[i.val].2=0 then (a,z) else
      (bumpWords (bumpWords a i t) j (negate t),z)

-- Sketch: The share provider computes the exact truncated grid
-- proportion from the saved floating values. TransferWords gives
-- the same rounding on each signed contribution, and map_bump
-- identifies exact grid accumulation with the real route update.
theorem backGate_exact (b : Nat) (g : Gate J n) (v : Vector Words n)
    (hv : ∀ i : Fin n, Valid b v[i.val]) (a : Vector Parts n) (z : Vector Parts J) (t : Parts) :
    let out := backGate b g v a z t
    let ref := (route g (v.map (real b)) (gridRound b)).back (gridRound b)
      (a.map (Engine.FixedGrid.value (scale b))) (z.map (Engine.FixedGrid.value (scale b)))
      (Engine.FixedGrid.value (scale b) t)
    out.1.map (Engine.FixedGrid.value (scale b)) = ref.1 ∧
      out.2.map (Engine.FixedGrid.value (scale b)) = ref.2 := by
  cases g with
  | input j => simp [backGate,route,Route.back,map_bump,gridRound_exact]
  | constant a ha => simp [backGate,route,Route.back]
  | add i j =>
    have hi := real_zero_iff b v[i.val] (hv i)
    have hj := real_zero_iff b v[j.val] (hv j)
    have hn1 := real_nonneg b v[i.val]
    have hn2 := real_nonneg b v[j.val]
    have hz : real b v[i.val]+real b v[j.val] = 0 ↔ v[i.val].2=0 ∧ v[j.val].2=0 := by
      rw [← hi,← hj]
      constructor
      · intro h; constructor <;> linarith
      · rintro ⟨h1,h2⟩; simp [h1,h2]
    by_cases h : v[i.val].2=0 ∧ v[j.val].2=0
    · have h' := hz.mpr h
      simp [backGate,route,Route.back,h,h']
    · have h' : ¬ real b v[i.val]+real b v[j.val]=0 := fun h0 => h (hz.mp h0)
      let p := shareWords (scale b,v[i.val],v[j.val])
      have hp : p ≤ scale b := share_le b v[i.val] v[j.val] (hv i) (hv j)
      have he : (p : ℝ)/(scale b : ℝ) =
          gridRound b (real b v[i.val]/(real b v[i.val]+real b v[j.val])) :=
        share_correct b _ _ (hv i) (hv j)
      have hcomp := complement_exact b p hp
      simp only [backGate,h,if_false,route,Vector.getElem_map,h',Route.back,map_bump]
      change Route.bump (Route.bump _ i (Engine.FixedGrid.value (scale b) (transferWords (scale b) t p)))
        j (Engine.FixedGrid.value (scale b) (transferWords (scale b) t (scale b-p))) = _ ∧ _
      rw [transfer_exact,transfer_exact,he,hcomp,he]
      exact ⟨rfl,trivial⟩
  | mul i j =>
    have hz : real b v[i.val]*real b v[j.val]=0 ↔ v[i.val].2=0 ∨ v[j.val].2=0 := by
      rw [mul_eq_zero,real_zero_iff b _ (hv i),real_zero_iff b _ (hv j)]
    by_cases h : v[i.val].2=0 ∨ v[j.val].2=0
    · simp [backGate,route,Route.back,h,hz.mpr h]
    · have h' : ¬real b v[i.val]*real b v[j.val]=0 := fun h0 => h (hz.mp h0)
      simp [backGate,route,Route.back,h,h',map_bump,gridRound_exact]
  | div i j =>
    have hz := real_zero_iff b v[i.val] (hv i)
    by_cases h : v[i.val].2=0
    · simp [backGate,route,Route.back,h,hz.mpr h]
    · have h' : ¬real b v[i.val]=0 := fun h0 => h (hz.mp h0)
      simp only [backGate,h,if_false,route,Vector.getElem_map,h',Route.back,map_bump,
        mul_one,gridRound_exact]
      rw [mul_neg_one,← grid_negate b t,gridRound_exact]
      exact ⟨rfl,trivial⟩

end BlockFlow.Applications.Circuit.Precision.FloatWords
