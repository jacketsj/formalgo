import BlockFlow.Ipm.Nonlinear.Native.HierarchyFloorCorrect
import Engine.NativeRealCopy

/-! # Native scaled floor scan

A fixed nineteen-cell scratch bank holds the original fourteen-cell
floor routine and five external controls. The scan reads each real
capacity, multiplies it by the supplied positive common scale, and
writes its exact integer floor to a disjoint output interval. Each
source value is loaded once and each output is written once.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy.QuantizePass
open Engine NativeReal Formalgo
open BlockFlow.Approx BlockFlow.Spec BlockFlow.Ipm.Nonlinear.Execution.Hierarchy

/-- Scratch prefix. The first fourteen cells implement the bounded
floor; the final five hold source, destination, end, one, scale. -/
def reserved (r a : ℕ) : Prop := r≤a ∧ a<r+19

def body (r : ℕ) : NativeReal.Code :=
  ((((load (r+2) (r+14)).thenDo (binary .mul (r+2) (r+2) (r+18))).thenDo
    (HierarchyFloor.code r)).thenDo (store (r+15) (r+3))).thenDo
      ((binary .add (r+14) (r+14) (r+17)).thenDo (binary .add (r+15) (r+15) (r+17)))

def code (r : ℕ) : NativeReal.Code := CodeFragment.repeatUntil (equal (r+14) (r+16)) (body r)

/-- Caller-owned controls, stable except for the two scan cursors. -/
structure Controls (r b S D E : ℕ) (F : ℝ) (t : Memory) : Prop where
  exponent : t.read r = (b:ℝ)
  denom : t.read (r+1) = 1
  src : t.read (r+14) = (S:ℝ)
  dst : t.read (r+15) = (D:ℝ)
  stop : t.read (r+16) = (E:ℝ)
  one : t.read (r+17) = 1
  factor : t.read (r+18) = F

-- Sketch: A nonnegative real's signed floor agrees with the
-- natural floor after casting, and the denominator is one.
theorem floor_nat (x : ℝ) (hx : 0≤x) : gridFloorReal 1 x = (⌊x⌋₊:ℝ) := by
  unfold gridFloorReal
  simpa only [Nat.cast_one,mul_one,div_one] using (natCast_floor_eq_intCast_floor hx).symm

-- Sketch: Load the current source cell, multiply, and execute the
-- bounded floor code. Store the resulting integer, then advance
-- the two pointers. Each step's frame retains all remaining source
-- cells and the external controls.
theorem body_runs {r b S D E : ℕ} {F : ℝ} {t : Memory}
    (hc : Controls r b S D E F t) (hD : ¬reserved r D)
    (hx : 0≤F*t.read S ∧ F*t.read S≤(2:ℝ)^b) :
    ∃ u,(body r).Runs sem t u (10*b+37) ∧ Controls r b (S+1) (D+1) E F u ∧
      u.read D = (⌊F*t.read S⌋₊:ℝ) ∧ PreservesOutside t u (fun j => reserved r j ∨ j=D) := by
  let v := t.write (r+2) (t.read S)
  have hv := load_runs t (r+2) (r+14) S hc.src
  have hvr : v.read (r+2) = t.read S := by simp [v,Tape.write]
  have hvF : v.read (r+18)=F := by simp [v,Tape.write,hc.factor,show r+18≠r+2 by omega]
  let w := v.write (r+2) (F*t.read S)
  have hw : (binary .mul (r+2) (r+2) (r+18)).Runs sem v w 1 := by
    unfold w
    rw [mul_comm F (t.read S),← hvr,← hvF]
    exact binary_runs v .mul (r+2) (r+2) (r+18)
  have hwr : w.read (r+2)=F*t.read S := by simp [w,Tape.write]
  have hf1 : PreservesOutside t w (reserved r) :=
    ((PreservesOutside.write t (r+2) _).trans (PreservesOutside.write v (r+2) _)).mono
      (fun j hj => by rcases hj with he|he <;> subst j <;> exact ⟨by omega,by omega⟩)
  -- The floor argument is compared against the supplied exact dyadic bracket.
  have hb' : w.read r = (b:ℝ) := by simp [w,v,Tape.write,hc.exponent,show r≠r+2 by omega]
  have hd' : w.read (r+1) = (1:ℕ) := by
    simp [w,v,Tape.write,hc.denom,show r+1≠r+2 by omega]
  obtain ⟨z,hz,hout,hzb,hzd,hzx,hfz⟩ := HierarchyFloor.native_round_cells r w hb' hd' hwr
    (by decide : 0<1) (by rw [Nat.cast_one,one_mul,abs_of_nonneg hx.1]; exact hx.2)
  have hval : z.read (r+3)=(⌊F*t.read S⌋₊:ℝ) := by
    rw [hout,roundM_eval b 1 _ (by decide) (by rw [Nat.cast_one,one_mul,abs_of_nonneg hx.1]; exact hx.2),floor_nat _ hx.1]
  have hframeZ : PreservesOutside t z (reserved r) := hf1.trans hfz |>.mono (fun j hj => by
    rcases hj with h|h
    · exact h
    · change r≤j ∧ j<r+14 at h
      unfold reserved
      omega)
  have hctrl (j : ℕ) (hj : 14≤j) : z.read (r+j)=t.read (r+j) := by
    rw [hfz _ (by change ¬(r≤r+j ∧ r+j<r+14); omega)]
    simp [w,v,Tape.write,show j≠2 by omega]
  let z₁ := z.write D (z.read (r+3))
  have hz₁ : (store (r+15) (r+3)).Runs sem z z₁ 1 := store_runs z _ _ _ ((hctrl 15 (by omega)).trans hc.dst)
  have hne (j : ℕ) (hj : j<19) : r+j≠D := by
    intro he
    apply hD
    unfold reserved
    omega
  have hz₁read (j : ℕ) (hj : j<19) : z₁.read (r+j)=z.read (r+j) := by simp [z₁,Tape.write,hne j hj]
  let z₂ := z₁.write (r+14) ((S+1:ℕ):ℝ)
  have hz₂ : (binary .add (r+14) (r+14) (r+17)).Runs sem z₁ z₂ 1 := by
    simpa [z₂,NativeReal.evalOp,Nat.cast_add,hz₁read 14 (by decide),hz₁read 17 (by decide),
      hctrl 14 (by decide),hctrl 17 (by decide),hc.src,hc.one] using binary_runs z₁ .add (r+14) (r+14) (r+17)
  let u := z₂.write (r+15) ((D+1:ℕ):ℝ)
  have hu : (binary .add (r+15) (r+15) (r+17)).Runs sem z₂ u 1 := by
    simpa [u,z₂,NativeReal.evalOp,Tape.write,Nat.cast_add,show r+15≠r+14 by omega,show r+17≠r+14 by omega,
      hz₁read 15 (by decide),hz₁read 17 (by decide),hctrl 15 (by decide),hctrl 17 (by decide),hc.dst,hc.one] using
        binary_runs z₂ .add (r+15) (r+15) (r+17)
  refine ⟨u,?_,?_,?_,?_⟩
  · rw [show 10*b+37 = (1+1+(10*b+32)+1)+(1+1) by omega]
    exact (((hv.thenDo hw).thenDo hz).thenDo hz₁).thenDo (hz₂.thenDo hu)
  · have hkeep (j : ℕ) (hj : j<19) (ha : j≠14) (hb : j≠15) : u.read (r+j)=z.read (r+j) := by
      simp [u,z₂,Tape.write,ha,hb,hz₁read j hj]
    refine ⟨?_,?_,?_,?_,?_,?_ ,?_⟩
    · simpa using (hkeep 0 (by decide) (by decide) (by decide)).trans hzb
    · exact (hkeep 1 (by decide) (by decide) (by decide)).trans (by exact_mod_cast hzd)
    · simp [u,z₂,Tape.write,show r+14≠r+15 by omega]
    · simp [u,Tape.write]
    · exact (hkeep 16 (by decide) (by decide) (by decide)).trans ((hctrl 16 (by decide)).trans hc.stop)
    · exact (hkeep 17 (by decide) (by decide) (by decide)).trans ((hctrl 17 (by decide)).trans hc.one)
    · exact (hkeep 18 (by decide) (by decide) (by decide)).trans ((hctrl 18 (by decide)).trans hc.factor)
  · simpa [u,z₂,z₁,Tape.write,Ne.symm (hne 14 (by decide)),Ne.symm (hne 15 (by decide))] using hval
  · have hs : PreservesOutside z u (fun j => reserved r j ∨ j=D) :=
      (((PreservesOutside.write z D _).trans (PreservesOutside.write z₁ (r+14) _)).trans
        (PreservesOutside.write z₂ (r+15) _)).mono (fun j hj => by
          rcases hj with ((rfl|rfl)|rfl)
          · exact .inr rfl
          · exact .inl ⟨by omega,by omega⟩
          · exact .inl ⟨by omega,by omega⟩)
    exact (hframeZ.trans hs).mono (fun _ hh => hh.elim Or.inl id)

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy.QuantizePass
