import Engine.NativeRealProgram.Compute

/-! One native interpreter step consumes the fetched record, dispatches
its opcode, and stores the computed scalar in the indicated register.
No other registers in the represented bank are touched. -/
namespace Engine.NativeReal.RegisterProgram
open Formalgo

def execute (r : Nat) : Code :=
  (Dispatch.code (r+3) (r+7) (branches r)).thenDo (store (r+4) (r+10))

def ExecWrites (r d a : Nat) : Prop := (r+7 ≤ a ∧ a < r+11) ∨ a = d

theorem execute_runs (r : Nat) (s : Segment) (v : Fin s.length → ℝ)
    (i : Step s.length) (t : Memory) (hs : s.Rep v t)
    (hf : Fetched r s i t) (hd : ∀ j, s.contains j → ¬ reserved r j) :
    ∃ u w, w ≤ 18 ∧ (execute r).Runs sem t u w ∧
      s.Rep (i.run v) u ∧ PreservesOutside t u (ExecWrites r (s.addr i.target)) := by
  have ht : t.read (r+3) = (i.tag : ℝ) := by
    have he := hf 0
    cases i <;> simpa [Step.row,Step.tag] using he
  obtain ⟨t1,n,hn,hframe,hcont⟩ := Dispatch.route (r+3) (r+7) i.tag
    (branches r) (branch r i) t (by omega) ht (tag_lookup r i)
  have hs1 : s.Rep v t1 := hframe.rep hs (by
    intro a ha he
    apply hd a ha
    unfold reserved
    omega)
  have hf1 : Fetched r s i t1 := by
    intro j
    exact (hframe _ (by have := j.isLt; omega)).trans (hf j)
  obtain ⟨t2,m,hm,hr,hv,hfr⟩ := branch_runs r s v i t1 hs1 hf1 hd
  have hreg : s.Rep v t2 := hfr.rep hs1 (by
    intro a ha he
    apply hd a ha
    unfold reserved
    unfold ComputeWrites at he
    omega)
  have htarget : t2.read (r+4) = (s.addr i.target : ℝ) := by
    have h0 : t.read (r+4) = (s.addr i.target : ℝ) := hf 1
    exact (hfr _ (by unfold ComputeWrites; omega)).trans
      ((hframe _ (by omega)).trans h0)
  let u := t2.write (s.addr i.target) (i.value v)
  have hstore : (store (r+4) (r+10)).Runs sem t2 u 1 := by
    simpa only [u,hv] using store_runs t2 (r+4) (r+10) (s.addr i.target) htarget
  refine ⟨u,n+m+1,?_,(hcont hr).thenDo hstore,?_,?_⟩
  · change n ≤ 2*7 at hn
    omega
  · intro j
    by_cases he : j = i.target
    · subst j
      simp [u,Tape.write,Step.run]
    · have hne : s.addr j ≠ s.addr i.target := fun h => he (s.addr_injective h)
      simp only [u,Tape.write,if_neg hne,Step.run,Function.update_of_ne he,hreg j]
  · intro a ha
    have h1 : a ≠ r+7 := by unfold ExecWrites at ha; omega
    have h2 : ¬ComputeWrites r a := by unfold ExecWrites at ha; unfold ComputeWrites; omega
    have h3 : a ≠ s.addr i.target := fun h => ha (.inr h)
    exact (PreservesOutside.write t2 _ _ a h3).trans
      ((hfr a h2).trans (hframe a h1))

end Engine.NativeReal.RegisterProgram
