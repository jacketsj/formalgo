import MachineKit.RealExpanded.Layout
import Engine.CodeFragmentUntil

/-!
# Physical export of natural packets to contiguous real memory

A strided read of the natural tape channel copies one encoded word
per iteration into the caller's real array. The caller supplies
a reserved number of words. This includes the complete verified
output prefix even when its mathematical length is input-dependent.
The natural tape itself is read-only throughout the scan.
-/
namespace MachineKit.RealExpanded.PacketExport
open Formalgo Engine Engine.NativeReal

/-- The current packet payload and destination cursors occupy
cells 16 and 18, the source end 17, and strides 19 and 20.
The temporary scalar occupies cell 21. -/
def body : Code :=
  (((load 21 16).thenDo (store 18 21)).thenDo
    (binary .add 16 16 19)).thenDo (binary .add 18 18 20)

/-- A fixed control graph scans a variable-length physical array. -/
def code : Code := CodeFragment.repeatUntil (equal 16 17) body

-- Sketch: Read the source payload before any store, write one
-- destination scalar, and advance both cursors with exact strides.
-- Every write is either a scratch cell or the current destination.
theorem body_runs (S D : Nat) (t : Memory) (hs : t.read 16 = (S:ℝ))
    (hd : t.read 18 = (D:ℝ)) (h12 : t.read 19 = 12) (h1 : t.read 20 = 1)
    (hD : 25 ≤ D) :
    ∃ u, body.Runs sem t u 4 ∧
      u.read 16 = ((S+12:Nat):ℝ) ∧ u.read 18 = ((D+1:Nat):ℝ) ∧
      u.read 17 = t.read 17 ∧ u.read 19 = 12 ∧ u.read 20 = 1 ∧
      u.read D = t.read S ∧
      PreservesOutside t u (fun a => (16≤a ∧ a<24) ∨ a=D) := by
  have h16 : (16:Nat) ≠ D := by omega
  have h17 : (17:Nat) ≠ D := by omega
  have h18 : (18:Nat) ≠ D := by omega
  have h19 : (19:Nat) ≠ D := by omega
  have h20 : (20:Nat) ≠ D := by omega
  let t₁ := t.write 21 (t.read S)
  have hr₁ := load_runs t 21 16 S hs
  have hd' : t₁.read 18 = (D:ℝ) := by simp [t₁,Tape.write,hd]
  let t₂ := t₁.write D (t₁.read 21)
  have hr₂ := store_runs t₁ 18 21 D hd'
  have hsrc : evalOp .add (t₂.read 16) (t₂.read 19) = ((S+12:Nat):ℝ) := by
    simp [t₂,t₁,Tape.write,h16,h19,hs,h12,evalOp,Nat.cast_add]
  let t₃ := t₂.write 16 ((S+12:Nat):ℝ)
  have hr₃ : (binary .add 16 16 19).Runs sem t₂ t₃ 1 := by
    simpa only [t₃,hsrc] using binary_runs t₂ .add 16 16 19
  have hdst : evalOp .add (t₃.read 18) (t₃.read 20) = ((D+1:Nat):ℝ) := by
    simp [t₃,t₂,t₁,Tape.write,h18,h20,hd,h1,evalOp,Nat.cast_add]
  let u := t₃.write 18 ((D+1:Nat):ℝ)
  have hr₄ : (binary .add 18 18 20).Runs sem t₃ u 1 := by
    simpa only [u,hdst] using binary_runs t₃ .add 18 18 20
  refine ⟨u,((hr₁.thenDo hr₂).thenDo hr₃).thenDo hr₄,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [u,t₃,Tape.write]
  · simp [u,Tape.write]
  · simp [u,t₃,t₂,t₁,Tape.write,h17]
  · simp [u,t₃,t₂,t₁,Tape.write,h19,h12]
  · simp [u,t₃,t₂,t₁,Tape.write,h20,h1]
  · simp [u,t₃,t₂,t₁,Tape.write,Ne.symm h16,Ne.symm h18]
  · intro a ha
    have hD' : a ≠ D := fun h => ha (.inr h)
    have hA : a ≠ 16 := by intro h; exact ha (.inl (by omega))
    have hB : a ≠ 18 := by intro h; exact ha (.inl (by omega))
    have hC : a ≠ 21 := by intro h; exact ha (.inl (by omega))
    simp [u,t₃,t₂,t₁,Tape.write,hD',hA,hB,hC]

-- Sketch: The destination precedes the source. Hence every head
-- store leaves all subsequent source payloads unchanged and every
-- suffix store leaves the initial destination word intact.
theorem runs (S D n : Nat) (t : Memory) (hs : t.read 16 = (S:ℝ))
    (he : t.read 17 = ((S+12*n:Nat):ℝ)) (hd : t.read 18 = (D:ℝ))
    (h12 : t.read 19 = 12) (h1 : t.read 20 = 1)
    (hD : 25 ≤ D) (hdis : D+n ≤ S) :
    ∃ u, code.Runs sem t u (5*n+1) ∧
      u.read 16 = ((S+12*n:Nat):ℝ) ∧ u.read 18 = ((D+n:Nat):ℝ) ∧
      u.read 17 = t.read 17 ∧ u.read 19 = 12 ∧ u.read 20 = 1 ∧
      (∀ j < n, u.read (D+j) = t.read (S+12*j)) ∧
      PreservesOutside t u (fun a => (16≤a ∧ a<24) ∨ (D≤a ∧ a<D+n)) := by
  induction n generalizing t S D with
  | zero =>
    have ht : sem.exec (equal 16 17) t = (some true,t) :=
      equal_true t _ _ (by rw [hs,he]; simp)
    exact ⟨t,CodeFragment.until_stop ht,by simpa using hs,by simpa using hd,rfl,h12,h1,
      fun j hj => (Nat.not_lt_zero j hj).elim,fun _ _ => rfl⟩
  | succ n ih =>
    have ht : sem.exec (equal 16 17) t = (some false,t) := by
      apply equal_false
      rw [hs,he]
      exact_mod_cast (show S ≠ S+12*(n+1) by omega)
    obtain ⟨v,hv,hs',hd',he',h12',h1',hw,hframe⟩ := body_runs S D t hs hd h12 h1 hD
    have hend' : v.read 17 = (((S+12)+12*n:Nat):ℝ) := by
      rw [he',he,show S+12*(n+1)=S+12+12*n by omega]
    obtain ⟨u,hu,hs'',hd'',he'',h12'',h1'',hcopy,hrest⟩ :=
      ih (S+12) (D+1) v hs' hend' hd' h12' h1' (by omega) (by omega)
    refine ⟨u,?_,?_,?_,he''.trans he',h12'',h1'',?_,?_⟩
    · simpa only [show 4+(5*n+1)+1=5*(n+1)+1 by omega,code] using CodeFragment.until_step ht hv hu
    · convert hs'' using 2 <;> omega
    · convert hd'' using 2 <;> omega
    · intro j hj
      cases j with
      | zero =>
        simpa using (hrest D (by rintro (h | h) <;> omega)).trans hw
      | succ j =>
        have hh := (hcopy j (by omega)).trans
          (hframe (S+12+12*j) (by rintro (h | h) <;> omega))
        convert hh using 2 <;> omega
    · intro a ha
      apply (hrest a ?_).trans (hframe a ?_)
      · rintro (h | h)
        · exact ha (.inl h)
        · exact ha (.inr (by omega))
      · rintro (h | h)
        · exact ha (.inl h)
        · exact ha (.inr (by omega))

end MachineKit.RealExpanded.PacketExport
