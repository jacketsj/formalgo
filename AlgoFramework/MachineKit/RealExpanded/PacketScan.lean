import MachineKit.RealExpanded.Layout
import Engine.CodeFragmentUntil

/-!
# Physical import of natural-coded words from real memory

Read contiguous source words and emit the arena compiler's original
logical triple packets into the natural tape channel. Each physical
packet spans twelve addresses (three four-channel cells). The scan
writes the marker and payload, leaving the blank terminator and
other channels untouched. Seven native instructions form one
packet, plus the cursor equality test.
-/
namespace MachineKit.RealExpanded.PacketScan
open Formalgo Engine Engine.NativeReal

/-- Exactly the two written cells of each physical packet. -/
def payloadCell (D n a : Nat) : Prop :=
  ∃ j < n, a=D+12*j ∨ a=D+12*j+4

/-- The one-packet native body. Registers 16/17 are source cursor
and end, 18 is the marker pointer, 19/20 hold one/four, and 21
is the current original input word. -/
def body : Code :=
  ((((((load 21 16).thenDo (store 18 19)).thenDo (binary .add 18 18 20)).thenDo
    (store 18 21)).thenDo (binary .add 18 18 20)).thenDo
      (binary .add 18 18 20)).thenDo (binary .add 16 16 19)

/-- Fixed finite control graph for the input traversal. -/
def code : Code := CodeFragment.repeatUntil (equal 16 17) body

-- Sketch: Read the original source once, then perform exactly two
-- indirect stores and four pointer advances. Distinct scratch and
-- packet addresses preserve all control cells except the cursors
-- and temporary word. All external cells except marker and payload
-- therefore retain their original contents.
theorem body_runs (S D : Nat) (t : Memory) (hs : t.read 16 = (S:ℝ))
    (hd : t.read 18 = (D:ℝ)) (h1 : t.read 19 = 1) (h4 : t.read 20 = 4)
    (hD : 25 ≤ D) :
    ∃ u, body.Runs sem t u 7 ∧
      u.read 16 = ((S+1:Nat):ℝ) ∧ u.read 17 = t.read 17 ∧
      u.read 18 = ((D+12:Nat):ℝ) ∧ u.read 19 = 1 ∧ u.read 20 = 4 ∧
      u.read D = 1 ∧ u.read (D+4) = t.read S ∧
      PreservesOutside t u (fun a => a<24 ∨ a=D ∨ a=D+4) := by
  have h16 : (16:Nat) ≠ D := by omega
  have h17 : (17:Nat) ≠ D := by omega
  have h18 : (18:Nat) ≠ D := by omega
  have h19 : (19:Nat) ≠ D := by omega
  have h20 : (20:Nat) ≠ D := by omega
  have h21 : (21:Nat) ≠ D := by omega
  have h12 : D ≠ 12 := by omega
  have h13 : D ≠ 13 := by omega
  have h14 : D ≠ 14 := by omega
  have h15 : D ≠ 15 := by omega
  let t₁ := t.write 21 (t.read S)
  have hr₁ := load_runs t 21 16 S hs
  have hd₁ : t₁.read 18 = (D:ℝ) := by simpa [t₁,Tape.write] using hd
  have hone₁ : t₁.read 19 = 1 := by simpa [t₁,Tape.write] using h1
  let t₂ := t₁.write D 1
  have hr₂ : (store 18 19).Runs sem t₁ t₂ 1 := by
    simpa only [t₂,hone₁] using store_runs t₁ 18 19 D hd₁
  have hinc₂ : evalOp .add (t₂.read 18) (t₂.read 20) = ((D+4:Nat):ℝ) := by
    simp [t₂,t₁,Tape.write,hd,h4,evalOp,Nat.cast_add,h18,h20]
  let t₃ := t₂.write 18 ((D+4:Nat):ℝ)
  have hr₃ : (binary .add 18 18 20).Runs sem t₂ t₃ 1 := by
    simpa only [t₃,hinc₂] using binary_runs t₂ .add 18 18 20
  have hp₃ : t₃.read 18 = ((D+4:Nat):ℝ) := by simp [t₃,Tape.write]
  have hword : t₃.read 21 = t.read S := by simp [t₃,t₂,t₁,Tape.write,h21]
  let t₄ := t₃.write (D+4) (t.read S)
  have hr₄ : (store 18 21).Runs sem t₃ t₄ 1 := by
    simpa only [t₄,hword] using store_runs t₃ 18 21 (D+4) hp₃
  have hinc₄ : evalOp .add (t₄.read 18) (t₄.read 20) = ((D+8:Nat):ℝ) := by
    simp [t₄,t₃,t₂,t₁,Tape.write,h4,evalOp,Nat.cast_add,h14,Ne.symm h16,h20]
    ring
  let t₅ := t₄.write 18 ((D+8:Nat):ℝ)
  have hr₅ : (binary .add 18 18 20).Runs sem t₄ t₅ 1 := by
    simpa only [t₅,hinc₄] using binary_runs t₄ .add 18 18 20
  have hinc₅ : evalOp .add (t₅.read 18) (t₅.read 20) = ((D+12:Nat):ℝ) := by
    simp [t₅,t₄,t₃,t₂,t₁,Tape.write,h4,evalOp,Nat.cast_add,Ne.symm h16,h20]
    ring
  let t₆ := t₅.write 18 ((D+12:Nat):ℝ)
  have hr₆ : (binary .add 18 18 20).Runs sem t₅ t₆ 1 := by
    simpa only [t₆,hinc₅] using binary_runs t₅ .add 18 18 20
  have hinc₆ : evalOp .add (t₆.read 16) (t₆.read 19) = ((S+1:Nat):ℝ) := by
    simp [t₆,t₅,t₄,t₃,t₂,t₁,Tape.write,hs,h1,evalOp,Nat.cast_add,h12,h15,h16,h19]
  let u := t₆.write 16 ((S+1:Nat):ℝ)
  have hr₇ : (binary .add 16 16 19).Runs sem t₆ u 1 := by
    simpa only [u,hinc₆] using binary_runs t₆ .add 16 16 19
  refine ⟨u,((((((hr₁.thenDo hr₂).thenDo hr₃).thenDo hr₄).thenDo hr₅).thenDo hr₆).thenDo hr₇),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [u,Tape.write]
  · simp [u,t₆,t₅,t₄,t₃,t₂,t₁,Tape.write,h13,h17]
  · simp [u,t₆,Tape.write]
  · simp [u,t₆,t₅,t₄,t₃,t₂,t₁,Tape.write,h1,h15,h19]
  · simp [u,t₆,t₅,t₄,t₃,t₂,t₁,Tape.write,h4,Ne.symm h16,h20]
  · simp [u,t₆,t₅,t₄,t₃,t₂,t₁,Tape.write,Ne.symm h16,Ne.symm h18]
  · simp [u,t₆,t₅,t₄,Tape.write,h12,h14]
  · intro a ha
    have hlt : 24 ≤ a := Nat.le_of_not_gt (fun h => ha (.inl h))
    have hne : a ≠ D := fun h => ha (.inr (.inl h))
    have hne' : a ≠ D+4 := fun h => ha (.inr (.inr h))
    have hA : a ≠ 16 := by omega
    have hB : a ≠ 18 := by omega
    have hC : a ≠ 21 := by omega
    simp [u,t₆,t₅,t₄,t₃,t₂,t₁,Tape.write,hne,hne',hA,hB,hC]

-- Sketch: A nonempty suffix copies its first actual source word
-- and updates the source/marker cursors. The source array precedes
-- the packet range, so the body's stores leave later source cells
-- unchanged. The suffix preserves both cells of the first packet,
-- since its write set contains only subsequent packet positions.
theorem runs (S D n : Nat) (t : Memory) (hs : t.read 16 = (S:ℝ))
    (he : t.read 17 = ((S+n:Nat):ℝ)) (hd : t.read 18 = (D:ℝ))
    (h1 : t.read 19 = 1) (h4 : t.read 20 = 4) (hS : 25 ≤ S) (hD : S+n ≤ D) :
    ∃ u, code.Runs sem t u (8*n+1) ∧
      u.read 16 = ((S+n:Nat):ℝ) ∧ u.read 17 = t.read 17 ∧
      u.read 18 = ((D+12*n:Nat):ℝ) ∧ u.read 19 = 1 ∧ u.read 20 = 4 ∧
      (∀ j < n, u.read (D+12*j) = 1 ∧ u.read (D+12*j+4) = t.read (S+j)) ∧
      PreservesOutside t u (fun a => a<24 ∨ payloadCell D n a) := by
  induction n generalizing S D t with
  | zero =>
    have ht : sem.exec (equal 16 17) t = (some true,t) := equal_true t _ _ (by rw [hs,he]; simp)
    exact ⟨t,CodeFragment.until_stop ht,by simpa using hs,rfl,by simpa using hd,h1,h4,
      fun j hj => (Nat.not_lt_zero j hj).elim,fun _ _ => rfl⟩
  | succ n ih =>
    have ht : sem.exec (equal 16 17) t = (some false,t) := by
      apply equal_false
      rw [hs,he]
      exact_mod_cast (show S ≠ S+(n+1) by omega)
    obtain ⟨v,hv,hs',he',hd',h1',h4',hm,hp,hfr⟩ := body_runs S D t hs hd h1 h4 (by omega)
    have hend' : v.read 17 = (((S+1)+n:Nat):ℝ) := by
      rw [he',he,show S+(n+1)=S+1+n by omega]
    obtain ⟨u,hu,hs'',he'',hd'',h1'',h4'',hpack,hrest⟩ := ih (S+1) (D+12) v hs' hend' hd' h1' h4'
      (by omega) (by omega)
    refine ⟨u,?_,?_,he''.trans he',?_,h1'',h4'',?_,?_⟩
    · simpa only [show 7+(8*n+1)+1=8*(n+1)+1 by omega,code] using CodeFragment.until_step ht hv hu
    · simpa [Nat.add_assoc,Nat.add_comm n 1] using hs''
    · convert hd'' using 2 <;> omega
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero]
        have hnot (a : Nat) (ha : a=D ∨ a=D+4) : ¬(a<24 ∨ payloadCell (D+12) n a) := by
          rintro (h | ⟨i,hi,h | h⟩) <;> omega
        exact ⟨(hrest D (hnot D (.inl rfl))).trans hm,
          (hrest (D+4) (hnot (D+4) (.inr rfl))).trans hp⟩
      | succ j =>
        have hh := hpack j (by omega)
        have hread := hfr (S+1+j) (by rintro (h | h | h) <;> omega)
        constructor
        · convert hh.1 using 2 <;> omega
        · have hv' := hh.2.trans hread
          convert hv' using 2 <;> omega
    · intro a ha
      apply (hrest a ?_).trans (hfr a ?_)
      · rintro (h | ⟨j,hj,hj'⟩)
        · exact ha (.inl h)
        · apply ha
          right
          refine ⟨j+1,by omega,?_⟩
          rcases hj' with h | h <;> [left; right] <;> omega
      · rintro (h | h | h)
        · exact ha (.inl h)
        · exact ha (.inr ⟨0,by omega,Or.inl (by simpa using h)⟩)
        · exact ha (.inr ⟨0,by omega,Or.inr (by simpa using h)⟩)

end MachineKit.RealExpanded.PacketScan
