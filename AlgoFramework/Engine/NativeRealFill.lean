import Engine.NativeRealIndexedStorage
import Engine.CodeFragmentUntil

/-!
# Runtime-sized real-array initialization

Initialize an arbitrary real value into a contiguous array by a
single reusable native loop. Four scalar registers hold the cursor,
one-past-end address, constant one, and value. Every write is an
actual indirect store. A nonempty region consumes three native
instructions per entry (test, store, increment); one final test
also handles the empty region.
-/
namespace Engine.NativeReal.Fill
open Formalgo

/-- Four control cells are writable or reserved for this scan. -/
def reserved (r a : Nat) : Prop := r ≤ a ∧ a < r+4

/-- Store the value and advance the exact natural cursor. -/
def body (r : Nat) : Code :=
  (store r (r+3)).thenDo (binary .add r r (r+2))

/-- One finite control graph for every run-time region length. -/
def code (r : Nat) : Code := CodeFragment.repeatUntil (equal r (r+1)) (body r)

-- Sketch: The target is outside the reserved register block.
-- Storing the value therefore preserves the cursor, end and value
-- registers, and adding one advances the cursor exactly.
theorem body_runs (r D : Nat) (t : Memory) (hc : t.read r = (D:ℝ))
    (h1 : t.read (r+2) = 1) (hD : ¬reserved r D) :
    ∃ u, (body r).Runs sem t u 2 ∧
      u.read r = ((D+1:Nat):ℝ) ∧
      u.read (r+1) = t.read (r+1) ∧ u.read (r+2) = 1 ∧
      u.read (r+3) = t.read (r+3) ∧ u.read D = t.read (r+3) ∧
      PreservesOutside t u (fun a => reserved r a ∨ a=D) := by
  have hn : ∀ k < 4, r+k ≠ D := by
    intro k hk he
    apply hD
    unfold reserved
    omega
  have h0 : r ≠ D := by simpa using hn 0 (by decide)
  have h2 := hn 2 (by decide)
  let t₁ := t.write D (t.read (r+3))
  have hrun₁ := store_runs t r (r+3) D hc
  have hinc : evalOp .add (t₁.read r) (t₁.read (r+2)) = ((D+1:Nat):ℝ) := by
    simp [t₁,Tape.write,h0,h2,hc,h1,evalOp,Nat.cast_add]
  let u := t₁.write r ((D+1:Nat):ℝ)
  have hrun₂ : (binary .add r r (r+2)).Runs sem t₁ u 1 := by
    simpa only [u,hinc] using binary_runs t₁ .add r r (r+2)
  refine ⟨u,hrun₁.thenDo hrun₂,?_,?_,?_,?_,?_,?_⟩
  · simp [u,Tape.write]
  · simp [u,t₁,Tape.write,hn 1 (by decide),show r+1 ≠ r by omega]
  · simp [u,t₁,Tape.write,h2,h1,show r+2 ≠ r by omega]
  · simp [u,t₁,Tape.write,hn 3 (by decide),show r+3 ≠ r by omega]
  · simp [u,t₁,Tape.write,Ne.symm h0]
  · exact ((PreservesOutside.write t D _).trans (PreservesOutside.write t₁ r _)).mono
      (fun a ha => by
        rcases ha with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl ⟨le_rfl,by omega⟩)

-- Sketch: Test the cursor against the one-past-end register.
-- For a nonempty suffix perform the native body and use the
-- induction hypothesis. Its frame preserves the first written entry
-- while subsequent entries become equal to the same value register.
theorem runs (r D n : Nat) (t : Memory) (hc : t.read r = (D:ℝ))
    (he : t.read (r+1) = ((D+n:Nat):ℝ)) (h1 : t.read (r+2) = 1)
    (hD : ∀ a, D ≤ a → a < D+n → ¬reserved r a) :
    ∃ u, (code r).Runs sem t u (3*n+1) ∧
      u.read r = ((D+n:Nat):ℝ) ∧
      u.read (r+1) = t.read (r+1) ∧ u.read (r+2) = 1 ∧
      u.read (r+3) = t.read (r+3) ∧
      (∀ j < n, u.read (D+j) = t.read (r+3)) ∧
      PreservesOutside t u (fun a => reserved r a ∨ (D ≤ a ∧ a < D+n)) := by
  induction n generalizing t D with
  | zero =>
    have ht : sem.exec (equal r (r+1)) t = (some true,t) :=
      equal_true t _ _ (by rw [hc,he]; simp)
    exact ⟨t,CodeFragment.until_stop ht,by simpa using hc,rfl,h1,rfl,
      fun j hj => (Nat.not_lt_zero j hj).elim,fun _ _ => rfl⟩
  | succ n ih =>
    have ht : sem.exec (equal r (r+1)) t = (some false,t) := by
      apply equal_false
      rw [hc,he]
      exact_mod_cast (show D ≠ D+(n+1) by omega)
    obtain ⟨v,hv,hc',he',h1',hval',hw,hframe⟩ :=
      body_runs r D t hc h1 (hD D le_rfl (by omega))
    have hend' : v.read (r+1) = (((D+1)+n:Nat):ℝ) := by
      rw [he',he,show D+(n+1)=D+1+n by omega]
    obtain ⟨u,hu,hc'',he'',h1'',hval'',hfill,hrest⟩ := ih (D+1) v hc' hend' h1'
      (fun a ha hb => hD a (by omega) (by omega))
    refine ⟨u,?_,?_,he''.trans he',h1'',hval''.trans hval',?_,?_⟩
    · have hh := CodeFragment.until_step ht hv hu
      simpa only [show 2+(3*n+1)+1 = 3*(n+1)+1 by omega,code] using hh
    · simpa [Nat.add_assoc,Nat.add_comm n 1] using hc''
    · intro j hj
      cases j with
      | zero =>
        simpa using (hrest D (by
          intro h
          rcases h with h | h
          · exact hD D le_rfl (by omega) h
          · omega)).trans hw
      | succ j =>
        simpa [Nat.add_assoc,Nat.add_comm j 1] using (hfill j (by omega)).trans hval'
    · intro a ha
      have hA : ¬reserved r a := fun h => ha (.inl h)
      have hB : ¬(D ≤ a ∧ a < D+(n+1)) := fun h => ha (.inr h)
      apply (hrest a ?_).trans (hframe a ?_)
      · intro h
        rcases h with h | h
        · exact hA h
        · apply hB
          omega
      · intro h
        rcases h with h | h
        · exact hA h
        · apply hB
          omega

-- Sketch: Translate the successful scan's cell equations to the
-- standard represented-segment observation. Its external frame
-- retains all other segments outside the control and target ranges.
theorem segment_runs (r : Nat) (s : Segment) (t : Memory)
    (hc : t.read r = (s.base:ℝ)) (he : t.read (r+1) = ((s.base+s.length:Nat):ℝ))
    (h1 : t.read (r+2) = 1) (hdis : ∀ a, s.contains a → ¬reserved r a) :
    ∃ u, (code r).Runs sem t u (3*s.length+1) ∧
      s.Rep (fun _ => t.read (r+3)) u ∧
      PreservesOutside t u (fun a => reserved r a ∨ s.contains a) := by
  obtain ⟨u,hu,_,_,_,_,hvals,hframe⟩ := runs r s.base s.length t hc he h1
    (fun a ha hb => hdis a ⟨ha,hb⟩)
  exact ⟨u,hu,(fun j => hvals j.val j.isLt),hframe⟩

end Engine.NativeReal.Fill
