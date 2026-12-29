import Engine.NativeRealIndexedStorage
import Engine.CodeFragmentUntil

/-!
# Runtime-sized physical array copy

Copy a contiguous real array to a disjoint destination with a
single reusable control graph. The two cursors, source end, constant
one and temporary scalar use five reserved register cells. Each
iteration performs one indirect load, one indirect store and two
increments. The final equality test also handles empty regions.
-/
namespace Engine.NativeReal.Copy
open Formalgo

/-- The five control cells required by a copy scan. -/
def reserved (r a : Nat) : Prop := r ≤ a ∧ a < r+5

/-- Copy one scalar and advance both natural cursor registers. -/
def body (r : Nat) : Code :=
  (((load (r+4) r).thenDo (store (r+1) (r+4))).thenDo
    (binary .add r r (r+3))).thenDo (binary .add (r+1) (r+1) (r+3))

/-- Reuse the same four-instruction body at every visited cell. -/
def code (r : Nat) : Code := CodeFragment.repeatUntil (equal r (r+2)) (body r)

-- Sketch: Indirect loading reads the original source into the
-- temporary register. The destination lies outside the control
-- cells, so the native store preserves both cursors and constants.
-- Advance both cursors and combine the primitive write-set laws.
theorem body_runs (r S D : Nat) (t : Memory) (hs : t.read r = (S:ℝ))
    (hd : t.read (r+1) = (D:ℝ)) (h1 : t.read (r+3) = 1) (hD : ¬reserved r D) :
    ∃ u, (body r).Runs sem t u 4 ∧
      u.read r = ((S+1:Nat):ℝ) ∧ u.read (r+1) = ((D+1:Nat):ℝ) ∧
      u.read (r+2) = t.read (r+2) ∧ u.read (r+3) = 1 ∧
      u.read D = t.read S ∧ PreservesOutside t u (fun a => reserved r a ∨ a=D) := by
  have hn : ∀ k < 5, r+k ≠ D := by
    intro k hk he
    apply hD
    unfold reserved
    omega
  have h0 : r ≠ D := by simpa using hn 0 (by decide)
  have h2 := hn 2 (by decide)
  have h3 := hn 3 (by decide)
  let t₁ := t.write (r+4) (t.read S)
  have hr₁ := load_runs t (r+4) r S hs
  have hd' : t₁.read (r+1) = (D:ℝ) := by
    simp [t₁,Tape.write,hd,show r+1 ≠ r+4 by omega]
  let t₂ := t₁.write D (t₁.read (r+4))
  have hr₂ := store_runs t₁ (r+1) (r+4) D hd'
  have hsrc : evalOp .add (t₂.read r) (t₂.read (r+3)) = ((S+1:Nat):ℝ) := by
    simp [t₂,t₁,Tape.write,h0,h3,hs,h1,evalOp,Nat.cast_add,
      show r ≠ r+4 by omega,show r+3 ≠ r+4 by omega]
  let t₃ := t₂.write r ((S+1:Nat):ℝ)
  have hr₃ : (binary .add r r (r+3)).Runs sem t₂ t₃ 1 := by
    simpa only [t₃,hsrc] using binary_runs t₂ .add r r (r+3)
  have hdst : evalOp .add (t₃.read (r+1)) (t₃.read (r+3)) = ((D+1:Nat):ℝ) := by
    simp [t₃,t₂,t₁,Tape.write,hn 1 (by decide),h3,hd,h1,evalOp,Nat.cast_add,
      show r+1 ≠ r by omega,show r+3 ≠ r by omega,
      show r+1 ≠ r+4 by omega,show r+3 ≠ r+4 by omega]
  let u := t₃.write (r+1) ((D+1:Nat):ℝ)
  have hr₄ : (binary .add (r+1) (r+1) (r+3)).Runs sem t₃ u 1 := by
    simpa only [u,hdst] using binary_runs t₃ .add (r+1) (r+1) (r+3)
  refine ⟨u,((hr₁.thenDo hr₂).thenDo hr₃).thenDo hr₄,?_,?_,?_,?_,?_,?_⟩
  · simp [u,t₃,Tape.write,show r ≠ r+1 by omega]
  · simp [u,Tape.write]
  · simp [u,t₃,t₂,t₁,Tape.write,h2,show r+2 ≠ r by omega,
      show r+2 ≠ r+1 by omega,show r+2 ≠ r+4 by omega]
  · simp [u,t₃,t₂,t₁,Tape.write,h3,h1,show r+3 ≠ r by omega,
      show r+3 ≠ r+1 by omega,show r+3 ≠ r+4 by omega]
  · simp [u,t₃,t₂,t₁,Tape.write,Ne.symm h0,Ne.symm (hn 1 (by decide))]
  · exact ((((PreservesOutside.write t (r+4) _).trans
      (PreservesOutside.write t₁ D _)).trans (PreservesOutside.write t₂ r _)).trans
        (PreservesOutside.write t₃ (r+1) _)).mono (fun a ha => by
          rcases ha with ((rfl | rfl) | rfl) | rfl
          · exact Or.inl ⟨by omega,by omega⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨le_rfl,by omega⟩
          · exact Or.inl ⟨by omega,by omega⟩)

-- Sketch: Copy the head cell, maintaining both current cursors.
-- Disjoint source and destination ranges ensure the head store
-- leaves all future source cells unchanged. The suffix's write-set
-- law guarantees that it also leaves the head destination intact.
theorem runs (r S D n : Nat) (t : Memory) (hs : t.read r = (S:ℝ))
    (hd : t.read (r+1) = (D:ℝ)) (he : t.read (r+2) = ((S+n:Nat):ℝ))
    (h1 : t.read (r+3) = 1)
    (hS : ∀ a, S ≤ a → a < S+n → ¬reserved r a)
    (hD : ∀ a, D ≤ a → a < D+n → ¬reserved r a)
    (hdis : S+n ≤ D ∨ D+n ≤ S) :
    ∃ u, (code r).Runs sem t u (5*n+1) ∧
      u.read r = ((S+n:Nat):ℝ) ∧ u.read (r+1) = ((D+n:Nat):ℝ) ∧
      u.read (r+2) = t.read (r+2) ∧ u.read (r+3) = 1 ∧
      (∀ j < n, u.read (D+j) = t.read (S+j)) ∧
      PreservesOutside t u (fun a => reserved r a ∨ (D ≤ a ∧ a < D+n)) := by
  induction n generalizing t S D with
  | zero =>
    have ht : sem.exec (equal r (r+2)) t = (some true,t) :=
      equal_true t _ _ (by rw [hs,he]; simp)
    exact ⟨t,CodeFragment.until_stop ht,by simpa using hs,by simpa using hd,rfl,h1,
      fun j hj => (Nat.not_lt_zero j hj).elim,fun _ _ => rfl⟩
  | succ n ih =>
    have ht : sem.exec (equal r (r+2)) t = (some false,t) := by
      apply equal_false
      rw [hs,he]
      exact_mod_cast (show S ≠ S+(n+1) by omega)
    obtain ⟨v,hv,hs',hd',he',h1',hw,hframe⟩ :=
      body_runs r S D t hs hd h1 (hD D le_rfl (by omega))
    have hend' : v.read (r+2) = (((S+1)+n:Nat):ℝ) := by
      rw [he',he,show S+(n+1)=S+1+n by omega]
    obtain ⟨u,hu,hs'',hd'',he'',h1'',hcopy,hrest⟩ := ih (S+1) (D+1) v hs' hd' hend' h1'
      (fun a ha hb => hS a (by omega) (by omega))
      (fun a ha hb => hD a (by omega) (by omega)) (by omega)
    refine ⟨u,?_,?_,?_,he''.trans he',h1'',?_,?_⟩
    · have hh := CodeFragment.until_step ht hv hu
      simpa only [show 4+(5*n+1)+1 = 5*(n+1)+1 by omega,code] using hh
    · simpa [Nat.add_assoc,Nat.add_comm n 1] using hs''
    · simpa [Nat.add_assoc,Nat.add_comm n 1] using hd''
    · intro j hj
      cases j with
      | zero =>
        simpa using (hrest D (by
          intro h
          rcases h with h | h
          · exact hD D le_rfl (by omega) h
          · omega)).trans hw
      | succ j =>
        have hh := (hcopy j (by omega)).trans (hframe (S+1+j) (by
          intro h
          rcases h with h | h
          · exact hS _ (by omega) (by omega) h
          · omega))
        simpa [Nat.add_assoc,Nat.add_comm j 1] using hh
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

-- Sketch: Translate the cell-wise copy result into the two segment
-- representations. Source and all other disjoint segments survive
-- because the write set excludes their addresses.
theorem segment_runs (r : Nat) (src dst : Segment) (t : Memory)
    (xs : Fin src.length → ℝ) (hx : src.Rep xs t) (hlen : dst.length = src.length)
    (hs : t.read r = (src.base:ℝ)) (hd : t.read (r+1) = (dst.base:ℝ))
    (he : t.read (r+2) = ((src.base+src.length:Nat):ℝ)) (h1 : t.read (r+3) = 1)
    (hS : ∀ a, src.contains a → ¬reserved r a)
    (hD : ∀ a, dst.contains a → ¬reserved r a)
    (hdis : src.base+src.length ≤ dst.base ∨ dst.base+dst.length ≤ src.base) :
    ∃ u, (code r).Runs sem t u (5*src.length+1) ∧ src.Rep xs u ∧
      dst.Rep (fun j => xs (j.cast hlen)) u ∧
      PreservesOutside t u (fun a => reserved r a ∨ dst.contains a) := by
  obtain ⟨u,hu,_,_,_,_,hvals,hframe⟩ := runs r src.base dst.base src.length t hs hd he h1
    (fun a ha hb => hS a ⟨ha,hb⟩) (fun a ha hb => hD a ⟨ha,by rwa [hlen]⟩)
    (by simpa [hlen] using hdis)
  have hf : PreservesOutside t u (fun a => reserved r a ∨ dst.contains a) := by
    simpa [Segment.contains,hlen] using hframe
  refine ⟨u,hu,hf.rep hx ?_,?_,hf⟩
  · intro a ha he
    rcases he with h | h
    · exact hS a ha h
    · unfold Segment.contains at ha h
      omega
  · intro j
    have hj : j.val < src.length := by rw [← hlen]; exact j.isLt
    exact (hvals j.val hj).trans (hx (j.cast hlen))

end Engine.NativeReal.Copy
