import Engine.NativeRealProgram.Execute
import Engine.CodeFragmentUntil

/-! The uniform runtime interpreter executes a packed sequence using a
single finite control graph. Each record takes at most twenty-seven
instructions, including the loop test. The final equality test charges
one instruction. The complete register bank and code stream occupy
their declared disjoint regions, with eleven scalar control cells.
-/

namespace Engine.NativeReal.RegisterProgram
open Formalgo

def body (r : Nat) : Code := (fetchRow r).thenDo (execute r)

def code (r : Nat) : Code := CodeFragment.repeatUntil (equal r (r+1)) (body r)

-- Sketch: Fetch only modifies the record cells and cursor. The
-- arithmetic step modifies its target, leaving the advanced cursor,
-- end address, and constant one available to the controller.
theorem body_runs (r p : Nat) (s : Segment) (v : Fin s.length → ℝ)
    (i : Step s.length) (t : Memory) (hs : s.Rep v t)
    (hc : t.read r = (p : ℝ)) (h1 : t.read (r+2) = 1)
    (hp : ∀ j : Fin 4, t.read (p+j.val) = i.row s j)
    (hd : ∀ j < 4, ¬reserved r (p+j))
    (hbank : ∀ a, s.contains a → ¬reserved r a) :
    ∃ u w, w ≤ 26 ∧ (body r).Runs sem t u w ∧ s.Rep (i.run v) u ∧
      u.read r = ((p+4 : Nat) : ℝ) ∧
      u.read (r+1) = t.read (r+1) ∧ u.read (r+2) = 1 ∧
      PreservesOutside t u (fun a => reserved r a ∨ s.contains a) := by
  obtain ⟨t1,hr1,hc1,hf,hfr1⟩ := fetchRow_runs r p t (i.row s) hc h1 hp hd
  have hv1 : s.Rep v t1 := hfr1.rep hs (fun a ha hw => hbank a ha (fetchWrites_reserved hw))
  obtain ⟨u,w,hw,hr2,hv2,hfr2⟩ := execute_runs r s v i t1 hv1 hf hbank
  have hkeep : ∀ a, a < r+3 → r ≤ a → u.read a = t1.read a := by
    intro a ha hb
    apply hfr2
    intro he
    rcases he with he | he
    · omega
    · apply hbank (s.addr i.target) (s.contains_addr i.target)
      rw [← he]
      exact ⟨hb,by omega⟩
  refine ⟨u,8+w,by omega,hr1.thenDo hr2,hv2,?_,?_,?_,?_⟩
  · exact (hkeep r (by omega) le_rfl).trans hc1
  · exact (hkeep (r+1) (by omega) (by omega)).trans
      (hfr1 _ (by unfold FetchWrites; omega))
  · exact (hkeep (r+2) (by omega) (by omega)).trans
      ((hfr1 _ (by unfold FetchWrites; omega)).trans h1)
  · intro a ha
    have hn1 : ¬ FetchWrites r a := fun h => ha (.inl (fetchWrites_reserved h))
    have hn2 : ¬ ExecWrites r (s.addr i.target) a := by
      intro h
      rcases h with h | h
      · apply ha (.inl ?_)
        unfold reserved
        omega
      · exact ha (.inr (h ▸ s.contains_addr i.target))
    exact (hfr2 a hn2).trans (hfr1 a hn1)

-- Sketch: The packed suffix remains intact because neither scratch
-- writes nor target updates intersect its region. Induction over
-- the record count uses exactly the same finite body at every step.
theorem runs (r p : Nat) (s : Segment) (is : Program s.length)
    (v : Fin s.length → ℝ) (t : Memory) (hs : s.Rep v t)
    (hc : t.read r = (p : ℝ)) (he : t.read (r+1) = ((p+4*is.length : Nat) : ℝ))
    (h1 : t.read (r+2) = 1) (hp : Packed s p is t)
    (hbank : ∀ a, s.contains a → ¬reserved r a)
    (hstream : ∀ a, p ≤ a → a < p+4*is.length →
      ¬reserved r a ∧ ¬s.contains a) :
    ∃ u w, w ≤ 27*is.length+1 ∧ (code r).Runs sem t u w ∧
      s.Rep (run is v) u ∧
      u.read r = ((p+4*is.length : Nat) : ℝ) ∧
      u.read (r+1) = t.read (r+1) ∧ u.read (r+2) = 1 ∧
      PreservesOutside t u (fun a => reserved r a ∨ s.contains a) := by
  induction is generalizing p v t with
  | nil =>
    have ht : sem.exec (equal r (r+1)) t = (some true,t) :=
      equal_true _ _ _ (by rw [hc,he]; simp)
    exact ⟨t,1,by simp,CodeFragment.until_stop ht,hs,by simpa using hc,rfl,h1,fun _ _ => rfl⟩
  | cons i is ih =>
    have ht : sem.exec (equal r (r+1)) t = (some false,t) := by
      apply equal_false
      rw [hc,he]
      exact_mod_cast (show p ≠ p+4*(i::is).length by simp)
    obtain ⟨t1,w1,hw1,hr1,hv1,hc1,he1,h1',hf1⟩ := body_runs r p s v i t hs hc h1 hp.1
      (fun j hj => (hstream (p+j) (by omega) (by simp; omega)).1) hbank
    have he' : t1.read (r+1) = (((p+4)+4*is.length : Nat) : ℝ) := by
      rw [he1,he,show p+4*(i::is).length=p+4+4*is.length by simp; omega]
    have hstream' : ∀ a, p+4 ≤ a → a < p+4+4*is.length →
        ¬reserved r a ∧ ¬s.contains a := by
      intro a ha hb
      apply hstream a
      · omega
      · simp only [List.length_cons]
        omega
    have hp' : Packed s (p+4) is t1 := hp.2.frame (fun a ha hb => by
      have hh := hstream' a ha hb
      exact hf1 a (fun e => e.elim hh.1 hh.2))
    obtain ⟨u,w2,hw2,hr2,hv2,hc2,he2,h1'',hf2⟩ :=
      ih (p+4) (i.run v) t1 hv1 hc1 he' h1' hp' hstream'
    refine ⟨u,w1+w2+1,by simp; omega,CodeFragment.until_step ht hr1 hr2,hv2,?_,
      he2.trans he1,h1'',fun a ha => (hf2 a ha).trans (hf1 a ha)⟩
    rw [hc2,show p+4+4*is.length=p+4*(i::is).length by simp; omega]

/-- Total extra physical cells for a represented register bank
and packed instructions, including the interpreter's control cells. -/
def cells {N : Nat} (is : Program N) : Nat := 11+N+4*is.length

end Engine.NativeReal.RegisterProgram
