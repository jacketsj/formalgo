import Engine.NativeRealProgram.Fetch

/-! Generic dispatch of a runtime natural tag to a finite list of
native instruction fragments. Only the selected branch runs, and the
dispatch overhead includes both literal assignments and comparisons.
-/

namespace Engine.NativeReal.RegisterProgram.Dispatch
open Formalgo

abbrev Branch := Nat × Code

def lookup (tag : Nat) : List Branch → Option Code
  | [] => none
  | b :: bs => if tag = b.1 then some b.2 else lookup tag bs

def code (tag test : Nat) : List Branch → Code
  | [] => .skip Instruction
  | b :: bs => (constant test b.1).thenDo
      (.choose (equal tag test) b.2 (code tag test bs))

-- Sketch: Each test writes only the discriminator scratch cell.
-- A matching branch may therefore use the original registers, and
-- the returned continuation charges the exact number of tested tags.
theorem route (tag test k : Nat) (bs : List Branch) (c : Code) (t : Memory)
    (ht : tag ≠ test) (hk : t.read tag = (k : ℝ))
    (h : lookup k bs = some c) :
    ∃ u n, n ≤ 2 * bs.length ∧
      PreservesOutside t u (fun a => a = test) ∧
      ∀ {v w}, c.Runs sem u v w → (code tag test bs).Runs sem t v (n+w) := by
  induction bs generalizing t with
  | nil => simp [lookup] at h
  | cons b bs ih =>
    let t1 := t.write test (b.1 : ℝ)
    have h1 := constant_runs t test (b.1 : ℝ)
    have htag : t1.read tag = (k : ℝ) := by simp [t1,Tape.write,ht,hk]
    have htest : t1.read test = (b.1 : ℝ) := by simp [t1,Tape.write]
    by_cases he : k = b.1
    · have hc : b.2 = c := by simpa [lookup,he] using h
      have heq : sem.exec (equal tag test) t1 = (some true,t1) :=
        equal_true _ _ _ (by rw [htag,htest,he])
      refine ⟨t1,2,by simp,PreservesOutside.write t test _,?_⟩
      intro v w hv
      rw [← hc] at hv
      have hr := h1.thenDo (CodeFragment.Runs.choose_true (no := code tag test bs) heq hv)
      simpa only [code,show 1+(w+1)=2+w by omega] using hr
    · have hl : lookup k bs = some c := by simpa [lookup,he] using h
      have heq : sem.exec (equal tag test) t1 = (some false,t1) :=
        equal_false _ _ _ (by rw [htag,htest]; exact_mod_cast he)
      obtain ⟨u,n,hn,hframe,hcont⟩ := ih t1 htag hl
      refine ⟨u,n+2,by simp; omega,fun a ha =>
        (hframe a ha).trans (PreservesOutside.write t test _ a ha),?_⟩
      intro v w hv
      have hr := h1.thenDo (CodeFragment.Runs.choose_false (yes := b.2) heq (hcont hv))
      simpa only [code,show 1+(n+w+1)=n+2+w by omega] using hr

end Engine.NativeReal.RegisterProgram.Dispatch
