import Engine.NativeRealIndexedExpr

/-! # Compile indexed expressions and indirect assignments

Scratch cells form a single interval. Evaluating the right operand
one cell higher on the stack preserves the left operand at its base. -/
namespace Engine.NativeReal

open Formalgo

namespace IndexedExpr

def scratch (s k i : ℕ) := s ≤ i ∧ i < s+k

def Free (R : ℕ → Prop) (s k : ℕ) := ∀ j, R j → ¬scratch s k j

variable {t : Memory} {R : ℕ → Prop} {e : IndexedExpr} {v : ℝ}

theorem Free.slice {s k p n : ℕ} (h : Free R s k) (hp : s ≤ p) (hn : p+n ≤ s+k) :
    Free R p n := by
  intro j hj h'
  apply h j hj
  unfold scratch at *
  omega

theorem Computes.runs (h : Computes t R e v) (s : ℕ) (hf : Free R s e.space) :
    ∃ u, (e.emit s).Runs sem t u e.work ∧ u.read s = v ∧
      PreservesOutside t u (scratch s e.space) := by
  suffices ∀ z : Memory, (∀ j, R j → z.read j = t.read j) →
      ∃ u, (e.emit s).Runs sem z u e.work ∧ u.read s = v ∧
        PreservesOutside z u (scratch s e.space) from this t (fun _ _ => rfl)
  induction h generalizing s with
  | lit c =>
    intro z hz
    refine ⟨_,constant_runs z s c,by simp [Tape.write],?_⟩
    exact (PreservesOutside.write z s _).mono fun i hi => by
      subst i; exact ⟨le_rfl,by simp [space]⟩
  | @reg j _ hi h =>
    intro z hz
    refine ⟨_,copy_runs z s j,by simp [Tape.write,hz j hi,h],?_⟩
    exact (PreservesOutside.write z s _).mono fun i he => by
      subst i; exact ⟨le_rfl,by simp [space]⟩
  | @fetch p i _ hp hi hv ih =>
    intro z hz
    obtain ⟨u,hu,hr,hkeep⟩ := ih s hf z hz
    refine ⟨_,hu.thenDo (load_runs u s s i hr),?_,?_⟩
    · simp [Tape.write,hkeep i (hf i hi),hz i hi,hv]
    · refine (hkeep.trans (PreservesOutside.write u s _)).mono ?_
      rintro j (hj|rfl)
      · exact hj
      · exact ⟨le_rfl,Nat.lt_add_of_pos_right (space_pos p)⟩
  | @app op a b x y ha hb ia ib =>
    intro z hz
    rw [space] at hf
    have hl := hf.slice (p:=s) (n:=a.space) le_rfl (by omega)
    have hr := hf.slice (p:=s+1) (n:=b.space) (by omega) (by omega)
    obtain ⟨u,hu,hx,hs⟩ := ia s hl z hz
    obtain ⟨w,hw,hy,ht⟩ := ib (s+1) hr u
      (fun j hj => (hs j (hl j hj)).trans (hz j hj))
    have hwx : w.read s = x := (ht s (by unfold scratch; omega)).trans hx
    refine ⟨_,(hu.thenDo hw).thenDo (binary_runs w op s s (s+1)),?_,?_⟩
    · simp [Tape.write,hwx,hy]
    · refine ((hs.trans ht).trans (PreservesOutside.write w s _)).mono ?_
      intro j hj
      simp only [scratch,space] at hj ⊢
      rcases hj with (h|h)|h <;> omega

end IndexedExpr
end Engine.NativeReal
