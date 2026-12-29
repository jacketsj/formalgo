import BlockFlow.Impl.Fair.CorrectionWords.Advance
import BlockFlow.Impl.Fair.CorrectionWords.Request

/-! # Physical layout after a flow reply

The balance scan hands the same edge column back for addition.
Use the original endpoint and mask lengths to identify its bounds.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

open BlockFlow.Impl.Finite.RationalService (guard_add guard_div)
variable {n m L D d w l r j : ℕ} {p : Data n m L} {a : Point n m}

variable {f : Fin m → ℚ} {b : Fin n → ℚ}

namespace Data

theorem mask_length (p : Data n m L) (a : Point n m) :
    (p.input a).1.1.1.1.length = n := by
  simp [input,ProgressWords.raw,ProgressWords.input,SweepWords.marks]

theorem edge_length (p : Data n m L) (a : Point n m) :
    (p.input a).1.1.1.2.length = m := List.length_ofFn

def actual (p : Data n m L) (a : Point n m) : Routed := (p.reply a,p.input a)

theorem pack_eq (hy : Solve.decode (n := n) (.inr f) (p.reply a)) :
    (packed (p.actual a)).1 = BalanceWords.input p.G a.demand f p.D p.B p.W := by
  simp only [packed,pack,actual,p.mask_length,p.edge_length,hy.2]
  rfl

theorem added_eq (hy : Solve.decode (n := n) (.inr f) (p.reply a)) :
    (amended (p.actual a)).1 =
      ((2^p.W,m,1,List.ofFn (encode ∘ f)),1,List.ofFn (encode ∘ a.total)) := by
  change ((2^p.W,(p.input a).1.1.1.2.length,1,(p.reply a).2),1,
      List.ofFn (encode ∘ a.total)) = _
  rw [p.edge_length,hy.2]

end Data

def replace (x : Input) (r t : Column) (k : Words) : Input :=
  ((x.1.1,r),x.2.1,x.2.2.1,k,t)

theorem update_eq (x : Routed) :
    update x = replace x.2 (Balance.output (packed x).1).2.2
      (ZipFold.output (amended x).1).2.2
      (Guard.run (x.2.2.2.1.2.2.1,4,x.2.2.2.2.1,((2,0),1))).2.1 := rfl

namespace Room
variable (h : Room p a D d w l (j+1)) (v : Valid p l r)
include h v

theorem half_eq :
    Guard.run (2^p.W,4,encode a.scale,((2,0),1)) = Service.scalar (encode (a.scale/2)) := by
  have hs := v.space
  obtain ⟨hd,hw⟩ := h.space
  have hh := (h.scaled.halve (l := l) p.k).factor
  unfold Trace.errBits at hw
  exact guard_div ((h.scaled.factor.width h.grid).mono (by omega))
    ((show RatWidth 2 2 by unfold RatWidth; decide).mono (by omega))
    ((hh.width (h.grid_step v)).mono (by unfold Trace.errBits; omega))

theorem sum_eq (hf : Trace.Cells (D*Grid.factor p.k) w f) :
    (ZipFold.output ((2^p.W,m,1,List.ofFn (encode ∘ f)),1,List.ofFn (encode ∘ a.total))).2 =
      (1,List.ofFn (encode ∘ (a.total + f))) := by
  have hs := v.space
  obtain ⟨hd,hw⟩ := h.space
  unfold Trace.errBits at hw
  apply ZipFold.output_of_run
  intro i
  have ha := (h.total i).enlarge (dvd_mul_right D (Grid.factor p.k))
  have hg := h.grid_step v
  exact guard_add ((ha.width hg).mono (by omega)) (((hf i).width hg).mono (by omega))
    (((ha.add (hf i)).width hg).mono (by omega))

-- Sketch: The three stored values are identified by the three
-- arithmetic contracts. All other fields return unchanged.
theorem update_exact (hy : Solve.decode (n := n) (.inr f) (p.reply a))
    (hf : Trace.Cells (D*Grid.factor p.k) w f)
    (hb : (Balance.output (BalanceWords.input p.G a.demand f p.D p.B p.W)).2 =
      (1,List.ofFn (encode ∘ b))) :
    update (p.actual a) = p.input (a.next f b) := by
  rw [update_eq,Data.pack_eq hy,hb,Data.added_eq hy,h.sum_eq v hf]
  change replace (p.input a) _ _ (Guard.run (2^p.W,4,encode a.scale,((2,0),1))).2.1 = _
  rw [h.half_eq v]
  rfl

end Room

end BlockFlow.Impl.Fair.CorrectionWords
