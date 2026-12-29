import Engine.FixedGridBlockTransitionMetric
import Engine.FixedGridBlockMetric

/-! Adding the sparse-write records to a verified response-call code
requires only the two new primitive words per row. The earlier response
metric can be reused without redoing all of its numeric bounds. -/

namespace Engine.FixedGrid.BlockTransition
open Formalgo Formalgo.Lib.IR

private theorem fit_fst {X Y : Type} [Code X Nat] [Code Y Nat]
    {cap : Nat} {x : X} {y : Y} (h : WordMetric.Fits cap (x,y)) : WordMetric.Fits cap x :=
  (WordMetric.prod_iff cap x y).1 h |>.1
private theorem fit_snd {X Y : Type} [Code X Nat] [Code Y Nat]
    {cap : Nat} {x : X} {y : Y} (h : WordMetric.Fits cap (x,y)) : WordMetric.Fits cap y :=
  (WordMetric.prod_iff cap x y).1 h |>.2

/-- The composed input has the earlier response metric up to a factor
two, if the added column id and fixed column sum fit the same cap. -/
theorem metric_le_of_solver (x : Input) {C : Nat} (h : inputMetric (solverInput x) ≤ C)
    (hnew : ∀ r ∈ x.1, r.1 ≤ C ∧ r.2.2.2.2.1 ≤ C) : inputMetric x ≤ 2*C := by
  have hf : WordMetric.Fits C (solverInput x) := fun w hw => (le_inputMetric _ hw).trans h
  have hblock := fit_fst hf
  have hrows := fit_fst hblock
  have hhead := fit_fst (fit_snd hblock)
  have hcaps := fit_snd (fit_snd hblock)
  have hcontrol : WordMetric.Fits C x.2 :=
    WordMetric.prod hhead (WordMetric.prod (fit_fst hcaps) (WordMetric.prod (fit_snd hcaps) (fit_snd hf)))
  have hl := length_le_inputMetric (solverInput x)
  rw [BlockSolve.code_length] at hl
  change 9*(x.1.map observedRow).length+18 ≤ inputMetric (solverInput x) at hl
  rw [List.length_map] at hl
  have hlen : x.1.length ≤ C := by omega
  have hr (r : Updates.Row) (hm : r ∈ x.1) : WordMetric.Fits C r := by
    have hlist := (WordMetric.list_iff C (x.1.map observedRow)).1 hrows
    have hp := hlist.2 (observedRow r) (List.mem_map.mpr ⟨r,hm,rfl⟩)
    exact WordMetric.prod (WordMetric.nat (hnew r hm).1)
      (WordMetric.prod (fit_fst hp) (WordMetric.prod (fit_fst (fit_snd hp))
        (WordMetric.prod (fit_fst (fit_snd (fit_snd hp)))
          (WordMetric.prod (WordMetric.nat (hnew r hm).2) (fit_snd (fit_snd (fit_snd hp)))))))
  have hfits := WordMetric.prod (WordMetric.list hlen hr) hcontrol
  apply WordMetric.metric_le (fun w hw => (hfits w hw).trans (by omega))
  rw [code_length]
  change 11 * x.1.length + 18 ≤ 2 * C
  omega

end Engine.FixedGrid.BlockTransition
