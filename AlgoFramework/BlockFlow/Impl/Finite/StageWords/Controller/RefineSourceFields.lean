import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyCorrect

/-! Exact scalar projections through a represented settings
frame. First project the symbolic settings record, then
substitute its actual computed public value. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open BlockFlow.Impl.Sampling BlockFlow.Impl.Settings BlockFlow.MaxFlow.Input

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (cfg : Config) (xs : List ℕ) (i : ℕ) (f : Family (P.n+P.redEdges))

-- Sketch: Each scalar is an explicit field projection through
-- a symbolic record, independent of its arithmetic content.
theorem preparedSF_a (u : SettingsData) : a (preparedSF P b S c q cfg xs i f u).1.1=cfg.1 := rfl
theorem preparedSF_ell (u : SettingsData) : ell (preparedSF P b S c q cfg xs i f u).1.1=b.ell := rfl
theorem preparedSF_g (u : SettingsData) : g (preparedSF P b S c q cfg xs i f u).1.1=cfg.2.1 := rfl
theorem preparedSF_bits (u : SettingsData) : bits (preparedSF P b S c q cfg xs i f u)=u.trial.bits := rfl

-- Sketch: Specialize the symbolic projection equations to the
-- original actual settings record without evaluating its fields.
theorem sourceSF_a : a (sourceSF P b S c q cfg xs i f).1.1=cfg.1 := preparedSF_a P b S c q cfg xs i f _
theorem sourceSF_ell : ell (sourceSF P b S c q cfg xs i f).1.1=b.ell := preparedSF_ell P b S c q cfg xs i f _
theorem sourceSF_g : g (sourceSF P b S c q cfg xs i f).1.1=cfg.2.1 := preparedSF_g P b S c q cfg xs i f _
theorem sourceSF_bits : bits (sourceSF P b S c q cfg xs i f)=(sourceSettings P b c cfg f).trial.bits :=
  preparedSF_bits P b S c q cfg xs i f _

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
