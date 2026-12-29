import BlockFlow.Impl.Fair.PairWords.Front
import BlockFlow.Impl.Fair.PairWords.ParamsExact
import BlockFlow.Impl.Fair.ForestWords.MaximumExact
import BlockFlow.Impl.Fair.IterationExact

/-! Exact fair-pair front from the original represented endpoints,
cut tables, capacity words and public scalar settings. The singleton
initialization and the retained arrays are identified directly;
the existing exact iteration and maximum-forest theorems supply the
actual source values. -/
namespace BlockFlow.Impl.Fair.PairWords.Front
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Impl.Fair BlockFlow.Impl.Fair.ForestWords
open CMGPrep.EndpointCells WeightLoop

variable {n₀ m₀ L : Nat} (x : Euler.Input n₀ m₀)

def data (rows : RowData n₀ m₀ L) (c : Fin m₀ → ℚ) (s t : Fin n₀)
    (ε q : ℚ) (N k D B W : Nat) : StepWords.Data n₀ m₀ L :=
  ⟨storedGraph x,rows,c,s,t,ε/4,ε/((24*(N:ℚ))*q),k,D,B,W⟩

def sourceInput (p : StepWords.Data n₀ m₀ L) (ε q : ℚ) (N : Nat) : Input :=
  (ArcRowsWords.sourceInput x,(ProgressWords.raw p.graph p.rows
      (initialData (V := ℚ) (m := m₀) p.s 0).cut).2,List.ofFn (encode ∘ p.base),
    (p.s.val,p.t.val,encode ε,encode q,N),
    (p.k,2^p.W,2^(gridWidth (p.D*2) (m₀*(2*2^p.B))),p.D*2))

variable (p : StepWords.Data n₀ m₀ L) (e q' : ℚ) (N₀ : Nat)
local notation "I" => sourceInput x p e q' N₀
local notation "a₀" => initialData (V := ℚ) (m := m₀) p.s 0

theorem paramInput_source : paramInput I=Params.sourceInput e q' N₀ (2^p.W) := rfl

private theorem marks_source :
    marks I=SweepWords.marks (a₀).cut := by
  unfold marks n graph sourceInput SweepWords.marks
  apply List.ext_getElem
  · simp [ArcRowsWords.sourceInput,NaturalIncidence.Endpoint.finiteInput]
  · intro i hi hj
    have h : i < n₀ := by simpa [initialData] using hj
    simp [mark,s,params,initialData]
    have he : (⟨i,h⟩ : Fin n₀)=p.s ↔ i=p.s.val := Fin.ext_iff
    simp only [he]

private theorem graph_source (hp : p.graph=storedGraph x) :
    (graph I).2.2=graphEdges p.graph := by
  rw [hp]
  rfl

private theorem zeroFlow :
    List.replicate m₀ zero=List.ofFn (encode ∘ (a₀).flow) := by
  simp [initialData,Function.comp_def,show zero=encode 0 from rfl]

theorem init_source (hp : p.graph=storedGraph x) :
    init ((encode p.theta,encode p.eta),I)=
      (IterationWords.input p a₀ N₀,encode e,encode q') := by
  unfold init initialState
  dsimp only
  rw [marks_source,graph_source x p e q' N₀ hp]
  change ((((2^p.W,encode p.theta,(SweepWords.marks (a₀).cut,graphEdges p.graph),
    List.ofFn (encode ∘ p.base),List.replicate m₀ zero),
    (p.config,(ProgressWords.raw p.graph p.rows (a₀).cut).2),zero,0),N₀,0),encode e,encode q')=_
  rw [zeroFlow p]
  rfl

theorem prepared_source {b v : Nat} (hp : p.graph=storedGraph x)
    (ht : p.theta=e/4) (he : p.eta=e/((24*(N₀:ℚ))*q'))
    (hε : RatWidth b e) (hq : RatWidth b q') (hN : N₀ ≤ 2^v)
    (hB : 2*b+v+6 ≤ p.B) (hW : p.B ≤ p.W) :
    prepared I=(IterationWords.input p a₀ N₀,encode e,encode q') := by
  obtain ⟨hparams,_,_,_⟩ := Params.output_source hε hq hN hB
    (Nat.pow_le_pow_right (by decide) hW)
  unfold prepared paramStage
  rw [paramInput_source,hparams,←ht,←he]
  exact init_source x p e q' N₀ hp

theorem forestInput_source (hp : p.graph=storedGraph x) (z : Iterated)
    (a : IterationData ℚ n₀ m₀) (h : z.1.1=p.input a) :
    forestInput z=Maximum.sourceInput x p.base p.W := by
  unfold forestInput
  rw [h]
  unfold StepWords.Data.input ResidualBoxWords.input ProgressWords.input
  have hmarks : (SweepWords.marks a.cut).length=n₀ := by simp [SweepWords.marks]
  have he : (graphEdges p.graph).length=m₀ := List.length_ofFn
  simp only [hmarks,he]
  rw [hp]
  rfl

set_option maxHeartbeats 2000000 in
-- Keep the live iteration and forest source computations as named expressions.
/-- The physical front obtains the original exact iteration result,
its exact maximum forest, and the retained raw epsilon/quality
words needed by final correction. -/
theorem output_source {D d w l r b v : Nat} (hp : p.graph=storedGraph x)
    (ht : p.theta=e/4) (he : p.eta=e/((24*(N₀:ℚ))*q'))
    (hε : RatWidth b e) (hq : RatWidth b q') (hN : N₀ ≤ 2^v)
    (hB : 2*b+v+6 ≤ p.B)
    (hroom : IterationWords.Room p a₀ D d w l N₀) (hv : StepWords.Valid p l r) :
    ∃ a z, evalRat (pairParamsM e q' N₀)=some (p.theta,p.eta) ∧
      evalRat (iterationM p.graph p.base p.s p.t p.theta p.eta p.directed N₀)=some (some a) ∧
      evalRat (maxForestM x p.base)=some z ∧
      (output I).1.1=p.input a ∧
      (output I).2=(BlockFlow.Gen.ForestRoute.Words.postorderWords z.value,encode e,encode q') := by
  have hW : p.B ≤ p.W := by have := hv.space; omega
  have hprep := prepared_source x p e q' N₀ hp ht he hε hq hN hB hW
  obtain ⟨a,ha,hinput⟩ := IterationWords.output_exact hroom hv
  let y := IterationWords.output (IterationWords.input p a₀ N₀)
  have hy : y.1=p.input a := hinput
  have hw : ∀ i, RatWidth p.W (p.base i) := by
    intro i
    have hden := hroom.denominator
    have hmag := hroom.magnitude
    exact ((hroom.capacity i).width hroom.grid).mono (by have := hv.space; omega)
  obtain ⟨z,hz,hout⟩ := Maximum.output_source x p.base hw
  have hforest := forestInput_source x p hp (y,encode e,encode q') a hy
  refine ⟨a,z,?_,?_,hz,?_,?_⟩
  · rw [ht,he]
    exact Params.source_eval _ _ _
  · unfold iterationM
    rw [evalRat_bind,evalRat_ask]
    change evalRat (IterationWords.source p a₀ N₀)=_
    exact ha
  · unfold output
    rw [forestStage_eq,hprep]
    exact hy
  · unfold output
    rw [forestStage_eq,hprep]
    change ((Maximum.output (forestInput (y,encode e,encode q'))).2,encode e,encode q')=_
    rw [hforest,hout]

/-- The actual initialized zero flow satisfies the common-grid
room premise whenever the fixed stage budget covers all remaining
iterations. -/
theorem initialRoom {D d w l : Nat} (hc : Trace.Cells D w p.base)
    (hd : GridSize d D) (hg : D*Grid.factor p.k^N₀ ∣ p.D)
    (hden : d+(1+l)*N₀ ≤ p.B) (hmag : w+Trace.advanceBits l*N₀ ≤ p.B) :
    IterationWords.Room p a₀ D d w l N₀ :=
  ⟨hc,⟨fun _ => GridValue.zero,GridValue.zero⟩,hd,hg,hden,hmag⟩

end BlockFlow.Impl.Fair.PairWords.Front
