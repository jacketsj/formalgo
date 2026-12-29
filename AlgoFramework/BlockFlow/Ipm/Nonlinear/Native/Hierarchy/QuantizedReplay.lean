import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.GraphReplay
import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.QuantizedSource

/-! # Exact coupling of the quantized native request and binary source

The rational-to-real method coupling is applied at integer capacities.
Both sign reductions use one and the same binary decoder, including
zero padding. Thus the native source program returns exactly the
ordered family and cursor of the quantized binary cut source.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Services BlockFlow.Impl.Sampling
open BlockFlow.Ipm.Driver PriceRep BlockFlow.Impl.Level
open BlockFlow.MaxFlow.WordFlow.Installed

-- Sketch: Eliminate a deterministic scalar call or lower its
-- sign request. The two digit sources are the same unit question.
theorem realDigits {A : Type} (p : Method (BlockFlow.Impl.Level.Ret ℝ) A) :
    Replay.digits (realSigns p) = p.link Tape.Installed.bitReduction := by
  induction p with
  | done x => rfl
  | call q k ih =>
    cases q with
    | scalar q => exact ih (evalOp q)
    | signs n T =>
      change (signTape Tape.bitDraw n T >>= fun x => Replay.digits (realSigns (k x))) =
        (signTape Tape.bitDraw n T >>= fun x => (k x).link Tape.Installed.bitReduction)
      congr 1
      funext x
      exact ih x

-- Sketch: Relate every scalar answer at the actual integer input,
-- then erase the successful rational wrapper after lowering signs.
theorem rational_replay {n m : ℕ} (G : Digraph n m) (u : Fin m → ℕ) (B a : ℕ)
    (xs : List Nat) (i : ℕ) :
    Replay.run xs (roundedBuilderRat G (fun e => (u e:ℚ)) B a) i =
      let f := BinaryReplay.run xs ((roundedBuilderReal G (fun e => (u e:ℝ)) B a).link
        Tape.Installed.bitReduction) i
      (some f.1,f.2) := by
  have h := roundedBuilderRat_link_of_fair G (fun e => (u e:ℚ)) B a (fairLink B (gameExponent a))
  have hc : (fun e => ((u e:ℚ):ℝ)) = fun e => (u e:ℝ) := by funext e; simp
  rw [hc] at h
  unfold Replay.run
  rw [SignLink.eq h,Replay.digits_map,realDigits,BinaryReplay.run_map]

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

-- Sketch: Instantiate the native graph replay at the public
-- scale and the actual quantized capacities. The family observation
-- forgets row order only after the identical family is returned.
theorem quantized_replay (X : I.Coord → ℝ) (hX : InRange I d.R X) (W : ℕ)
    (xs : List Nat) (i : ℕ)
    (h : ControlWords.Adequate (I.n+I.m,I.m+I.m,cutSize d.R,gameExponent (a+1),
      scaleBits d.R,inputDenom (scaleBits d.R),2^W)) :
    ∃ (f : Family (I.n+I.m)) (j : ℕ),
      graph (graphInput (splitGraph I.G) (numerators d X) (cutSize d.R) (a+1)
        (scaleBits d.R) W xs i) = (1,DriverWords.familyWords f,j) ∧
      BinaryReplay.run xs (approximationDraw d a X) i = (Tape.Installed.familyCuts (some f),j) := by
  obtain ⟨f,j,hr,hg⟩ := graph_replay (splitGraph I.G) (numerators d X)
    (scaleBits d.R) (a+1) W xs i h (fun e => (numerator_bounds d X hX e).2.2.2)
  refine ⟨f,j,hg,?_⟩
  rw [rational_replay] at hr
  unfold approximationDraw
  rw [BinaryReplay.run_map]
  change (Tape.Installed.familyCuts _,_) = _
  have he := congrArg (fun z => (z.1.join,z.2)) hr
  change (BinaryReplay.run xs ((roundedBuilderReal (splitGraph I.G)
      (fun e => (numerators d X e:ℝ)) (cutSize d.R) (a+1)).link
      Tape.Installed.bitReduction) i) = (some f,j) at he
  rw [he]

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy
