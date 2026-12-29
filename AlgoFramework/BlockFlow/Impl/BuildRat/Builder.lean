import BlockFlow.Impl.BuildRat.Output
import BlockFlow.Impl.BuildRat.Residual
import BlockFlow.Impl.BuildRat.Cuts
import BlockFlow.Impl.BuildRat.Loads
import BlockFlow.Impl.BuildSpec

/-!
# Executing the full sparse builder over rationals

The finite interpreter follows the same loops as the exact-real
specification. Structural information and ordering are unchanged.
This result requires no geometric promise on the input.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

variable (x : IpmIn ℚ n m J L K)

-- Sketch: Interpret the constants and indexed scans in program order.
-- Commute the column sort with the cast before taking prefix sums.
theorem builder : Mapped output (buildDataM x) (buildDataM x.real) := by
  unfold buildDataM l3a_buildDataM
  refine (constant 0).bind fun z => ?_
  refine (constant 1).bind fun o => ?_
  refine (constant (-1)).bind fun neg => ?_
  refine (constant 4).bind fun t => ?_
  refine (constant (1/4)).bind fun v => ?_
  refine (mul x.alpha x.h).bind fun d => ?_
  refine (array (balance x z) (fun _ => z) (List.finRange n)).bind fun b => ?_
  refine (array (capacity x) (fun _ => z) (List.finRange m)).bind fun u => ?_
  refine (array (load x z) (fun _ => z) (List.finRange J)).bind fun l => ?_
  refine (array (coefficient x o d) (fun _ => (z, z, z)) (List.finRange _)).bind fun f => ?_
  refine (array (fun i => f0 (f i).1 (f i).2.1 (f i).2.2)
    (fun _ => z) (List.finRange _)).bind fun a => ?_
  refine (accumulate (l3a_blockOfCoord x) a (List.finRange _) (fun _ => z)).bind fun w => ?_
  refine (cutLoop x (fun _ => []) (fun _ => []) b u z (List.finRange _) (fun _ => z)).bind
    fun s => ?_
  refine (flows x s.1 s.2.1 z t (List.finRange _)).bind fun y => ?_
  refine (loads x y.1 y.2 t v l s.2.2 (List.finRange _)).bind fun h => ?_
  have hp := array (scanValues z (sorted h.2.1)) (fun _ => []) (List.finRange _)
  rw [sorted_eq] at hp
  refine hp.bind fun pre => ?_
  refine (div neg x.h).bind fun lo => ?_
  unfold Mapped
  apply RatLink.pure
  have he := finish x h.1 (sorted h.2.1) z lo f w h.2.2 pre
  rw [sorted_eq] at he
  exact he

theorem buildResult :
    ∃ s, evalRat (buildDataM x) = some s ∧
      s.1.real = (buildVal x.real).1 ∧ realCoefs s.2 = (buildVal x.real).2 := by
  obtain ⟨s, hs, he⟩ := builder x
  exact ⟨s, hs, congrArg Prod.fst he, congrArg Prod.snd he⟩

end BlockFlow.Impl.BuildRat
