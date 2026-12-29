import BlockFlow.Impl.Level.WordTaskCost
import BlockFlow.Impl.Level.WordTaskCorrect

/-! The actual countdown's charge is bounded by the metered
task replay. The sole extra work is the initial arena allocation
and the final two fixed actions. -/
namespace BlockFlow.Impl.Level.WordController

open Engine WordArena

theorem price_observe {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (p : Algorithm node) {s : State} (h : Safe s) (h0 : 0<sp s) :
    price p s+2=taskCharge p (observe s) := by
  have ho := observe_last h h0
  unfold taskCharge
  rw [ho]
  dsimp only
  have hs := simple_eq s
  have hl : (observeTask s (frame s)).1.length=len (frame s) := by simp [observeTask,WordArena.read]
  unfold price
  by_cases hleaf : simpleLeaf s
  · rw [if_pos hleaf,if_pos (hs.mp hleaf)]
    unfold leafCharge scatterWork
    rw [hl]
    rfl
  · rw [if_neg hleaf,if_neg (fun h' => hleaf (hs.mpr h'))]
    unfold visitCharge readWork
    dsimp only
    rw [hl]
    have hv : taskVisit node (observe s).1 (observeTask s (frame s)).1=
        (visitStage node (readStage s)).1 := rfl
    rw [hv]
    unfold failed
    by_cases hf : (visitStage node (readStage s)).1.2.1≠1
    · rw [if_pos hf,if_pos hf]
      change 3*len (frame s)+4+WordVisit.work p (visitPrepare (readStage s)).1+
        (2*len (frame s)+5+3)+4+2 =
        3*len (frame s)+4+WordVisit.work p (visitPrepare (readStage s)).1+(2*len (frame s)+8)+6
      omega
    · rw [if_neg hf,if_neg hf]
      change 3*len (frame s)+4+WordVisit.work p (visitPrepare (readStage s)).1+
        (4*len (frame s)+12+3)+4+2 =
        3*len (frame s)+4+WordVisit.work p (visitPrepare (readStage s)).1+(4*len (frame s)+15)+6
      omega

theorem charge_le_tasks {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (p : Algorithm node) (hn : WordVisit.NodeLive node) (k : Nat) (s : State) (h : Safe s) :
    Countdown.charge flag (step node) (price p) k s ≤ taskRemainingCharge p (observe s)+1 := by
  induction k generalizing s with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    rw [Countdown.charge]
    split
    · next hf =>
      have h0 : 0<sp s := by unfold flag at hf; split at hf <;> omega
      have hp := price_observe p h h0
      have he := expand_charge p (observe s)
      rw [← observe_step hn h h0] at he
      have hi := ih (step node s) (progress hn h h0).1
      omega
    · omega

theorem observe_init (x : Input) :
    observe (init x)=
      ((x,(List.replicate (graphN x) 0,List.replicate (graphN x) 0),List.replicate (graphN x) 0),
        [(List.range (graphN x),H x,0,1)]) := by
  let s := init x
  have hi : tasks s=[root x] := by change ((List.replicate (H x+1) (default : Frame)).set 0 (root x)).take 1=_; simp [List.replicate_succ]
  have hr : observeTask s (root x)=(List.range (graphN x),H x,0,1) := by
    unfold observeTask
    have he : WordArena.read (root x,arena s)=List.range (graphN x) := by
      rw [read_exact _ (by simp [root,start,len,s,init,arena])]
      simp [root,start,len,s,init,arena]
    rw [he]
    rfl
  unfold observe
  change ((input s,scratch s,labels s),(tasks s).reverse.map (observeTask s))=_
  rw [hi,List.reverse_singleton,List.map_cons,List.map_nil,hr]
  rfl

theorem work_le_recursiveCharge {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (p : Algorithm node) (hn : WordVisit.NodeLive node) (x : Input) :
    work p x ≤ initWork x+
      recursiveCharge p (H x)
        (x,(List.replicate (graphN x) 0,List.replicate (graphN x) 0),List.replicate (graphN x) 0)
        (List.range (graphN x)) 0 1+2 := by
  have h := charge_le_tasks p hn (fuel (init x)) (init x) (init_safe x)
  rw [observe_init] at h
  simp only [taskRemainingCharge,finishCharge,Nat.add_zero] at h
  unfold work runWork Countdown.metered
  omega

end BlockFlow.Impl.Level.WordController
