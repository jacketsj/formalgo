import Engine.RationalHistoryStore
import MachineKit.RowChanges
import MachineKit.Retain

/-! # Bounded append of one sparse matching

An explicit local guard clips malformed records before the history
write. The sparse prefix is the only part visited. On valid word
records the guard is the identity; in all cases the original arrays
and arena sizes are preserved. -/
namespace Engine.RationalWords.HistoryReplay
open Engine MachineKit.Control

def clip (C : Nat) (e : ReplayDelta.Edge) : ReplayDelta.Edge :=
  (min C e.1,min C e.2.1,((min C e.2.2.1.1,min C e.2.2.1.2),min C e.2.2.2))
def guardRows (x : CommitInput) : List ReplayDelta.Edge :=
  (List.range (commitLength x)).map (fun i => clip (cap x.1) (Coordinates.read x.2 i))
def guarded (x : CommitInput) := commit (x.1,guardRows x)
def guardPlan : Algorithm (fun x : CommitInput => (x,guardRows x)) :=
  Algorithm.fillRows commitLength (fun x i => clip (cap x.1) (Coordinates.read x.2 i))
def moveGuard (z : CommitInput × List ReplayDelta.Edge) : CommitInput × List ReplayDelta.Edge := ((z.1.1,z.2),z.1.2)
def guardedKeep (x : CommitInput) : Env × List ReplayDelta.Edge × List ReplayDelta.Edge := (guarded x,guardRows x,x.2)
def guardedPlan : Algorithm guardedKeep := (((guardPlan.map moveGuard).thenDo (keepCommitPlan.first (List ReplayDelta.Edge))).map (fun z => (z.1.1,z.1.2,z.2)))
def guardedWork (x : CommitInput) := 5*stride x.1+14

-- Sketch: The clipped prefix has at most one sparse stride;
-- both its guard and the subsequent writes visit only that prefix.
theorem guarded_solves : guardedPlan.kernel.Solves (fun x y => y=guardedKeep x) guardedWork := by
  apply guardedPlan.correct.bound
  intro x
  have h := min_le_left (stride x.1) x.2.length
  change (commitLength x+1+(2*commitLength x+3)+1)+keepCommitPlan.cost (x.1,guardRows x)+1≤_
  have hc : keepCommitPlan.cost (x.1,guardRows x)≤2*stride x.1+8 := by
    change 1+1+(2*commitLength (x.1,guardRows x)+3+1)+1≤_
    have h' : commitLength (x.1,guardRows x)≤ stride x.1 := min_le_left ..
    omega
  change commitLength x≤ stride x.1 at h
  unfold guardedWork
  omega

-- Sketch: Under the declared cap the fields are unchanged. The
-- bounded indexed gather observes the same source take.
theorem guardRows_exact (x : CommitInput)
    (h : ∀ e∈x.2, clip (cap x.1) e=e) : guardRows x=x.2.take (stride x.1) := by
  apply List.ext_getElem
  · simp [guardRows,commitLength,min_comm]
  · intro i hi hj
    have hi' : i<x.2.length := by have hh := hj; simp only [List.length_take] at hh; exact hh.trans_le (min_le_right _ _)
    simp only [guardRows,List.getElem_map,List.getElem_range,List.getElem_take]
    simp [Coordinates.read,hi',h _ (List.getElem_mem hi')]

-- Sketch: Each new row's five fields are bounded by C.
theorem clip_fits {C M : Nat} (h : C < M) (e : ReplayDelta.Edge) : SizeOK M (clip C e) := by
  unfold clip
  simp only [SizeOK.pair_iff,SizeOK.nat_iff]
  exact ⟨(min_le_left ..).trans_lt h,(min_le_left ..).trans_lt h,⟨(min_le_left ..).trans_lt h,(min_le_left ..).trans_lt h⟩,(min_le_left ..).trans_lt h⟩

-- Sketch: Row replacement preserves the arena payload length;
-- the header's count is at most the old stride.
theorem guarded_live {M : Nat} (hm : 1 < M) {p : Env} (hp : SizeOK M p) (es : List ReplayDelta.Edge) : SizeOK (M+1) (guarded (p,es)) := by
  rcases p with ⟨C,F,n,R,j,d,cs,hist⟩
  simp only [SizeOK.pair_iff,SizeOK.nat_iff] at hp
  rcases hp with ⟨hC,hF,hn,hR,hj,hdg,hcs0,hist0⟩
  let x : CommitInput := ((C,F,n,R,j,d,cs,hist),es)
  let y : CommitInput := (x.1,guardRows x)
  have hd : ∀ a∈y.2, SizeOK (M+1) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact clip_fits (show C < M+1 by omega) _
  have hzero : SizeOK (M+1) (default : ReplayDelta.Edge) := by change SizeOK (M+1) (0,0,((0,0),0)); simp only [SizeOK.pair_iff,SizeOK.nat_iff]; omega
  have hread (i : Nat) : SizeOK (M+1) (Coordinates.read y.2 i) := by
    unfold Coordinates.read
    cases h : y.2[i]? with
    | none => exact hzero
    | some a => exact hd a (List.mem_of_getElem? h)
  have aux (is : List Nat) (s : List ReplayDelta.Edge) (hs : SizeOK (M+1) s) : SizeOK (M+1) (is.foldl (writeStep (R*j,y.2)) s) := by
    induction is generalizing s with
    | nil => exact hs
    | cons i is ih => rw [List.foldl_cons]; exact ih _ (SizeOK.rowSet hs (hread i))
  have hcs := SizeOK.set (hcs0.widen (Nat.le_succ _)) (i := j)
    (SizeOK.nat_iff.mpr (show commitLength y < M+1 from (show commitLength y ≤ R from min_le_left ..).trans_lt (by omega)))
  change SizeOK (M+1) (commit y)
  unfold commit
  change SizeOK (M+1) (C,F,n,R,j+1,d,cs.set j (commitLength y),writeOutput y)
  simp only [SizeOK.pair_iff,SizeOK.nat_iff]
  refine ⟨by omega,by omega,by omega,by omega,by omega,hdg.widen (Nat.le_succ _),hcs,?_⟩
  exact aux _ _ (hist0.widen (Nat.le_succ _))

instance : Growth guardedWork := by unfold guardedWork stride; infer_instance
noncomputable def guardTree : InvariantProgram guardPlan.kernel := .infer _
noncomputable def treeGuarded : InvariantProgram guardedPlan.kernel := .thenDo (.thenDo (.thenDo guardTree (.infer _)) (InvariantProgram.retain commitCode commitTree (List ReplayDelta.Edge))) (.infer _)
noncomputable def codeGuarded := compile_invariant_region(treeGuarded)
build_word guardedCompiled from (Mobile.certificate codeGuarded guarded_solves)
end Engine.RationalWords.HistoryReplay
