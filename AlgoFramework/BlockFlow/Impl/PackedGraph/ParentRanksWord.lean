import Engine.NaturalParentRanks
import BlockFlow.Impl.PackedGraph.Prepare

/-! # Physical marking and clearing of reusable parent scratch

The natural-word arrays agree with the existing represented
rank and membership vectors. Both passes touch exactly the
current parent's listed vertices. The compiled retained region
can be reused in a larger hierarchy controller without reloading
the global scratch arrays at every parent.
-/

namespace BlockFlow.Impl.PackedGraph

open Engine BlockFlow.Gen.IncidentPack

variable {n : Nat}

def markWord (b : Bool) : Nat := if b then 1 else 0

def scratchWords (marks : Vector Bool n) (ranks : Vector Nat n) : NaturalParentRanks.Scratch :=
  (marks.toList.map markWord,ranks.toList)

-- Sketch: Induct through the parent vertex list. Each natural
-- row replacement agrees with its represented vector write.
theorem rankFold_words (vs : List (Fin n)) (j : Nat) (marks : Vector Bool n) (ranks : Vector Nat n) :
    (vs.map Fin.val).foldl NaturalParentRanks.markStep (j,scratchWords marks ranks) =
      (j+vs.length,scratchWords (RowMarks.paint true vs marks) (paintRanks ranks j vs)) := by
  induction vs generalizing j marks ranks with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.foldl_cons,NaturalParentRanks.markStep,List.length_cons]
    have hs : ((scratchWords marks ranks).1.set v.val 1,(scratchWords marks ranks).2.set v.val j) =
        scratchWords (marks.set v.val true) (ranks.set v.val j) := by
      simp [scratchWords,Vector.toList_set,List.map_set,markWord]
    rw [hs,ih]
    simp only [RowMarks.paint,List.foldl_cons,paintRanks]
    congr 1
    omega

-- Sketch: The physical mark pass implements exactly the
-- prepared rank table and membership bits.
theorem rankPrepare_words (vs : List (Fin n)) (hn : vs.Nodup)
    (scratch : Scratch n) :
    (NaturalParentRanks.mark (vs.map Fin.val,scratchWords scratch.marks scratch.ranks)).2 =
      scratchWords (RankedParent.prepare vs hn scratch.marks scratch.clear scratch.ranks).marks
        (RankedParent.prepare vs hn scratch.marks scratch.clear scratch.ranks).ranks := by
  unfold NaturalParentRanks.mark
  rw [rankFold_words]
  rfl

-- Sketch: Clearing uses only the listed mark positions and
-- carries the rank array through unchanged.
theorem clearFold_words (vs : List (Fin n)) (marks : Vector Bool n) (ranks : Vector Nat n) :
    (vs.map Fin.val).foldl NaturalParentRanks.clearStep (scratchWords marks ranks) =
      scratchWords (RowMarks.paint false vs marks) ranks := by
  induction vs generalizing marks with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.foldl_cons,NaturalParentRanks.clearStep]
    have hs : ((scratchWords marks ranks).1.set v.val 0,(scratchWords marks ranks).2) =
        scratchWords (marks.set v.val false) ranks := by
      simp [scratchWords,Vector.toList_set,List.map_set,markWord]
    rw [hs,ih]
    rfl

theorem rankClear_words {vs : List (Fin n)} (r : RankedParent vs) :
    (NaturalParentRanks.clear (vs.map Fin.val,scratchWords r.marks r.ranks)).2 =
      scratchWords (RowMarks.paint false vs r.marks) r.ranks :=
  clearFold_words vs r.marks r.ranks

end BlockFlow.Impl.PackedGraph
