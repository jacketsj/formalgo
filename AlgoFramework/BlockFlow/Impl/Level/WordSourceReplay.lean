import BlockFlow.Impl.Level.WordTaskCorrect
import BlockFlow.Impl.Level.WordSourceRecursion
import BlockFlow.Impl.Level.WordRootScatter
import BlockFlow.Impl.Level.WordLabelBounds

/-! # Replay a complete depth-first level

From one compact provider contract the controller visits the
same parents, in order, and writes the exact full root vector.
The final cursor is part of the equality, so the next level
can resume on the same digit tape.
-/
namespace BlockFlow.Impl.Level.WordController

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.CMGGame
variable {n m L : Nat} {G : Digraph n m} {cuts : List (Finset (Fin n))}
variable {raw : WordVisit.NodeInput → WordVisit.NodeOutput} {node : NodeCall (Ret ℚ) ℚ n m}

def levelWords (x : Level.Input ℚ G cuts L) (c : WordVisit.Control)
    (xs : List Nat) (i : Nat) : Input :=
  (c,ParentWords.staticWords G x.top x.capacity x.members,xs,i)

theorem level_replay {x : Level.Input ℚ G cuts L} (hx : x.inc=Incidence.make G)
    {c : WordVisit.Control} (hn : NodeReplay raw node x c) (hl : WordVisit.NodeLive raw)
    (hc : 2^LocalSetupWords.depth c ≤ LocalSetupWords.cap c)
    (xs : List Nat) (i : Nat) :
    ∃ Q j, Replay.run xs (levelM x node (LocalSetupWords.depth c)) i = (some Q,j) ∧
      output raw (levelWords x c xs i) = (levelWords x c xs j,List.ofFn Q,1) ∧
      ∀ v, Q v ≤ LocalSetupWords.cap c := by
  let seed := List.replicate n 0
  let d := LocalSetupWords.depth c
  obtain ⟨out,s,j,hr,hm⟩ := recursive_exact hx hn d (List.finRange n)
    (List.nodup_finRange n) (Scratch.empty n) xs i seed 0 1 (by decide)
    (by rw [one_mul]; exact hc)
  let Q := Method.readVector (out.scatter (Vector.replicate n 0))
  have hout : output raw (levelWords x c xs i) = (levelWords x c xs j,List.ofFn Q,1) := by
    rw [output_recursive hl]
    have he : dataWords x c xs i (Scratch.empty n) seed =
        (levelWords x c xs i,(seed,seed),seed) := by
      unfold dataWords
      rw [root_scratch]
      rfl
    rw [he,ParentWords.finRange_values,show writeRecords seed out 0 1=List.ofFn Q from
      scatter_read out] at hm
    exact congrArg (fun z : Data => (z.1,z.2.2,(1:Nat))) hm
  refine ⟨Q,j,?_,hout,?_⟩
  · rw [levelM,Replay.bind xs hr]
    rfl
  · intro v
    apply output_label_cap hl (levelWords x c xs i)
    rw [hout]
    exact List.mem_ofFn.mpr ⟨v,rfl⟩

end BlockFlow.Impl.Level.WordController
