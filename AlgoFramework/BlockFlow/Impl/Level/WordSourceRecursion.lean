import BlockFlow.Impl.Level.WordSourceChildren

/-! The raw recursive task observation exactly replays the represented
level driver, including child order, shared scratch and sign cursor.
Affine label prefixes implement the represented binary label merge. -/
namespace BlockFlow.Impl.Level.WordController
open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.CMGGame
variable {n m L : Nat} {G : Digraph n m} {cuts : List (Finset (Fin n))}

-- Sketch: Induct on remaining depth. The one compact visit supplies
-- exactly the represented callback reply. Both child lists and
-- affine label writes agree, so replay advances left before right.
theorem recursive_exact {raw : WordVisit.NodeInput → WordVisit.NodeOutput} {node : NodeCall (Ret ℚ) ℚ n m}
    {x : Level.Input ℚ G cuts L} (hx : x.inc=Incidence.make G) {c : WordVisit.Control} (hn : NodeReplay raw node x c)
    (fuel : Nat) (vs : List (Fin n)) (hv : vs.Nodup) (s : Scratch n) (xs : List Nat) (i : Nat)
    (a : List Nat) (q p : Nat) (hq : q<p) (hp : p*2^fuel≤cap (dataWords x c xs i s a).1) :
    ∃ (out : Labels n) (s' : Scratch n) (j : Nat),
      Replay.run xs (runM x node fuel vs hv s) i=(some (out,s'),j) ∧
      recursive raw fuel (dataWords x c xs i s a) (vs.map Fin.val) q p=dataWords x c xs j s' (writeRecords a out q p) := by
  induction fuel generalizing vs s i a q p with
  | zero =>
    refine ⟨Labels.leaf vs,s,i,rfl,?_⟩
    rw [write_leaf]
    rfl
  | succ fuel ih =>
    by_cases hvempty : vs.isEmpty=true
    · refine ⟨Labels.leaf vs,s,i,?_,?_⟩
      · rw [runM,if_pos hvempty]; rfl
      · have hm : (vs.map Fin.val).isEmpty=true := by simpa using hvempty
        rw [recursive,if_pos hm,write_leaf]; rfl
    · let z := taskVisit raw (dataWords x c xs i s a) (vs.map Fin.val)
      let prep := x.prepare vs hv s
      have hmap : ¬(vs.map Fin.val).isEmpty=true := by simpa using hvempty
      obtain ⟨out,j,he,hdata,hmask⟩ := source_visit hx hn vs hv s xs i a
      change Replay.run xs (node prep.1.2) i=(some out,j) at he
      change taskData (dataWords x c xs i s a) z=dataWords x c xs j prep.2 a at hdata
      change MaskRep z.2 out at hmask
      cases out with
      | none =>
        refine ⟨Labels.leaf vs,prep.2,j,?_,?_⟩
        · rw [runM,if_neg hvempty]
          rw [Replay.bind xs he]
          rfl
        · have hm : z.2.1≠1 := hmask
          rw [recursive,if_neg hmap]
          change (if z.2.1≠1 then writeLeaf (taskData (dataWords x c xs i s a) z) (vs.map Fin.val) q else _) = _
          rw [if_pos hm,hdata,write_leaf]
          rfl
      | some t =>
        let kids := x.children vs hv s t
        have hmask' : z.2=(1,if t.recurRight then 1 else 0,LocalFlagsWords.boolWords (Method.readVector t.mask)) := hmask
        have hchild := child_lists x vs hv s t
        have hleft := congrArg Prod.fst hchild
        have hright := congrArg Prod.snd hchild
        dsimp only at hleft hright
        have hqleft : q<2*p := by omega
        have hqright : q+p<2*p := by omega
        have hcap : 2*p*2^fuel≤cap (dataWords x c xs j prep.2 a).1 := by
          change 2*p*2^fuel≤LocalSetupWords.cap c
          change p*2^(fuel+1)≤LocalSetupWords.cap c at hp
          rw [pow_succ] at hp
          simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hp
        have hp' : 2*p≤LocalSetupWords.cap c := (Nat.le_mul_of_pos_right _ (by positivity : 0<2^fuel)).trans hcap
        have hq' : q+p≤LocalSetupWords.cap c := by omega
        have hk : children (dataWords x c xs j prep.2 a) (vs.map Fin.val,fuel+1,q,p) z.2=
            ((kids.left.map Fin.val,fuel,q,2*p),(kids.right.map Fin.val,if t.recurRight then fuel else 0,q+p,2*p)) := by
          rw [hmask']
          unfold children
          dsimp only
          change ((child (vs.map Fin.val) (LocalFlagsWords.boolWords (Method.readVector t.mask)) true,fuel+1-1,q,min (LocalSetupWords.cap c) (2*p)),
            (child (vs.map Fin.val) (LocalFlagsWords.boolWords (Method.readVector t.mask)) false,if (if t.recurRight then 1 else 0)=1 then fuel+1-1 else 0,min (LocalSetupWords.cap c) (q+p),min (LocalSetupWords.cap c) (2*p)))=_
          rw [hleft,hright,min_eq_right hp',min_eq_right hq']
          cases t.recurRight <;> rfl
        obtain ⟨l,sl,jl,hl,hlphys⟩ := ih kids.left kids.left_nodup prep.2 j a q (2*p) hqleft hcap
        by_cases hc : t.recurRight=true
        · obtain ⟨r,sr,jr,hr,hrphys⟩ := ih kids.right kids.right_nodup sl jl (writeRecords a l q (2*p)) (q+p) (2*p) hqright (by exact hcap)
          refine ⟨Labels.merge l r,sr,jr,?_,?_⟩
          · rw [runM,if_neg hvempty,Replay.bind xs he]
            change Replay.run xs (do
              let l' ← runM x node fuel kids.left kids.left_nodup prep.2
              let r' ← if t.recurRight then runM x node fuel kids.right kids.right_nodup l'.2 else pure (Labels.leaf kids.right,l'.2)
              pure (Labels.merge l'.1 r'.1,r'.2)) j=_
            rw [Replay.bind xs hl]
            simp only [hc,if_true]
            rw [Replay.bind xs hr]; rfl
          · rw [recursive,if_neg hmap]
            change (if z.2.1≠1 then _ else _) = _
            rw [if_neg (by rw [hmask']; simp),hdata,hk]
            dsimp only
            rw [hlphys]
            have hcont : z.2.2.1=1 := by rw [hmask']; simp [hc]
            rw [if_pos hcont,hrphys,write_merge]
        · refine ⟨Labels.merge l (Labels.leaf kids.right),sl,jl,?_,?_⟩
          · rw [runM,if_neg hvempty,Replay.bind xs he]
            change Replay.run xs (do
              let l' ← runM x node fuel kids.left kids.left_nodup prep.2
              let r' ← if t.recurRight then runM x node fuel kids.right kids.right_nodup l'.2 else pure (Labels.leaf kids.right,l'.2)
              pure (Labels.merge l'.1 r'.1,r'.2)) j=_
            rw [Replay.bind xs hl]
            simp only [hc,Bool.false_eq_true,if_false]
            rw [Replay.bind xs (Replay.done xs (Labels.leaf kids.right,sl) jl)]; rfl
          · rw [recursive,if_neg hmap]
            change (if z.2.1≠1 then _ else _) = _
            rw [if_neg (by rw [hmask']; simp),hdata,hk]
            dsimp only
            rw [hlphys]
            have hcont : z.2.2.1≠1 := by rw [hmask']; simp [hc]
            rw [if_neg hcont,write_merge,write_leaf]
            rfl
end BlockFlow.Impl.Level.WordController
