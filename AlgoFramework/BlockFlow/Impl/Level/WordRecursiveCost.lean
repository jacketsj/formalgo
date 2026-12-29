import BlockFlow.Impl.Level.WordSourceCost
import BlockFlow.Impl.Level.WordSourceRecursion
import BlockFlow.Impl.Level.WordTaskCostExact

/-! Sum the actual local charges along the exact represented
recursive path. The child incidence masses partition their
parent's mass, so the uniform node coefficient is multiplied by
only the represented depth and the original incidence mass. -/
namespace BlockFlow.Impl.Level.WordController

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Impl.PackedGraph
open BlockFlow.Impl.CMGGame

variable {n m L : Nat} {G : Digraph n m} {cuts : List (Finset (Fin n))}
variable {raw : WordVisit.NodeInput → WordVisit.NodeOutput}

private theorem depth_enlarge (K k M : Nat) :
    K*(1+M) ≤ K*(1+(3*k+1)*M) :=
  Nat.mul_le_mul_left K (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _)

private theorem leaf_source_le (x : Level.Input ℚ G cuts L) (vs : List (Fin n))
    (hv : vs.Nodup) (K k : Nat) (hK : 10≤K) :
    leafCharge (vs.map Fin.val) ≤ K*(1+(3*k+1)*Level.mass G vs) := by
  have hlen := Level.length_le_mass x vs hv
  unfold leafCharge
  rw [List.length_map]
  calc
    _ ≤ 10*(1+Level.mass G vs) := by omega
    _ ≤ K*(1+Level.mass G vs) := Nat.mul_le_mul_right _ hK
    _ ≤ _ := depth_enlarge K k _

private theorem split_allowance (K k M l r : Nat) (hM : 0<M) (h : l+r=M) :
    K*(1+M)+K*(1+(3*k+1)*l)+K*(1+(3*k+1)*r) ≤
      K*(1+(3*(k+1)+1)*M) := by
  calc
    _ = K*(1+M+2+(3*k+1)*M) := by rw [← h]; ring
    _ ≤ _ := Nat.mul_le_mul_left K (by
      rw [show (3*(k+1)+1)*M=(3*k+1)*M+3*M by ring]
      omega)

set_option maxHeartbeats 4000000 in
/-- Every actual represented node input has its local allowance,
and the source replay determines both child lists and the returned
scratch/cursor before the next charge. -/
theorem recursiveCharge_source_le {node : Level.NodeCall (Ret ℚ) ℚ n m}
    (p : Algorithm raw) {x : Level.Input ℚ G cuts L} (hx : x.inc=Incidence.make G)
    {c : WordVisit.Control} (hn : NodeReplay raw node x c) {A : Nat} (hprice : NodePriced p x c A)
    (fuel : Nat) (vs : List (Fin n)) (hv : vs.Nodup) (s : Scratch n) (xs : List Nat) (i : Nat)
    (a : List Nat) (q prefixWord : Nat) (hq : q<prefixWord)
    (hp : prefixWord*2^fuel≤cap (dataWords x c xs i s a).1) :
    recursiveCharge p fuel (dataWords x c xs i s a) (vs.map Fin.val) q prefixWord ≤
      sourceUnitPrice n cuts.length L A*(1+(3*fuel+1)*Level.mass G vs) := by
  let K := sourceUnitPrice n cuts.length L A
  have hK : 10≤K := sourceUnitPrice_ge n cuts.length L A
  induction fuel generalizing vs s i a q prefixWord with
  | zero =>
    change leafCharge (vs.map Fin.val) ≤ _
    exact leaf_source_le x vs hv K 0 hK
  | succ fuel ih =>
    by_cases hvempty : vs.isEmpty=true
    · have hm : (vs.map Fin.val).isEmpty=true := by simpa using hvempty
      rw [recursiveCharge,if_pos hm]
      exact leaf_source_le x vs hv K (fuel+1) hK
    · have hmap : ¬(vs.map Fin.val).isEmpty=true := by simpa using hvempty
      have hpositive := Level.mass_pos (G:=G) vs (by simpa using hvempty)
      let z := taskVisit raw (dataWords x c xs i s a) (vs.map Fin.val)
      let prep := x.prepare vs hv s
      obtain ⟨out,j,he,hdata,hmask⟩ := source_visit hx hn vs hv s xs i a
      change Replay.run xs (node prep.1.2) i=(some out,j) at he
      change taskData (dataWords x c xs i s a) z=dataWords x c xs j prep.2 a at hdata
      change MaskRep z.2 out at hmask
      have hvisit := visitCharge_source_le p x hx c hprice vs hv s xs i a
      cases out with
      | none =>
        have hf : z.2.1≠1 := hmask
        rw [recursiveCharge,if_neg hmap]
        change (if z.2.1≠1 then visitCharge p (dataWords x c xs i s a) (vs.map Fin.val) else _)≤_
        rw [if_pos hf]
        exact hvisit.trans (depth_enlarge K (fuel+1) _)
      | some t =>
        let kids := x.children vs hv s t
        have hmask' : z.2=(1,if t.recurRight then 1 else 0,LocalFlagsWords.boolWords (Method.readVector t.mask)) := hmask
        have hchild := child_lists x vs hv s t
        have hleft := congrArg Prod.fst hchild
        have hright := congrArg Prod.snd hchild
        dsimp only at hleft hright
        have hqleft : q<2*prefixWord := by omega
        have hqright : q+prefixWord<2*prefixWord := by omega
        have hcap : 2*prefixWord*2^fuel≤cap (dataWords x c xs j prep.2 a).1 := by
          change 2*prefixWord*2^fuel≤LocalSetupWords.cap c
          change prefixWord*2^(fuel+1)≤LocalSetupWords.cap c at hp
          rw [pow_succ] at hp
          simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hp
        have hp' : 2*prefixWord≤LocalSetupWords.cap c :=
          (Nat.le_mul_of_pos_right _ (by positivity : 0<2^fuel)).trans hcap
        have hq' : q+prefixWord≤LocalSetupWords.cap c := by omega
        have hk : children (dataWords x c xs j prep.2 a) (vs.map Fin.val,fuel+1,q,prefixWord) z.2=
            ((kids.left.map Fin.val,fuel,q,2*prefixWord),
              (kids.right.map Fin.val,if t.recurRight then fuel else 0,q+prefixWord,2*prefixWord)) := by
          rw [hmask']
          unfold children
          dsimp only
          change ((child (vs.map Fin.val) (LocalFlagsWords.boolWords (Method.readVector t.mask)) true,
              fuel+1-1,q,min (LocalSetupWords.cap c) (2*prefixWord)),
            (child (vs.map Fin.val) (LocalFlagsWords.boolWords (Method.readVector t.mask)) false,
              if (if t.recurRight then 1 else 0)=1 then fuel+1-1 else 0,
              min (LocalSetupWords.cap c) (q+prefixWord),min (LocalSetupWords.cap c) (2*prefixWord)))=_
          rw [hleft,hright,min_eq_right hp',min_eq_right hq']
          cases t.recurRight <;> rfl
        obtain ⟨l,sl,jl,hl,hlphys⟩ := recursive_exact hx hn fuel kids.left kids.left_nodup prep.2 xs j a q
          (2*prefixWord) hqleft hcap
        have hL := ih kids.left kids.left_nodup prep.2 j a q (2*prefixWord) hqleft hcap
        have hmass := Level.children_mass x vs hv s t
        change Level.mass G kids.left+Level.mass G kids.right=Level.mass G vs at hmass
        rw [recursiveCharge,if_neg hmap]
        change (if z.2.1≠1 then _ else _)≤_
        rw [if_neg (by rw [hmask']; simp),hdata,hk]
        dsimp only
        rw [hlphys]
        by_cases hc : t.recurRight=true
        · have hcont : z.2.2.1=1 := by rw [hmask']; simp [hc]
          rw [if_pos hcont]
          have hR := ih kids.right kids.right_nodup sl jl (writeRecords a l q (2*prefixWord))
            (q+prefixWord) (2*prefixWord) hqright hcap
          exact (Nat.add_le_add (Nat.add_le_add hvisit hL) hR).trans
            (split_allowance K fuel _ _ _ hpositive hmass)
        · have hcont : z.2.2.1≠1 := by rw [hmask']; simp [hc]
          rw [if_neg hcont]
          have hR := leaf_source_le x kids.right kids.right_nodup K fuel hK
          exact (Nat.add_le_add (Nat.add_le_add hvisit hL) hR).trans
            (split_allowance K fuel _ _ _ hpositive hmass)

end BlockFlow.Impl.Level.WordController
