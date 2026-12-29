import Engine.RationalPairSum
import Engine.RationalArithmeticBounds

/-! Exact guarded reduction of aligned contribution records.
The caller supplies the common retained cap for each term
and prefix sum. The two independent scans return the exact
sums and preserve the producer success flag. -/

namespace Engine.RationalWords.PairSum

open Engine

-- Sketch: The source rows all carry the successful flag.
-- Taking their minimum from one therefore returns one.
theorem flag_exact (rs : List (ℚ × ℚ)) :
    flag (rs.map (fun r => (1,encode r.1,encode r.2))) = 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa [flag] using ih

-- Sketch: Each source term appears once in its corresponding
-- column and each exact prefix sum fits the retained cap.
-- Apply the existing guarded accumulator theorem to each column.
theorem output_exact (C : Nat) (rs : List (ℚ × ℚ))
    (h₁ : ∀ r ∈ rs, Guard.within C (encode r.1) ∧ Guard.within C (encode r.2))
    (h₂ : ∀ i ≤ rs.length,
      Guard.within C (encode (((rs.take i).map Prod.fst).sum)) ∧
      Guard.within C (encode (((rs.take i).map Prod.snd).sum))) :
    (output (C,rs.length,rs.map (fun r => (1,encode r.1,encode r.2)))).2 =
      (1,encode ((rs.map Prod.fst).sum),encode ((rs.map Prod.snd).sum)) := by
  let ys := rs.map (fun r => (1,encode r.1,encode r.2))
  let x : Input := (C,rs.length,ys)
  let a := firstInput (x,flag ys)
  let f (i : Nat) : Words := encode (((rs.take i).map Prod.fst).sum)
  let g (i : Nat) : Words := encode (((rs.take i).map Prod.snd).sum)
  have hflag : flag ys = 1 := flag_exact rs
  have hsize : a.1.2.1 = rs.length := by simp [a,firstInput,x,ys]
  have hft (i : Nat) (hi : i < rs.length) : (firstTerm (rs.length,ys) i).2 = encode rs[i].1 := by
    have hi' : i < ys.length := by simpa [ys] using hi
    simp [firstTerm,Coordinates.read,ys,List.getElem?_eq_getElem hi']
  have hst (i : Nat) (hi : i < rs.length) : (secondTerm (rs.length,ys) i).2 = encode rs[i].2 := by
    have hi' : i < ys.length := by simpa [ys] using hi
    simp [secondTerm,Coordinates.read,ys,List.getElem?_eq_getElem hi']
  have hfp (i : Nat) (hi : i < rs.length) : f (i+1) = encode (((rs.take i).map Prod.fst).sum+rs[i].1) := by
    unfold f
    rw [List.take_succ_eq_append_getElem hi,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,add_zero]
  have hgp (i : Nat) (hi : i < rs.length) : g (i+1) = encode (((rs.take i).map Prod.snd).sum+rs[i].2) := by
    unfold g
    rw [List.take_succ_eq_append_getElem hi,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,add_zero]
  have hfirst : IndexFold.output Prod.fst firstTerm a = (1,f rs.length) := by
    have h := IndexFold.output_exact Prod.fst firstTerm a f (by change (flag ys,zero) = (1,f 0); rw [hflag]; rfl)
      (by intro i hi; rw [hsize] at hi; exact (h₂ i hi).1)
      (by intro i hi; rw [hsize] at hi; change Guard.within C (firstTerm (rs.length,ys) i).2; rw [hft i hi];
          exact (h₁ _ (List.getElem_mem hi)).1)
      (by
        intro i hi
        rw [hsize] at hi
        change Service.reply (1,f i,(firstTerm (rs.length,ys) i).2) = Service.scalar (f (i+1))
        rw [hft i hi,hfp i hi]
        change Service.scalar (add (f i,encode rs[i].1)) = _
        unfold f
        rw [add_encode])
    rw [hsize] at h
    exact h
  have hfirst' : firstResult (x,flag ys) = ((C,rs.length,ys),1,f rs.length) := by
    unfold firstResult
    change ((C,rs.length,ys),IndexFold.output Prod.fst firstTerm a) = _
    rw [hfirst]
  let b : IndexFold.Input Table := ((C,rs.length,ys),1,zero)
  have hbsize : b.1.2.1 = rs.length := by simp [b,ys]
  have hsecond : IndexFold.output Prod.fst secondTerm b = (1,g rs.length) := by
    have h := IndexFold.output_exact Prod.fst secondTerm b g (by rfl)
      (by intro i hi; rw [hbsize] at hi; exact (h₂ i hi).2)
      (by intro i hi; rw [hbsize] at hi; change Guard.within C (secondTerm (rs.length,ys) i).2; rw [hst i hi];
          exact (h₁ _ (List.getElem_mem hi)).2)
      (by
        intro i hi
        rw [hbsize] at hi
        change Service.reply (1,g i,(secondTerm (rs.length,ys) i).2) = Service.scalar (g (i+1))
        rw [hst i hi,hgp i hi]
        change Service.scalar (add (g i,encode rs[i].2)) = _
        unfold g
        rw [add_encode])
    rw [hbsize] at h
    exact h
  change (secondResult (firstResult (x,flag ys))).2 = _
  rw [hfirst']
  simp only [secondResult]
  change ((IndexFold.output Prod.fst secondTerm b).1,f rs.length,(IndexFold.output Prod.fst secondTerm b).2) = _
  rw [hsecond]
  simp only [f,g,List.take_length]

end Engine.RationalWords.PairSum
