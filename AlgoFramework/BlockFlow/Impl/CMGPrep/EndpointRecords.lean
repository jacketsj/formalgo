import BlockFlow.Impl.CMGPrep.EndpointCells

/-! # Exact execution of a sparse endpoint record sequence

The physical controller visits two virtual positions per record;
the semantic fold below applies the first and second endpoint
update consecutively. The same-grid magnitude grows by at most
twice the amount bound at each record, including equal endpoints.
-/

namespace BlockFlow.Impl.CMGPrep.EndpointCells

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

abbrev Record := Nat × Nat × Nat × Nat × ℚ

def pack (r : Record) : EndpointFold.Record := (r.1,r.2.1,r.2.2.1,r.2.2.2.1,encode r.2.2.2.2)

def firstUpdate (xs : List ℚ) (r : Record) : List ℚ :=
  update xs r.1 r.2.2.1 r.2.2.2.2

def secondUpdate (xs : List ℚ) (r : Record) : List ℚ :=
  update xs r.2.1 r.2.2.2.1 r.2.2.2.2

def applyRecord (xs : List ℚ) (r : Record) : List ℚ :=
  secondUpdate (firstUpdate xs r) r

def input (cap : Nat) (rs : List Record) (xs : List ℚ) : EndpointFold.Input :=
  ((cap,rs.length,rs.map pack),1,xs.map encode)

def applyPrefix (rs : List Record) (xs : List ℚ) (j : Nat) : List ℚ :=
  (rs.take j).foldl applyRecord xs

structure RecordBound (D M : Nat) (r : Record) : Prop where
  firstTag : r.2.2.1 = 1 ∨ r.2.2.1 = 2
  secondTag : r.2.2.2.1 = 1 ∨ r.2.2.2.1 = 2
  value : GridBound D M r.2.2.2.2

-- Sketch: Each endpoint contributes one same-grid update.
theorem applyRecord_bound {D J M : Nat} {r : Record} {xs : List ℚ}
    (hr : RecordBound D M r) (hx : Bounded D J xs) :
    Bounded D (J+M+M) (applyRecord xs r) :=
  update_bound (update_bound hx _ _ hr.value) _ _ hr.value

theorem applyPrefix_succ (rs : List Record) (xs : List ℚ) (j : Nat) (hj : j < rs.length) :
    applyPrefix rs xs (j+1) = applyRecord (applyPrefix rs xs j) rs[j] := by
  rw [applyPrefix,applyPrefix,List.take_succ_eq_append_getElem hj,List.foldl_append,List.foldl_cons,List.foldl_nil]

-- Sketch: At virtual index 2j the term projection reads record j
-- and selects its first target; index 2j+1 selects the second.
theorem term_even (rs : List Record) (j : Nat) (hj : j < rs.length) :
    EndpointFold.term (rs.length,rs.map pack) (2*j) =
      (rs[j].1,rs[j].2.2.1,encode rs[j].2.2.2.2) := by
  have hdiv : 2*j/2 = j := by omega
  have hmod : 2*j%2 = 0 := by omega
  simp [EndpointFold.term,EndpointFold.read,hdiv,hmod,
    List.getElem?_eq_getElem (by simpa using hj),pack]

theorem term_odd (rs : List Record) (j : Nat) (hj : j < rs.length) :
    EndpointFold.term (rs.length,rs.map pack) (2*j+1) =
      (rs[j].2.1,rs[j].2.2.2.1,encode rs[j].2.2.2.2) := by
  have hdiv : (2*j+1)/2 = j := by omega
  have hmod : (2*j+1)%2 = 1 := by omega
  simp [EndpointFold.term,EndpointFold.read,hdiv,hmod,
    List.getElem?_eq_getElem (by simpa using hj),pack]

-- Sketch: Separate the two guarded writes at the next virtual
-- positions. The second lookup observes the first replacement.
theorem pass_record {D J M K : Nat} (hD : 0 < D) (hK : J+M+M ≤ K)
    (rs : List Record) (j : Nat) (hj : j < rs.length)
    (hr : RecordBound D M rs[j]) (xs : List ℚ) (hx : Bounded D J xs) :
    let p := (2^(gridWidth D K),rs.length,rs.map pack)
    ScatterFold.step EndpointFold.term p
      (ScatterFold.step EndpointFold.term p (1,xs.map encode) (2*j)) (2*j+1) =
      (1,(applyRecord xs rs[j]).map encode) := by
  dsimp only
  have hfirst : ScatterFold.step EndpointFold.term (2^(gridWidth D K),rs.length,rs.map pack)
      (1,xs.map encode) (2*j) = (1,(firstUpdate xs rs[j]).map encode) := by
    unfold ScatterFold.step ScatterFold.request
    simp only [term_even rs j hj]
    exact accept_update hD (by omega) hr.firstTag xs hx _ _ hr.value
  rw [hfirst]
  unfold ScatterFold.step ScatterFold.request
  simp only [term_odd rs j hj]
  exact accept_update hD hK hr.secondTag _ (update_bound hx _ _ hr.value) _ _ hr.value

-- Sketch: At the applyPrefix of j records, the physical cursor has
-- consumed 2j positions and the table is the canonical encoding
-- of the semantic applyPrefix. The common-grid magnitude bound holds
-- at every iteration, so every guard returns success.
theorem output_exact {D J M K : Nat} (hD : 0 < D)
    (rs : List Record) (xs : List ℚ) (hxs : Bounded D J xs)
    (hr : ∀ r ∈ rs, RecordBound D M r) (hK : J+rs.length*(2*M) ≤ K) :
    EndpointFold.output (input (2^(gridWidth D K)) rs xs) =
      ((2^(gridWidth D K),rs.length,rs.map pack),1,(rs.foldl applyRecord xs).map encode) := by
  let p := (2^(gridWidth D K),rs.length,rs.map pack)
  have aux (j : Nat) (hj : j ≤ rs.length) :
      (List.range (2*j)).foldl (ScatterFold.step EndpointFold.term p) (1,xs.map encode) =
        (1,(applyPrefix rs xs j).map encode) ∧
      Bounded D (J+j*(2*M)) (applyPrefix rs xs j) := by
    induction j with
    | zero => simpa [applyPrefix] using hxs
    | succ j ih =>
      have he : j < rs.length := by omega
      obtain ⟨hi, hb⟩ := ih he.le
      have hrj := hr rs[j] (List.getElem_mem he)
      have hk := Nat.mul_le_mul_right (2*M) hj
      have hpass := pass_record hD (by rw [Nat.succ_mul] at hk; omega :
        J+j*(2*M)+M+M ≤ K) rs j he hrj _ hb
      rw [show 2*(j+1) = (2*j+1)+1 by omega,List.range_succ,List.foldl_append,
        List.foldl_cons,List.foldl_nil,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,hi]
      rw [applyPrefix_succ rs xs j he]
      refine ⟨hpass,?_⟩
      have h := applyRecord_bound hrj hb
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.mul_two,Nat.mul_comm 2 M] using h
  have h := (aux rs.length le_rfl).1
  unfold applyPrefix at h
  simp only [List.take_length] at h
  exact congrArg (fun a => (p,a)) h

end BlockFlow.Impl.CMGPrep.EndpointCells
