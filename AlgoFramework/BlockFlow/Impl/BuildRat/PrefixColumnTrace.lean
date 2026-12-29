import BlockFlow.Impl.BuildRat.SweepColumnCaps
import BlockFlow.Impl.BuildRat.PrefixWidthTrace

/-! An unconditional prefix operand bound from the actual sparse
column records. Stable sorting preserves each common denominator and
the structural capacity bounds the number of summands. -/

namespace BlockFlow.Impl.BuildRat
open Engine BlockFlow.Gen BlockFlow.Spec

variable {q : Nat}

/-- Prefix words need at most the denominator's width plus the
magnitude's width and the logarithm of the number of entries. -/
def prefixColumnWidth (C V : Nat) : Nat := 2*C+V+1

theorem prefixColumn_trace {C V d : Nat} (hd : 0 < d) (hdC : d ≤ 2^C)
    (a : ℚ) (xs : List (Fin q × ℚ)) (count : Nat) (hlen : count+xs.length ≤ 2^V)
    (ha : Denom d a) (hm : |a| ≤ ((count*2^C : Nat) : ℚ))
    (hs : ∀ z ∈ xs, Denom d z.2 ∧ |z.2| ≤ (2^C : Nat)) :
    RatWidthTrace (prefixColumnWidth C V) (Build.prefixRecordsM a xs) := by
  induction xs generalizing a count with
  | nil => exact RatTrace.pure _
  | cons e es ih =>
    have he := hs e (by simp)
    have hc : count ≤ 2^V := by omega
    have hmag : |a| ≤ (2^(C+V) : Nat) := hm.trans (by
      exact_mod_cast (show count*2^C ≤ 2^(C+V) from by
        rw [Nat.add_comm C V,Nat.pow_add]
        exact Nat.mul_le_mul_right _ hc))
    have haw : RatWidth (prefixColumnWidth C V) a :=
      (ha.width hd hmag hdC le_rfl).mono (by unfold prefixColumnWidth; omega)
    have hew : RatWidth (prefixColumnWidth C V) e.2 :=
      (he.1.width hd he.2 hdC le_rfl).mono (by unfold prefixColumnWidth; omega)
    have hnext : |a+e.2| ≤ (((count+1)*2^C : Nat) : ℚ) := by
      apply (abs_add_le _ _).trans
      rw [Nat.add_mul,Nat.cast_add,Nat.one_mul]
      exact add_le_add hm he.2
    rw [Build.prefixRecordsM]
    refine (RatTrace.ask (P := OpWidth (prefixColumnWidth C V)) (q := .add a e.2) ⟨haw,hew⟩ rfl).atValue rfl ?_
    exact (ih (a+e.2) (count+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hlen)
      (ha.add he.1) hnext (fun z hz => hs z (List.mem_cons_of_mem _ hz))).bind
      (fun _ _ => trivial) (fun _ _ => RatTrace.pure _)

variable {n m J L K C V : Nat}

theorem sortedColumn_caps (s : Build.State ℚ m J L K)
    (hc : ColumnCaps s.1 C) (hp : Build.payload s ≤ 2^V) (j : Fin (L+J)) :
    ∃ d, 0 < d ∧ d ≤ 2^C ∧
      (Buckets.row (Build.finishStoragePlan s).value.sorted j).length ≤ 2^V ∧
      ∀ z ∈ Buckets.row (Build.finishStoragePlan s).value.sorted j,
        Denom d z.2 ∧ |z.2| ≤ (2^C : Nat) := by
  let sorted := (Build.finishStoragePlan s).value.sorted
  have hsize : Buckets.size sorted ≤ 2^V := by
    have he := Build.finishStoragePlan_sorted_size s
    change Buckets.size sorted = _ at he
    rw [he]
    unfold Build.payload Build.cells at hp
    omega
  have hlen : (Buckets.row sorted j).length ≤ Buckets.size sorted :=
    Finset.single_le_sum (f := fun i => (Buckets.row sorted i).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨d,hd,hD,hs⟩ := hc j
  refine ⟨d,hd,hD,hlen.trans hsize,?_⟩
  intro z hz
  rw [Build.finishStoragePlan_value,Buckets.sortRows_eq,Buckets.close_read] at hz
  exact hs z (List.mem_mergeSort.mp hz)

/-- The original measured finish never needs a downstream payload
width witness to bound its own rational queries. -/
theorem finishWork_columnTrace {x : IpmIn ℚ n m J L K}
    {coefs : Fin (m+(m+J)) → ℚ×ℚ×ℚ} {f0 : Fin (m+(m+K)) → ℚ}
    {negOne : ℚ} (s : Build.State ℚ m J L K) (hc : ColumnCaps s.1 C)
    (hp : Build.payload s ≤ 2^V) (hn : RatWidth (prefixColumnWidth C V) negOne)
    (hh : RatWidth (prefixColumnWidth C V) x.h) :
    RatWidthTrace (prefixColumnWidth C V) (Build.finishWork x 0 negOne coefs f0 s) := by
  unfold Build.finishWork Build.prefixesM
  apply RatTrace.bind (post := fun _ => True)
  · apply RatTrace.gatherWork
    intro j
    obtain ⟨d,hd,hD,hlen,hcol⟩ := sortedColumn_caps s hc hp j
    exact prefixColumn_trace hd hD 0 _ 0 (by simpa using hlen) (Denom.zero d) (by simp) hcol
  · exact fun _ _ => trivial
  · intro _ _
    exact (RatTrace.ask (q := .div negOne x.h) ⟨hn,hh⟩ rfl).atValue rfl (RatTrace.pure _)

end BlockFlow.Impl.BuildRat
