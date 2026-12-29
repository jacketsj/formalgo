import Engine.RationalResetPrefixScanWord

/-! The checked prefix scan agrees with the represented rational
recurrence, including at every reset and every intermediate prefix.
The proof requires only bounds for those exact stored words. -/

namespace Engine.RationalWords.ResetPrefixScan
open Engine

abbrev RatEvent := Nat × ℚ

def update (a : ℚ) (e : RatEvent) : ℚ := (if e.1=0 then 0 else a)+e.2

def prefixValue (xs : List RatEvent) (i : Nat) : ℚ :=
  (xs.take i).foldl update 0

def prefixes (xs : List RatEvent) : List ℚ :=
  (List.range xs.length).map (fun i => prefixValue xs (i+1))

def pack (C : Nat) (xs : List RatEvent) : Input :=
  (C,xs.length,xs.map (fun e => (e.1,encode e.2)))

structure Safe (C : Nat) (xs : List RatEvent) : Prop where
  input : ∀ e∈xs, Guard.within C (encode e.2)
  partials : ∀ i≤xs.length, Guard.within C (encode (prefixValue xs i))

theorem partial_succ (xs : List RatEvent) (i : Nat) (hi : i<xs.length) :
    prefixValue xs (i+1) = update (prefixValue xs i) xs[i] := by
  unfold prefixValue
  rw [List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem request_exact (C : Nat) (xs : List RatEvent) (i : Nat) (hi : i<xs.length)
    (a : List Words) :
    request (((pack C xs),(1,encode (prefixValue xs i),a)),i) =
      (C,1,encode (if xs[i].1=0 then 0 else prefixValue xs i),encode xs[i].2) := by
  unfold request pack
  simp [Coordinates.read,hi,show zero=encode 0 from rfl]
  split <;> rfl

theorem output_exact {C : Nat} {xs : List RatEvent} (h : Safe C xs) :
    output (pack C xs) = (1,(prefixes xs).map encode) := by
  let p := pack C xs
  let pre (i : Nat) := (List.range i).map (fun j => encode (prefixValue xs (j+1)))
  have loop (i : Nat) (hi : i≤xs.length) :
      (List.range i).foldl (step p) (initial p) =
      (1,encode (prefixValue xs i),pre i++List.replicate (xs.length-i) zero) := by
    induction i with
    | zero => simp [initial,p,pack,prefixValue,pre,show zero=encode 0 from rfl]
    | succ i ih =>
      have hlt : i<xs.length := hi
      simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [ih hlt.le]
      unfold step
      rw [request_exact C xs i hlt]
      have ha : Guard.within C (encode (if xs[i].1=0 then 0 else prefixValue xs i)) := by
        split
        · exact Guard.zero_within C
        · exact h.partials i hlt.le
      have hb := h.input xs[i] (List.getElem_mem hlt)
      have hr : Service.reply (1,encode (if xs[i].1=0 then 0 else prefixValue xs i),encode xs[i].2) =
          Service.scalar (encode (prefixValue xs (i+1))) := by
        rw [partial_succ xs i hlt]
        simp [Service.reply,update,add_encode]
      rw [Guard.run_exact ha hb (by rw [hr]; exact h.partials (i+1) hi),hr]
      unfold accept Service.scalar
      have he : xs.length-i = xs.length-(i+1)+1 := by omega
      simp only [min_self,pre,List.range_succ,List.map_append,List.map_cons,List.map_nil,he,List.replicate_succ]
      rw [List.set_append_right _ _ (by simp)]
      simp [List.append_assoc]
  unfold output scan
  change (let a := (List.range xs.length).foldl (step p) (initial p); (a.1,a.2.2)) = _
  rw [loop _ le_rfl]
  simp [pre,prefixes,List.map_map,Function.comp_def]

end Engine.RationalWords.ResetPrefixScan
