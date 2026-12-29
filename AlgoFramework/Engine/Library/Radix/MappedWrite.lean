import Engine.Library.Radix.Write

/-! A selected indexed record may emit a different natural
payload. The cursor remains an exact filtered, mapped prefix,
with the same allocation bound as ordinary radix writes. -/

namespace Engine.Library.Radix

variable {A : Type}

def writeMapped (p : A → Bool) (f : A → Nat) (s : Cursor) (a : A) : Cursor :=
  if p a then (s.1+1,s.2.set s.1 (f a)) else s

-- Sketch: Each selected record consumes the next padded
-- slot, writing its mapped payload rather than the record
-- itself. The unselected record leaves the prefix unchanged.
theorem writeMapped_all (p : A → Bool) (f : A → Nat) (n : Nat) (xs : List A) (ys : List Nat)
    (h : ys.length+(xs.filter p).length ≤ n) :
    xs.foldl (writeMapped p f) (padded n ys) = padded n (ys++(xs.filter p).map f) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : p a = true
    · have hfit : ys.length+1+(xs.filter p).length ≤ n := by simpa [ha,Nat.add_assoc,Nat.add_comm 1] using h
      have he := write_one (fun _ => true) n (f a) ys rfl (by omega)
      simp only [List.foldl_cons,writeMapped,ha,if_true,List.filter_cons,List.map_cons]
      have he' : ((padded n ys).1+1,(padded n ys).2.set (padded n ys).1 (f a)) = padded n (ys++[f a]) := he
      rw [he',ih (ys++[f a]) (by simp; omega)]
      simp [List.append_assoc]
    · have he : p a = false := by cases h : p a <;> simp_all
      simp only [List.foldl_cons,writeMapped,he,if_false,List.filter_cons] at h ⊢
      exact ih ys h

end Engine.Library.Radix
