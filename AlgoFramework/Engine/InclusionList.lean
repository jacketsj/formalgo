import Engine.FieldInclusion

/-! List operations commute with injective representations. -/

namespace Engine.Inclusion

variable {A X : Type}

theorem listLength (d : Inclusion A X) (xs : List A) :
    xs.length = (d.list.encode xs).length :=
  (List.length_map d.encode).symm

theorem listSet (d : Inclusion A X) (xs : List A) (i : Nat) (a : A) :
    d.list.encode (xs.set i a) = (d.list.encode xs).set i (d.encode a) :=
  List.map_set

theorem listRead (d : Inclusion A X) (xs : List A) (i : Nat) :
    d.option.encode (xs[i]?) = (d.list.encode xs)[i]? :=
  List.getElem?_map.symm

theorem listGetD (d : Inclusion A X) (xs : List A) (i : Nat) (a : A) :
    d.encode (xs.getD i a) = (d.list.encode xs).getD i (d.encode a) := by
  change d.encode (xs.getD i a) = (xs.map d.encode).getD i (d.encode a)
  induction xs generalizing i with
  | nil => simp only [List.getD_nil, List.map_nil]
  | cons b xs ih =>
    cases i with
    | zero => simp only [List.getD_cons_zero, List.map_cons]
    | succ i => simpa only [List.getD_cons_succ, List.map_cons] using ih i

theorem listHeadD (d : Inclusion A X) (xs : List A) (a : A) :
    d.encode (xs.headD a) = (d.list.encode xs).headD (d.encode a) :=
  List.headD_map.symm

theorem listTail (d : Inclusion A X) (xs : List A) :
    d.list.encode xs.tail = (d.list.encode xs).tail :=
  List.map_tail

theorem listReverse (d : Inclusion A X) (xs : List A) :
    d.list.encode xs.reverse = (d.list.encode xs).reverse :=
  List.map_reverse

theorem listAppend (d : Inclusion A X) (xs ys : List A) :
    d.list.encode (xs ++ ys) = d.list.encode xs ++ d.list.encode ys :=
  List.map_append

theorem listReplicate (d : Inclusion A X) (n : Nat) (a : A) :
    d.list.encode (List.replicate n a) = List.replicate n (d.encode a) :=
  List.map_replicate

theorem listTake (d : Inclusion A X) (n : Nat) (xs : List A) :
    d.list.encode (xs.take n) = (d.list.encode xs).take n :=
  List.map_take

theorem listDrop (d : Inclusion A X) (n : Nat) (xs : List A) :
    d.list.encode (xs.drop n) = (d.list.encode xs).drop n :=
  List.map_drop

theorem listFlatten (d : Inclusion A X) (rows : List (List A)) :
    d.list.encode rows.flatten = (d.list.list.encode rows).flatten :=
  List.map_flatten

end Engine.Inclusion
