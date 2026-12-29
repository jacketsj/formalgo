import Engine.FieldInclusion

/-! Transport option and filter-map operations across injective representations. -/

namespace Engine.Inclusion

variable {A X B Y : Type}

theorem optionDefault (d : Inclusion A X) (x : Option A) (a : A) :
    d.encode (x.getD a) = (d.option.encode x).getD (d.encode a) := by
  cases x <;> rfl

theorem optionIsSome (d : Inclusion A X) (x : Option A) :
    x.isSome = (d.option.encode x).isSome := by
  cases x <;> rfl

theorem optionIsNone (d : Inclusion A X) (x : Option A) :
    x.isNone = (d.option.encode x).isNone := by
  cases x <;> rfl

theorem equal (d : Inclusion A X) (a b : A) :
    (a = b) = (d.encode a = d.encode b) :=
  propext ⟨congrArg d.encode, fun h => d.injective h⟩

theorem different (d : Inclusion A X) (a b : A) :
    (a ≠ b) = (d.encode a ≠ d.encode b) :=
  congrArg Not (equal d a b)

theorem optionMap (d : Inclusion A X) (e : Inclusion B Y)
    (f : A → B) (g : X → Y) (h : ∀ a, e.encode (f a) = g (d.encode a))
    (x : Option A) :
    e.option.encode (x.map f) = (d.option.encode x).map g := by
  cases x with
  | none => rfl
  | some a => exact congrArg some (h a)

theorem filterMap (d : Inclusion A X) (e : Inclusion B Y)
    (f : A → Option B) (g : X → Option Y)
    (h : ∀ a, e.option.encode (f a) = g (d.encode a))
    (xs : List A) :
    e.list.encode (xs.filterMap f) = (d.list.encode xs).filterMap g := by
  change (xs.filterMap f).map e.encode = (xs.map d.encode).filterMap g
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a
    cases hf : f a with
    | none =>
      have hg : g (d.encode a) = none := ha.symm.trans (congrArg e.option.encode hf)
      simp [hf, hg, ih]
    | some b =>
      have hg : g (d.encode a) = some (e.encode b) :=
        ha.symm.trans (congrArg e.option.encode hf)
      simp [hf, hg, ih]

theorem filterMap_fold (g : X → Option Y) (xs : List X) :
    xs.filterMap g = (xs.foldl (fun ys x => match g x with
      | none => ys
      | some y => y :: ys) []).reverse := by
  have aux : ∀ (xs : List X) (ys : List Y),
      (xs.foldl (fun ys x => match g x with
        | none => ys
        | some y => y :: ys) ys).reverse = ys.reverse ++ xs.filterMap g := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro ys
      cases hx : g x <;> simp [List.foldl_cons, hx, ih, List.append_assoc]
  simpa using (aux xs []).symm

end Engine.Inclusion
