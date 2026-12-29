import Engine.RightFold

/-! Positional weighted observations of finite lists, with the first entry
having exponent zero. -/

namespace Engine

variable {A : Type*}

/-- A weighted sequence evaluated from right to left. -/
def weighted (base : Nat) (weight : A → Nat) (xs : List A) : Nat :=
  xs.foldr (fun a acc => weight a + base * acc) 0

namespace weighted

@[simp] theorem nil (base : Nat) (weight : A → Nat) : weighted base weight [] = 0 := rfl

@[simp] theorem cons (base : Nat) (weight : A → Nat) (a : A) (xs : List A) :
    weighted base weight (a :: xs) = weight a + base * weighted base weight xs := rfl

/-- Concatenation shifts the positions of the second list by the length of the first. -/
theorem append (base : Nat) (weight : A → Nat) (xs ys : List A) :
    weighted base weight (xs ++ ys) =
      weighted base weight xs + base ^ xs.length * weighted base weight ys := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.cons_append, cons, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    ac_rfl

/-- Replicating an element of weight zero contributes zero at every position. -/
@[simp] theorem replicate_zero (base : Nat) (weight : A → Nat) (a : A) (h : weight a = 0)
    (n : Nat) : weighted base weight (List.replicate n a) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, h, ih]

@[simp] theorem one (weight : A → Nat) (xs : List A) :
    weighted 1 weight xs = (xs.map weight).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

/-- A weighted sequence is strictly below the next positional power when
each weight is smaller than the base. The empty sequence also satisfies the bound. -/
theorem lt_pow (base : Nat) (weight : A → Nat) (small : ∀ a, weight a < base)
    (xs : List A) : weighted base weight xs < base ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (base ^ xs.length) base]
    calc
      weight a + base * weighted base weight xs < base + base * weighted base weight xs :=
        Nat.add_lt_add_right (small a) _
      _ = base * (weighted base weight xs + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ base * base ^ xs.length := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ih)

theorem mono_on (base : Nat) {weight other : A → Nat} (xs : List A)
    (h : ∀ a ∈ xs, weight a ≤ other a) : weighted base weight xs ≤ weighted base other xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (Nat.mul_le_mul_left _ (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))))

theorem mono (base : Nat) {weight other : A → Nat} (h : ∀ a, weight a ≤ other a)
    (xs : List A) : weighted base weight xs ≤ weighted base other xs :=
  mono_on base xs (fun a _ => h a)

theorem base_mono {base other : Nat} (h : base ≤ other) (weight : A → Nat) (xs : List A) :
    weighted base weight xs ≤ weighted other weight xs := by
  induction xs with
  | nil => simp
  | cons a xs ih => exact Nat.add_le_add_left (Nat.mul_le_mul h ih) _

/-- Adding pointwise weight functions adds their observations. -/
theorem add (base : Nat) (weight other : A → Nat) (xs : List A) :
    weighted base (fun a => weight a + other a) xs =
      weighted base weight xs + weighted base other xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [cons, ih, Nat.mul_add]
    omega

/-- Decompose the observation at any cut, including cuts beyond the end. -/
theorem take_drop (base : Nat) (weight : A → Nat) (xs : List A) (i : Nat) :
    weighted base weight xs = weighted base weight (xs.take i) +
      base ^ (min i xs.length) * weighted base weight (xs.drop i) := by
  rw [← List.length_take, ← append, List.take_append_drop]

/-- A replacement changes only the contribution of the chosen position.
The balanced equality avoids truncated subtraction on naturals. -/
theorem set (base : Nat) (weight : A → Nat) (xs : List A) (i : Nat) (a : A)
    (hi : i < xs.length) :
    weighted base weight (xs.set i a) + base ^ i * weight xs[i] =
      weighted base weight xs + base ^ i * weight a := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have he := ih i hi'
      simp only [List.set_cons_succ, cons, List.getElem_cons_succ, Nat.pow_succ]
      rw [Nat.mul_comm (base ^ i) base, Nat.mul_assoc, Nat.mul_assoc]
      have h := congrArg (fun n => base * n) he
      simp only [Nat.mul_add] at h
      omega

/-- A positional observation determines a fixed-length list if the digit
weights are injective and each is below the positive base. -/
theorem eq_of_eq_of_length_eq (base : Nat) (weight : A → Nat) (positive : 0 < base)
    (small : ∀ a, weight a < base) (inj : Function.Injective weight)
    {xs ys : List A} (hlen : xs.length = ys.length)
    (h : weighted base weight xs = weighted base weight ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      simp only [cons] at h
      have he := congrArg (fun n => n % base) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small a),
        Nat.mod_eq_of_lt (small b)] at he
      have hab := inj he
      subst b
      have htail : base * weighted base weight xs = base * weighted base weight ys :=
        Nat.add_left_cancel h
      exact congrArg (List.cons a) (ih (by simpa using hlen) (Nat.mul_left_cancel positive htail))

/-- Explicit indexed-sum interpretation, with any starting exponent. -/
theorem sum_zipIdx (base : Nat) (weight : A → Nat) (xs : List A) (start : Nat) :
    ((xs.zipIdx start).map (fun p => base ^ p.2 * weight p.1)).sum =
      base ^ start * weighted base weight xs := by
  induction xs generalizing start with
  | nil => simp
  | cons a xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, cons, Nat.pow_succ, Nat.mul_add]
    ac_rfl

/-- Sum of the positional weights with indexing starting at zero. -/
theorem eq_sum (base : Nat) (weight : A → Nat) (xs : List A) :
    weighted base weight xs = ((xs.zipIdx).map (fun p => base ^ p.2 * weight p.1)).sum := by
  simpa using (sum_zipIdx base weight xs 0).symm

end weighted
end Engine
