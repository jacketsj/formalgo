import Engine.WeightedLaw

/-! Perfect binary trees of nonnegative rational masses. Internal totals are
cached, so following a path or rebuilding its ancestors takes one visit per
level. Zero-weight leaves and subtrees are allowed. -/

namespace Engine.Library.MassTree

open scoped BigOperators

/-- A path has one binary choice per level, with false denoting the left child. -/
@[reducible] def Path : Nat → Type
  | 0 => Unit
  | h + 1 => Bool × Path h

instance pathFintype (h : Nat) : Fintype (Path h) := by
  induction h with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Bool × Path h))

instance pathDecidableEq (h : Nat) : DecidableEq (Path h) := by
  induction h with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ h ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Bool × Path h))

/-- The bits in a path in root-to-leaf order. -/
def Path.bits : {h : Nat} → Path h → List Bool
  | 0, _ => []
  | _ + 1, p => p.1 :: Path.bits p.2

@[simp] theorem Path.bits_length {h : Nat} (p : Path h) : p.bits.length = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [Path.bits, ih]

@[simp] theorem path_card (h : Nat) : Fintype.card (Path h) = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change Fintype.card (Bool × Path h) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, Nat.mul_comm]

/-- Every leaf is at the prescribed height. Branches store the sum of their
children as a cache; correctness of that cache is stated by Valid. -/
inductive Tree : Nat → Type
  | leaf (mass : ℚ) : Tree 0
  | fork {h : Nat} (cached : ℚ) (left right : Tree h) : Tree (h + 1)

namespace Tree

variable {h : Nat}

def total : Tree h → ℚ
  | .leaf w => w
  | .fork s _ _ => s

def join (l r : Tree h) : Tree (h + 1) :=
  .fork (l.total + r.total) l r

@[simp] theorem total_leaf (w : ℚ) : (Tree.leaf w).total = w := rfl

@[simp] theorem total_fork (s : ℚ) (l r : Tree h) : (Tree.fork s l r).total = s := rfl

@[simp] theorem total_join (l r : Tree h) : (join l r).total = l.total + r.total := rfl

def Valid : {h : Nat} → Tree h → Prop
  | _, .leaf w => 0 ≤ w
  | _, .fork s l r => s = l.total + r.total ∧ l.Valid ∧ r.Valid

theorem valid_join {l r : Tree h} (hl : l.Valid) (hr : r.Valid) :
    (join l r).Valid := ⟨rfl, hl, hr⟩

theorem total_nonneg {t : Tree h} (hv : t.Valid) : 0 ≤ t.total := by
  induction t with
  | leaf w => exact hv
  | fork s l r ihl ihr =>
    change 0 ≤ s
    rw [hv.1]
    exact add_nonneg (ihl hv.2.1) (ihr hv.2.2)

/-- Read the leaf at a given path. -/
def weight : {h : Nat} → Tree h → Path h → ℚ
  | _, .leaf w, _ => w
  | _, .fork _ l r, p => if p.1 then r.weight p.2 else l.weight p.2

theorem weight_nonneg {t : Tree h} (hv : t.Valid) (p : Path h) :
    0 ≤ t.weight p := by
  induction t with
  | leaf w => exact hv
  | fork s l r ihl ihr =>
    change 0 ≤ (if p.1 then r.weight p.2 else l.weight p.2)
    split
    · exact ihr hv.2.2 _
    · exact ihl hv.2.1 _

def build : (h : Nat) → (Path h → ℚ) → Tree h
  | 0, w => .leaf (w ())
  | h + 1, w =>
    join (build h (fun p => w (false, p))) (build h (fun p => w (true, p)))

theorem build_valid (w : Path h → ℚ) (hw : ∀ p, 0 ≤ w p) :
    (build h w).Valid := by
  induction h with
  | zero => exact hw ()
  | succ h ih =>
    exact valid_join (ih _ (fun p => hw (false, p))) (ih _ (fun p => hw (true, p)))

@[simp] theorem weight_build (w : Path h → ℚ) (p : Path h) :
    (build h w).weight p = w p := by
  induction h with
  | zero => cases p; rfl
  | succ h ih =>
    obtain ⟨b, p⟩ := p
    cases b <;> simp [build, join, weight, ih]

/-- The checked cache equals the sum across all leaves. -/
theorem total_eq_sum {t : Tree h} (hv : t.Valid) :
    t.total = ∑ p : Path h, t.weight p := by
  induction t with
  | leaf w =>
    change w = ∑ p : Unit, w
    simp
  | @fork h s l r ihl ihr =>
    change s = ∑ p : Bool × Path h, if p.1 then r.weight p.2 else l.weight p.2
    rw [hv.1, ihl hv.2.1, ihr hv.2.2, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [add_comm]

/-- A subtree of total zero contains only zero-weight leaves. -/
theorem weight_eq_zero {t : Tree h} (hv : t.Valid) (hz : t.total = 0) (p : Path h) :
    t.weight p = 0 :=
  Independent.Law.weight_eq_zero_of_sum_eq_zero t.weight (weight_nonneg hv)
    ((total_eq_sum hv).symm.trans hz) p

/-- Replace one leaf, rebuilding just its ancestors and counting node visits. -/
def replaceWithVisits : {h : Nat} → Tree h → Path h → ℚ → Tree h × Nat
  | _, .leaf _, _, w => (.leaf w, 1)
  | _, .fork _ l r, p, w =>
    if p.1 then
      let u := r.replaceWithVisits p.2 w
      (join l u.1, u.2 + 1)
    else
      let u := l.replaceWithVisits p.2 w
      (join u.1 r, u.2 + 1)

def replace (t : Tree h) (p : Path h) (w : ℚ) : Tree h :=
  (t.replaceWithVisits p w).1

@[simp] theorem replace_leaf (v w : ℚ) (p : Path 0) :
    (Tree.leaf v).replace p w = .leaf w := rfl

@[simp] theorem replace_fork (s : ℚ) (l r : Tree h) (p : Path (h + 1)) (w : ℚ) :
    (Tree.fork s l r).replace p w =
      if p.1 then join l (r.replace p.2 w) else join (l.replace p.2 w) r := by
  cases hb : p.1 <;> simp [replace, replaceWithVisits, hb]

@[simp] theorem replace_visits (t : Tree h) (p : Path h) (w : ℚ) :
    (t.replaceWithVisits p w).2 = h + 1 := by
  induction t with
  | leaf => rfl
  | fork s l r ihl ihr =>
    change (if p.1 then (join l (r.replaceWithVisits p.2 w).1,
      (r.replaceWithVisits p.2 w).2 + 1)
      else (join (l.replaceWithVisits p.2 w).1 r,
      (l.replaceWithVisits p.2 w).2 + 1)).2 = _
    split
    · rw [ihr]
    · rw [ihl]

theorem replace_valid {t : Tree h} (hv : t.Valid) (p : Path h) {w : ℚ} (hw : 0 ≤ w) :
    (t.replace p w).Valid := by
  induction t with
  | leaf => exact hw
  | fork s l r ihl ihr =>
    rw [replace_fork]
    split
    · exact valid_join hv.2.1 (ihr hv.2.2 p.2)
    · exact valid_join (ihl hv.2.1 p.2) hv.2.2

/-- Point replacement changes exactly the selected leaf. -/
theorem weight_replace (t : Tree h) (p q : Path h) (w : ℚ) :
    (t.replace p w).weight q = if q = p then w else t.weight q := by
  induction t with
  | leaf =>
    cases p; cases q
    simp [weight]
  | fork s l r ihl ihr =>
    obtain ⟨b, p⟩ := p
    obtain ⟨c, q⟩ := q
    cases b <;> cases c <;>
      simp [weight, join, ihl, ihr]

/-- The cached total changes by the difference at the replaced leaf. -/
theorem total_replace {t : Tree h} (hv : t.Valid) (p : Path h) (w : ℚ) :
    (t.replace p w).total = t.total - t.weight p + w := by
  induction t with
  | leaf => simp [total, weight]
  | fork s l r ihl ihr =>
    obtain ⟨b, p⟩ := p
    cases b <;>
      simp [weight, ihl hv.2.1, ihr hv.2.2, hv.1] <;> ring

/-- A ticket in the half-open interval from zero to the total chooses a leaf
by descending left or subtracting the left total and descending right. -/
def select : {h : Nat} → Tree h → ℚ → Path h
  | _, .leaf _, _ => ()
  | _, .fork _ l r, x =>
    if x < l.total then (false, l.select x) else (true, r.select (x - l.total))

/-- The left endpoint of a leaf's interval in lexicographic path order. -/
def offset : {h : Nat} → Tree h → Path h → ℚ
  | _, .leaf _, _ => 0
  | _, .fork _ l r, p =>
    if p.1 then l.total + r.offset p.2 else l.offset p.2

theorem select_interval {t : Tree h} (hv : t.Valid) {x : ℚ}
    (hx : 0 ≤ x) (ht : x < t.total) :
    t.offset (t.select x) ≤ x ∧ x < t.offset (t.select x) + t.weight (t.select x) := by
  induction t generalizing x with
  | leaf w => exact ⟨hx, by simpa [offset, weight, total] using ht⟩
  | fork s l r ihl ihr =>
    by_cases hl : x < l.total
    · simpa [select, hl, offset, weight] using ihl hv.2.1 hx hl
    · have hr : x - l.total < r.total := by
        change x < s at ht
        rw [hv.1] at ht
        linarith
      have hi := ihr hv.2.2 (show 0 ≤ x - l.total by linarith) hr
      simp [select, hl, offset, weight]
      constructor <;> linarith [hi.1, hi.2]

/-- Every leaf interval lies in the interval of its subtree. -/
theorem offset_bounds {t : Tree h} (hv : t.Valid) (p : Path h) :
    0 ≤ t.offset p ∧ t.offset p + t.weight p ≤ t.total := by
  induction t with
  | leaf w => simp [offset, weight]
  | fork s l r ihl ihr =>
    obtain ⟨b, p⟩ := p
    cases b
    · have hi := ihl hv.2.1 p
      change 0 ≤ l.offset p ∧ l.offset p + l.weight p ≤ s
      exact ⟨hi.1, by rw [hv.1]; linarith [hi.2, total_nonneg hv.2.2]⟩
    · have hi := ihr hv.2.2 p
      change 0 ≤ l.total + r.offset p ∧ l.total + r.offset p + r.weight p ≤ s
      exact ⟨add_nonneg (total_nonneg hv.2.1) hi.1,
        by rw [hv.1]; linarith [hi.2]⟩

/-- Each ticket in a leaf's interval selects that leaf. -/
theorem select_of_interval {t : Tree h} (hv : t.Valid) (p : Path h) {x : ℚ}
    (hx : t.offset p ≤ x) (ht : x < t.offset p + t.weight p) :
    t.select x = p := by
  induction t generalizing x with
  | leaf => cases p; rfl
  | fork s l r ihl ihr =>
    obtain ⟨b, p⟩ := p
    cases b
    · have hl : x < l.total := by
        have hi := (offset_bounds hv.2.1 p).2
        change x < l.offset p + l.weight p at ht
        exact lt_of_lt_of_le ht hi
      have he := ihl hv.2.1 p hx ht
      simp [select, hl, he]
    · have hi := offset_bounds hv.2.2 p
      change l.total + r.offset p ≤ x at hx
      change x < l.total + r.offset p + r.weight p at ht
      have hl : ¬x < l.total := by linarith [hi.1]
      have he := ihr hv.2.2 p (show r.offset p ≤ x - l.total by linarith)
        (show x - l.total < r.offset p + r.weight p by linarith)
      simp [select, hl, he]

theorem select_eq_iff {t : Tree h} (hv : t.Valid) {x : ℚ}
    (hx : 0 ≤ x) (ht : x < t.total) (p : Path h) :
    t.select x = p ↔ t.offset p ≤ x ∧ x < t.offset p + t.weight p := by
  constructor
  · rintro rfl
    exact select_interval hv hx ht
  · rintro ⟨hl, hr⟩
    exact select_of_interval hv p hl hr

theorem select_weight_pos {t : Tree h} (hv : t.Valid) {x : ℚ}
    (hx : 0 ≤ x) (ht : x < t.total) : 0 < t.weight (t.select x) := by
  have hi := select_interval hv hx ht
  linarith [hi.1, hi.2]

/-- The left decision probability is the left mass divided by the cached
total. At a zero-total node this gives zero by the convention for division
in ℚ; such a node cannot be reached from a positive total by a positive
probability path. -/
theorem left_share_mem_Icc {s : ℚ} {l r : Tree h} (hv : (Tree.fork s l r).Valid) :
    l.total / s ∈ Set.Icc (0 : ℚ) 1 := by
  by_cases hs : s = 0
  · simp [hs]
  · have hp : 0 < s := lt_of_le_of_ne (total_nonneg hv) (Ne.symm hs)
    rw [hv.1]
    exact Independent.Law.weight_share_mem_Icc _ _ (total_nonneg hv.2.1)
      (total_nonneg hv.2.2) (by rwa [← hv.1])

/-- Multiplying either branch probability by the parent mass recovers the
child mass. This also holds at a node of total zero. -/
theorem total_mul_shares {s : ℚ} {l r : Tree h} (hv : (Tree.fork s l r).Valid) :
    s * (l.total / s) = l.total ∧ s * (1 - l.total / s) = r.total := by
  by_cases hs : s = 0
  · have hl := total_nonneg hv.2.1
    have hr := total_nonneg hv.2.2
    simp [hs, show l.total = 0 by linarith [hv.1], show r.total = 0 by linarith [hv.1]]
  · have hleft : s * (l.total / s) = l.total := by field_simp
    refine ⟨hleft, ?_⟩
    rw [mul_sub, mul_one, hleft, hv.1]
    ring

/-- The probability of following one particular path by the local binary
decisions. -/
def pathMass : {h : Nat} → Tree h → Path h → ℚ
  | _, .leaf _, _ => 1
  | _, .fork s l r, p =>
    if p.1 then (1 - l.total / s) * r.pathMass p.2
    else l.total / s * l.pathMass p.2

theorem total_mul_pathMass {t : Tree h} (hv : t.Valid) (p : Path h) :
    t.total * t.pathMass p = t.weight p := by
  induction t with
  | leaf => simp [pathMass, weight]
  | fork s l r ihl ihr =>
    obtain ⟨b, p⟩ := p
    have hi := total_mul_shares hv
    cases b
    · simp only [pathMass, weight, Bool.false_eq_true, if_false, total_fork]
      rw [← mul_assoc, hi.1, ihl hv.2.1]
    · simp only [pathMass, weight, if_true, total_fork]
      rw [← mul_assoc, hi.2, ihr hv.2.2]

theorem pathMass_eq_normalized {t : Tree h} (hv : t.Valid) (ht : 0 < t.total)
    (p : Path h) : t.pathMass p = t.weight p / t.total := by
  rw [← total_mul_pathMass hv, mul_comm, mul_div_cancel_right₀ _ ht.ne']

/-- The expected payoff of recursive binary decisions. Each node chooses
left with probability left mass / total and right with the complementary
probability. The payoff can depend on the full path. -/
def descendMean : {h : Nat} → Tree h → (Path h → ℚ) → ℚ
  | _, .leaf _, f => f ()
  | _, .fork s l r, f =>
    let p := l.total / s
    p * l.descendMean (fun q => f (false, q)) +
      (1 - p) * r.descendMean (fun q => f (true, q))

/-- Multiplying the recursive expectation by the total yields its
unnormalized weighted sum, including at a subtree of zero total. -/
theorem total_mul_descendMean {t : Tree h} (hv : t.Valid) (f : Path h → ℚ) :
    t.total * t.descendMean f = ∑ p : Path h, f p * t.weight p := by
  induction t with
  | leaf w =>
    change w * f () = ∑ p : Unit, f p * w
    simp [mul_comm]
  | @fork h s l r ihl ihr =>
    have hs := total_mul_shares hv
    change s * (l.total / s * l.descendMean (fun p => f (false, p)) +
      (1 - l.total / s) * r.descendMean (fun p => f (true, p))) =
      ∑ p : Bool × Path h, f p * (if p.1 then r.weight p.2 else l.weight p.2)
    rw [mul_add, ← mul_assoc, ← mul_assoc, hs.1, hs.2, ihl hv.2.1, ihr hv.2.2,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp [add_comm]

/-- At a positive root the binary decisions have the normalized weighted
expected payoff. No strict positivity is needed at individual leaves or
at child nodes. -/
theorem descendMean_eq_normalized {t : Tree h} (hv : t.Valid) (ht : 0 < t.total)
    (f : Path h → ℚ) :
    t.descendMean f = (∑ p : Path h, f p * t.weight p) / t.total := by
  rw [← total_mul_descendMean hv, mul_comm, mul_div_cancel_right₀ _ ht.ne']

/-- The finite law associated with the nonnegative leaf masses. -/
def law (t : Tree h) (hv : t.Valid) (ht : 0 < t.total) : Independent.Law (Path h) :=
  Independent.Law.ofWeights t.weight (weight_nonneg hv) (by rwa [← total_eq_sum hv])

theorem law_mass (t : Tree h) (hv : t.Valid) (ht : 0 < t.total) (p : Path h) :
    (t.law hv ht).mass p = t.weight p / t.total := by
  rw [law, Independent.Law.ofWeights_mass, ← total_eq_sum hv]

theorem law_mass_eq_pathMass (t : Tree h) (hv : t.Valid) (ht : 0 < t.total) (p : Path h) :
    (t.law hv ht).mass p = t.pathMass p := by
  rw [law_mass, pathMass_eq_normalized hv ht]

theorem law_mean (t : Tree h) (hv : t.Valid) (ht : 0 < t.total) (f : Path h → ℚ) :
    (t.law hv ht).mean f = t.descendMean f := by
  rw [law, Independent.Law.ofWeights_mean, ← total_eq_sum hv,
    descendMean_eq_normalized hv ht]

end Tree

end Engine.Library.MassTree
