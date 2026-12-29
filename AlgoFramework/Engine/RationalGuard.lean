import Engine.RationalServiceWord

/-! A public magnitude cap permits unboundedly many exact rational
operations on a fixed-width machine. Each request checks its operands
before arithmetic and checks the canonical result before it may be
retained. The failure branch has a bounded zero result. On a verified
bounded source path this is an exact, non-failing implementation. -/

namespace Engine.RationalWords.Guard
open Engine.FixedGrid

/-- Natural magnitude cap (the value, not its bit count). A cap of zero
still permits the canonical zero with denominator one. -/
def cap (c : Nat) : Nat := max 1 c

def within (c : Nat) (x : Words) : Prop := magnitude x.1 ≤ cap c ∧ x.2 ≤ cap c
instance (c : Nat) (x : Words) : Decidable (within c x) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem zero_within (c : Nat) : within c zero := by
  simp [within, cap, zero, magnitude]

def sanitize (c : Nat) (x : Words) : Words := if within c x then x else zero

theorem sanitize_within (c : Nat) (x : Words) : within c (sanitize c x) := by
  unfold sanitize
  split
  · assumption
  · exact zero_within _

@[simp] theorem sanitize_eq {c : Nat} {x : Words} (h : within c x) : sanitize c x = x :=
  if_pos h

abbrev Input := Nat × Service.Query

def query (x : Input) : Service.Query :=
  (x.2.1, sanitize x.1 x.2.2.1, sanitize x.1 x.2.2.2)

def observe (x : Input) (r : Service.Reply) : Service.Reply :=
  if within x.1 x.2.2.1 ∧ within x.1 x.2.2.2 ∧ within x.1 r.2.1 then r else Service.failure

def run (x : Input) : Service.Reply := observe x (Service.reply (query x))

theorem run_exact {x : Input} (ha : within x.1 x.2.2.1) (hb : within x.1 x.2.2.2)
    (hr : within x.1 (Service.reply x.2).2.1) : run x = Service.reply x.2 := by
  simp [run, observe, query, ha, hb, hr]

theorem run_within (x : Input) : within x.1 (run x).2.1 := by
  unfold run observe
  split
  · exact ‹_ ∧ _ ∧ _›.2.2
  · exact zero_within _

/-- Only the sanitized request reaches the arithmetic region. Retain
the original input to check both original operands and the returned value. -/
def plan : Algorithm run :=
  ((Service.plan.first Input).prepare (fun x : Input => (query x, x))).map
    (fun z => observe z.2 z.1)

private theorem bounded_bits {c : Nat} {x : Words} (h : within c x) :
    SignedRatio.Fits x ((cap c).log2 + 1) := by
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (cap c)
  rw [← Nat.log2_eq_log_two] at hp
  exact ⟨(h.1.trans_lt hp).le, (h.2.trans_lt hp).le⟩

def work (x : Input) : Nat := 24 * ((cap x.1).log2 + 1) + 71

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h := Service.work_le_bits (x := query x)
    (bounded_bits (sanitize_within x.1 x.2.2.1)) (bounded_bits (sanitize_within x.1 x.2.2.2))
  have hc := Service.plan_cost (query x)
  change 1 + Service.plan.cost (query x) + 1 ≤ work x
  unfold work
  omega

theorem within_of_fits {c w : Nat} {x : Words} (h : SignedRatio.Fits x w)
    (hc : 2 ^ w ≤ c) : within c x :=
  ⟨h.num.trans (hc.trans (le_max_right _ _)), h.den.trans (hc.trans (le_max_right _ _))⟩

end Engine.RationalWords.Guard
