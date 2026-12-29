import Engine.Decision
import Engine.Assembly

/-! An open oracle loop. The oracle may answer differently on subsequent
calls and maintain private data. A state either receives a certified
successor or is already a solution. -/
namespace Engine.Decision
open Progress
variable {S : Type} {T : S → S → Prop} {P : S → Prop}

/-- This is the existing Decision.Oracle response, factored by request. -/
abbrev Reply (T : S → S → Prop) (P : S → Prop) (s : S) :=
  {s' : S // T s s'} ⊕ PLift (P s)

def search (T : S → S → Prop) (P : S → Prop) : Nat → S → Method (Reply T P) S
  | 0, s => pure s
  | n+1, s => .call s fun r =>
    match r with
    | .inl next => search T P n next.val
    | .inr _ => pure s

/-- The logarithmic gap strictly decreases in the continuing case. -/
private theorem next_budget (cert : LogDescent T (fun _ => False))
    {s t : S} (valid : cert.invariant s) (step : T s t) :
    budget cert t < budget cert s := by
  obtain ⟨ok,le⟩ := cert.progress valid id step
  have pos := cert.floor_pos.trans_le (cert.floor_le _ valid)
  have pos' := cert.floor_pos.trans_le (cert.floor_le _ ok)
  have h := Real.log_le_log pos' le
  rw [Real.log_mul pos.ne' cert.ratio_pos.ne'] at h
  let gap (x : S) := (Real.log (cert.potential x) - Real.log cert.floor) / cert.rate
  have dec : gap t + 1 ≤ gap s := by
    unfold gap
    rw [← le_sub_iff_add_le,div_le_iff₀ cert.rate_pos,sub_mul,
      div_mul_cancel₀ _ cert.rate_pos.ne']
    linarith [cert.log_ratio]
  have nonneg : 0 ≤ gap t :=
    div_nonneg (sub_nonneg.mpr (Real.log_le_log cert.floor_pos (cert.floor_le _ ok))) cert.rate_pos.le
  change ⌈gap t⌉₊ + 1 < ⌈gap s⌉₊ + 1
  have up := dec.trans (Nat.le_ceil _)
  have room : 0 < ⌈gap s⌉₊ := by exact_mod_cast (show (0:ℝ) < ⌈gap s⌉₊ by linarith)
  have le' : ⌈gap t⌉₊ ≤ ⌈gap s⌉₊ - 1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub room, Nat.cast_one]
    linarith
  omega

theorem search_correct (cert : LogDescent T (fun _ => False)) {s : S}
    (valid : cert.invariant s) {n : Nat} (enough : budget cert s ≤ n) :
    (search T P n s).Ensures (fun t => P t ∧ cert.invariant t) := by
  induction n generalizing s with
  | zero => simp [budget] at enough
  | succ n ih =>
    rw [search]
    rintro (⟨t,h⟩ | ⟨ok⟩)
    · exact ih (cert.progress valid id h).1 (Nat.le_of_lt_succ
        (lt_of_lt_of_le (next_budget cert valid h) enough))
    · exact ⟨ok.down,valid⟩

theorem search_cost {fee : S → Nat} {limit : Nat} (price : ∀ s, fee s ≤ limit)
    (n : Nat) (s : S) : (search T P n s).Within fee (n * limit) := by
  induction n generalizing s with
  | zero => exact Method.within_pure _ _
  | succ n ih =>
    rw [search,Nat.succ_mul]
    have le := price s
    rintro (⟨t,h⟩ | ⟨ok⟩)
    · exact Method.Accounts.weaken (ih t) fun _ _ bound => by omega
    · change fee s + 0 ≤ _
      omega

/-- A deterministic oracle is the special case with no private state. -/
def provider (f : Oracle T P) (fee : S → Nat) : Provider (Reply T P) Unit :=
  Provider.stateless fun s => Plan.event (fee s) (f s)

theorem deterministic (f : Oracle T P) (fee : S → Nat) (n : Nat) (s : S) :
    ((provider f fee).execute (search T P n s)).value = run f n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change ((provider f fee).run (search T P (n+1) s) ()).value.1 = _
    simp only [search,Provider.run,Plan.bind,provider,Provider.stateless,Plan.map,Plan.event,run]
    cases h : f s with
    | inl t => exact ih _
    | inr _ => rfl

end Engine.Decision

namespace Engine.Decision
open Progress
variable {S D : Type} {T : S → S → Prop} {P : S → Prop} {d : Provider (Reply T P) D}

/-- An implementation of the oracle contributes its local price. The algorithm
contributes only its mathematical contraction certificate and initialization. -/
noncomputable def solve (cert : LogDescent T (fun _ => False)) {s : S}
    (valid : cert.invariant s) (rates : d.Pricing) {limit : Nat}
    (price : ∀ x, rates.fee x ≤ limit) : Plan {t // P t ∧ cert.invariant t} :=
  rates.deliver (search_correct cert valid le_rfl) (search_cost price _ _)

@[simp] theorem solve_budget (cert : LogDescent T (fun _ => False)) {s : S}
    (valid : cert.invariant s) (rates : d.Pricing) {limit : Nat}
    (price : ∀ x, rates.fee x ≤ limit) :
    (solve cert valid rates price).budget =
      d.setup.budget + rates.reserve + budget cert s * limit := rfl

end Engine.Decision
