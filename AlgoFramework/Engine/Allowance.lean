import Engine.Method

/-! The bill of an open method depends only on its requests. Detailed
accounting can relate the bill to the result, as in amortized arguments. -/
namespace Engine.Method
variable {Q J A B : Type} {R : Q → Type} {T : J → Type}
  {p : Method R A} {fee : Q → Nat} {n m : Nat}

def Accounts (p : Method R A) (fee : Q → Nat) (P : A → Nat → Prop) : Prop :=
  match p with
  | .done a => P a 0
  | .call q k => ∀ x, (k x).Accounts fee (fun a t => P a (fee q + t))

def Within (p : Method R A) (fee : Q → Nat) (n : Nat) : Prop :=
  p.Accounts fee (fun _ t => t ≤ n)

theorem Accounts.weaken {P P' : A → Nat → Prop} (h : p.Accounts fee P)
    (imp : ∀ a t, P a t → P' a t) : p.Accounts fee P' := by
  induction p generalizing P P' with
  | done a => exact imp a 0 h
  | call q k ih => exact fun x => ih x (h x) fun a t => imp a (fee q + t)

@[simp] theorem accounts_bind (p : Method R A) (f : A → Method R B)
    (fee : Q → Nat) (P : B → Nat → Prop) :
    (p >>= f).Accounts fee P ↔
      p.Accounts fee (fun a u => (f a).Accounts fee (fun b v => P b (u + v))) := by
  induction p generalizing P with
  | done a =>
    change (f a).Accounts fee P ↔ (f a).Accounts fee (fun b v => P b (0 + v))
    simp only [Nat.zero_add]
  | call q k ih =>
    change (∀ x, (k x >>= f).Accounts fee (fun b t => P b (fee q + t))) ↔
      ∀ x, (k x).Accounts fee (fun a u => (f a).Accounts fee
        (fun b v => P b (fee q + u + v)))
    simp only [ih,Nat.add_assoc]

theorem Within.mono (h : p.Within fee n) (le : n ≤ m) : p.Within fee m :=
  Accounts.weaken h (fun _ _ ht => Nat.le_trans ht le)

theorem Within.bind (h : p.Within fee n) {f : A → Method R B}
    (cont : ∀ a, (f a).Within fee m) : (p >>= f).Within fee (n + m) :=
  (accounts_bind _ _ _ _).mpr (Accounts.weaken h fun a _ ha =>
    Accounts.weaken (cont a) fun _ _ hb => Nat.add_le_add ha hb)

@[simp] theorem within_ask (q : Q) (fee : Q → Nat) :
    (ask q : Method R (R q)).Within fee (fee q) :=
  fun _ => Nat.le_refl _

@[simp] theorem within_pure (a : A) (fee : Q → Nat) :
    (pure a : Method R A).Within fee n := Nat.zero_le _

theorem Within.link (h : p.Within fee n) (impl : Reduction R T)
    {price : J → Nat} (fits : ∀ q, (impl q).Within price (fee q)) :
    (p.link impl).Within price n := by
  suffices go : ∀ u, p.Accounts fee (fun _ t => u + t ≤ n) →
      (p.link impl).Accounts price (fun _ t => u + t ≤ n) by
    simpa only [Within,Nat.zero_add] using go 0 (by simpa only [Within,Nat.zero_add] using h)
  clear h
  induction p with
  | done => exact fun _ h => h
  | call q k ih =>
    intro u bound
    refine (accounts_bind (impl q) (fun x => (k x).link impl) price
      (fun _ t => u + t ≤ n)).mpr ?_
    refine Accounts.weaken (fits q) fun x v hv => ?_
    have tail := ih x (u + fee q) (by simpa only [Nat.add_assoc] using bound x)
    exact tail.weaken fun _ _ ht => by omega

end Engine.Method

namespace Engine.Method
variable {Q A B : Type} {R : Q → Type} {fee : Q → Nat}

theorem Within.map {p : Method R A} {n : Nat} (h : p.Within fee n) (f : A → B) :
    (f <$> p).Within fee n :=
  h.bind (m := 0) (fun _ => within_pure _ _)

/-- Sum input-dependent allowances. The actual sequence of answers
and private implementation states need never appear in the bound. -/
theorem Within.foldlM {step : B → A → Method R B} (cost : A → Nat)
    (localCost : ∀ b a, (step b a).Within fee (cost a)) (init : B) (xs : List A) :
    (xs.foldlM step init).Within fee (xs.map cost).sum := by
  induction xs generalizing init with
  | nil => exact within_pure _ _
  | cons a xs ih =>
    rw [List.foldlM_cons,List.map_cons,List.sum_cons]
    exact (localCost init a).bind ih

/-- An amortized argument at the algorithm level is independent of
the provider's own amortized analysis. -/
theorem amortize {step : B → A → Method R B} (cost : A → Nat) (credit : B → Nat)
    (inv : B → Prop)
    (localCost : ∀ b a, inv b → (step b a).Accounts fee
      (fun c t => inv c ∧ t + credit c ≤ cost a + credit b))
    {b : B} (init : inv b) (xs : List A) :
    (xs.foldlM step b).Accounts fee
      (fun c t => inv c ∧ t + credit c ≤ (xs.map cost).sum + credit b) := by
  induction xs generalizing b with
  | nil => exact ⟨init,by simp⟩
  | cons a xs ih =>
    rw [List.foldlM_cons,accounts_bind,List.map_cons,List.sum_cons]
    refine (localCost b a init).weaken fun c t h => ?_
    exact (ih h.1).weaken fun _ _ next => ⟨next.1,by omega⟩

end Engine.Method

namespace Engine.Method
variable {Q A : Type} {R : Q → Type} {p : Method R A} {P : A → Prop}
    {fee : Q → Nat} {n : Nat}

/-- Turning a proved result into a new interface adds no calls. -/
theorem Within.certify (h : p.Within fee n) (proof : p.Ensures P) :
    (p.certify proof).Within fee n := by
  suffices go : ∀ bill : Nat → Prop, p.Accounts fee (fun _ t => bill t) →
      (p.certify proof).Accounts fee (fun _ t => bill t) from go (· ≤ n) h
  clear h
  induction p with
  | done => exact fun _ ok => ok
  | call q k ih =>
    intro bill ok x
    exact ih x (proof x) (fun t => bill (fee q + t)) (ok x)

end Engine.Method
