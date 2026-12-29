import Engine.Protocol
import Engine.Observations
import Engine.Allowance

/-!
# Running a client against an object (task G17; framework-level, candidate for `Engine`)

`p.runWith client a` runs an adaptive client of an object's request/response interface against
the object `p` (from private state `a`), producing a single method over the object's lower
services. Cost: if the client's requests are within `n` under fee `feeC` and every object
update costs at most `feeC q` in the lower fee, the run costs at most `n`. Correctness: if
`p.link impl` realizes the protocol `s`, the client's result is one of the outputs it observes
from `s` (`Protocol.observe`).

Frozen (manager-written, PLAN D11).
-/

namespace Engine.Object

variable {Q J I O A X : Type} {R : Q → Type} {T : J → Type}

/-- Run a client against the object. -/
def runWith (p : Object R I O A) : Method (fun _ : I => O) X → A → Method R (X × A)
  | .done x, a => pure (x, a)
  | .call q k, a => do
      let r ← p.update q a
      runWith p (k r.1) r.2

-- Sketch: induction on the client, generalizing a and n. `Method.Within` unfolds to
-- `Accounts … (fun _ t => t ≤ n)`; for `call q k`: the client's budget pays `feeC q + rest`;
-- the object update is within `feeC q` (`hp`), then the induction hypothesis with `n - feeC q`
-- (use `Within.bind`; see Engine/Allowance.lean for `Accounts`/`Within` rules).
private theorem runWith_accounts (p : Object R I O A) (feeR : Q → ℕ) (feeC : I → ℕ)
    (hp : ∀ q a, (p.update q a).Within feeR (feeC q))
    (client : Method (fun _ : I => O) X) (a : A) {n u : ℕ}
    (hc : client.Accounts feeC (fun _ t => u + t ≤ n)) :
    (p.runWith client a).Accounts feeR (fun _ t => u + t ≤ n) := by
  induction client generalizing a u with
  | done x =>
    change u + 0 ≤ n
    exact hc
  | call q k ih =>
    have hcall : p.runWith (Method.call q k) a =
        (p.update q a >>= fun r => p.runWith (k r.1) r.2) := rfl
    rw [hcall, Method.accounts_bind]
    refine (hp q a).weaken fun r w hw => ?_
    have hbase : (k r.1).Accounts feeC (fun _ t => u + (feeC q + t) ≤ n) := hc r.1
    have hk : (k r.1).Accounts feeC (fun _ t => (u + w) + t ≤ n) :=
      hbase.weaken (fun _ t ht => by omega)
    have hres := ih r.1 r.2 (u := u + w) hk
    exact hres.weaken (fun _ t ht => by omega)

/-- **Cost of a run.** -/
theorem runWith_within (p : Object R I O A) (feeR : Q → ℕ) (feeC : I → ℕ)
    (hp : ∀ q a, (p.update q a).Within feeR (feeC q))
    (client : Method (fun _ : I => O) X) {n : ℕ} (hc : client.Within feeC n) (a : A) :
    (p.runWith client a).Within feeR n := by
  have hc' : client.Accounts feeC (fun _ t => 0 + t ≤ n) :=
    hc.weaken (fun _ t ht => by omega)
  have h' := runWith_accounts p feeR feeC hp client a hc'
  exact h'.weaken (fun _ t ht => by omega)

-- Sketch: from `h : (p.link impl).Realizes s` obtain `rep` with `rep p.initial s.initial` and the
-- step property (unfold `Realizes`, `Protocol.Refines`, `Object.behavior`). Generalize: for every
-- a b with rep a b, `((p.runWith client a).link impl).Ensures (fun r => r.1 ∈
-- (Prod.fst <$> client.interact s.handle b))` by induction on the client (the update's link
-- returns (o, a') with `(p.link impl).update` returning it, i.e. `behavior.step`; rep gives
-- b' with `s.step q b o b'`). `Method.link_bind`, `Method.ensures_bind`,
-- `Method.interact_call`, `Protocol.handle`. Finish with `Protocol.observe`.
/-- **Correctness of a run.** -/
theorem runWith_observe {B : Type} (p : Object R I O A) (impl : Method.Reduction R T)
    (s : Protocol I O B) (h : (p.link impl).Realizes s) (client : Method (fun _ : I => O) X) :
    ((p.runWith client p.initial).link impl).Ensures (fun r => r.1 ∈ (s.observe client).run) := by
  obtain ⟨rep, init, step⟩ := h
  have main : ∀ (client : Method (fun _ : I => O) X) (a : A) (b : B),
      rep a b →
      ((p.runWith client a).link impl).Ensures
        (fun r => r.1 ∈ (Prod.fst <$> client.interact s.handle b).run) := by
    intro client
    induction client with
    | done x =>
      intro a b hrep
      change x ∈ (Prod.fst <$> (pure x : Method (fun _ : I => O) X).interact s.handle b).run
      rw [Method.interact_pure]
      change x ∈ Prod.fst '' ({(x, b)} : Set (X × B))
      simp
    | call q k ih =>
      intro a b hrep
      have hcall : p.runWith (Method.call q k) a =
          (p.update q a >>= fun r => p.runWith (k r.1) r.2) := rfl
      rw [hcall, Method.link_bind, Method.ensures_bind]
      rw [Method.ensures_iff]
      intro r hr
      rcases r with ⟨o, a'⟩
      obtain ⟨b', hstep, hrep'⟩ := step q a b o a' hrep hr
      refine (ih o a' b' hrep').weaken (fun r' hr' => ?_)
      change r'.1 ∈ Prod.fst '' ((k o).interact s.handle b').run at hr'
      obtain ⟨z, hzmem, hzfst⟩ := hr'
      have hz2 : z ∈ ((s.handle q b >>= fun x =>
          (k x.1).interact s.handle x.2)).run := by
        rw [Engine.mem_bind]
        exact ⟨(o, b'), hstep, hzmem⟩
      have hgoal : r'.1 ∈ Prod.fst '' ((s.handle q b >>= fun x =>
          (k x.1).interact s.handle x.2)).run := by
        simp only [Set.mem_image]
        exact ⟨z, hz2, hzfst⟩
      rw [Method.interact_call]
      exact hgoal
  have res := main client p.initial s.initial init
  simpa only [Protocol.observe] using res

end Engine.Object
