import Engine.Reserve
import Engine.Fold
import Engine.BatchKernel

/-! Traversals need only local capacity proofs. The same state
representation passes between requests or element updates. -/
namespace Engine.Kernel

variable {S T A B : Type}

namespace Conversation

/-- Simulate a conversation, spending the reserve assigned to each local
call and retaining the same sequence of replies. -/
theorem buffered {u : Reserve S T} {p : Kernel (S × A) (S × B)}
    {q : Kernel (T × A) (T × B)} {rate factor : Nat}
    (call : Buffered (u.prod (Reserve.same A)) (u.prod (Reserve.same B)) p q rate factor)
    {s t : S} {xs : List A} {ys : List B} {k : Nat} (hr : Conversation p s xs t ys k)
    {x : T} {n : Nat} (hx : u.fits (rate * k + n) s x) :
    ∃ y j, Conversation q x xs y ys j ∧ u.fits n t y ∧ j ≤ max 1 factor * k := by
  have hc : factor ≤ max 1 factor := Nat.le_max_right _ _
  have hg : 1 ≤ max 1 factor := Nat.le_max_left _ _
  induction hr generalizing x n with
  | nil s =>
    exact ⟨x, 1, .nil x, u.mono (Nat.le_add_left _ _) hx, by simpa using hg⟩
  | @cons s t v a b xs ys i j move tail ih =>
    have hs : u.fits (rate * i + (rate * j + n)) s x :=
      u.mono (by rw [Nat.mul_add, Nat.mul_add]; omega) hx
    obtain ⟨⟨z, o⟩, i', hq, ⟨hz, ho⟩, hi⟩ :=
      call.run (x := (x, a)) (n := rate * j + n) move ⟨hs, rfl⟩
    change o = b at ho
    subst o
    obtain ⟨y, j', ht, hy, hj⟩ := ih hz
    refine ⟨y, 1 + i' + j', .cons hq ht, hy, ?_⟩
    have hi' := Nat.le_trans hi (Nat.mul_le_mul_right i hc)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

end Conversation

namespace Buffered

/-- Lift a local service simulation to the full request and reply lists. -/
theorem batch {u : Reserve S T} {p : Kernel (S × A) (S × B)}
    {q : Kernel (T × A) (T × B)} {rate factor : Nat}
    (h : Buffered (u.prod (Reserve.same A)) (u.prod (Reserve.same B)) p q rate factor) :
    Buffered ((Reserve.same (List A)).prod u) ((Reserve.same (List B)).prod u)
      p.batch q.batch rate (max 1 factor) where
  run := by
    rintro ⟨xs, s⟩ ⟨ys, t⟩ ⟨is, x⟩ k n hr ⟨he, hx⟩
    change is = xs at he
    subst is
    obtain ⟨y, j, hq, hy, hj⟩ := Conversation.buffered h hr hx
    exact ⟨(ys, y), j, hq, ⟨rfl, hy⟩, hj⟩

private theorem foldl_fits (u : Reserve S T) (f : S → A → S) (g : T → A → T) (rate : Nat)
    (step : ∀ n s x a, u.fits (rate + n) s x → u.fits n (f s a) (g x a))
    (xs : List A) (n : Nat) (s : S) (x : T) (hx : u.fits (rate * xs.length + n) s x) :
    u.fits n (xs.foldl f s) (xs.foldl g x) := by
  induction xs generalizing s x with
  | nil => simpa using hx
  | cons a rest ih =>
    have hs : u.fits (rate + (rate * rest.length + n)) s x := by
      simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm] using hx
    exact ih _ _ (step _ s x a hs)

/-- A fold follows the same input list in both representations. -/
theorem fold (u : Reserve S T) (f : S → A → S) (g : T → A → T) (rate : Nat)
    (step : ∀ n s x a, u.fits (rate + n) s x → u.fits n (f s a) (g x a)) :
    Buffered ((Reserve.same (List A)).prod u) ((Reserve.same (List A)).prod u)
      (Kernel.fold f) (Kernel.fold g) rate 1 where
  run := by
    rintro ⟨xs, s⟩ b ⟨is, x⟩ k n hr ⟨he, hx⟩
    change is = xs at he
    subst is
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨(xs, xs.foldl g x), xs.length + 1, ⟨rfl, rfl⟩, ⟨rfl, ?_⟩, by simp⟩
    apply foldl_fits u f g rate step
    exact u.mono (by rw [Nat.mul_succ]; omega) hx

private theorem scanResult_fits (u : Reserve S T) (f : S → A → S × B) (g : T → A → T × B)
    (rate : Nat) (step : ∀ n s x a, u.fits (rate + n) s x →
      u.fits n (f s a).1 (g x a).1 ∧ (g x a).2 = (f s a).2)
    (xs : List A) (n : Nat) (s : S) (x : T) (hx : u.fits (rate * xs.length + n) s x) :
    ((Reserve.same (List B)).prod u).fits n (scanResult f xs s) (scanResult g xs x) := by
  induction xs generalizing s x with
  | nil =>
    exact ⟨rfl, by simpa only [scanResult, List.length_nil, Nat.mul_zero, Nat.zero_add] using hx⟩
  | cons a rest ih =>
    have hs : u.fits (rate + (rate * rest.length + n)) s x := by
      simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm] using hx
    obtain ⟨hn, he⟩ := step _ s x a hs
    obtain ⟨hys, hy⟩ := ih _ _ hn
    change (scanResult g rest (g x a).1).1 = (scanResult f rest (f s a).1).1 at hys
    exact ⟨by simp only [scanResult, he, hys]; rfl, hy⟩

/-- A scan additionally preserves the emitted element at every step. -/
theorem scan (u : Reserve S T) (f : S → A → S × B) (g : T → A → T × B)
    (rate : Nat) (step : ∀ n s x a, u.fits (rate + n) s x →
      u.fits n (f s a).1 (g x a).1 ∧ (g x a).2 = (f s a).2) :
    Buffered ((Reserve.same (List A)).prod u) ((Reserve.same (List B)).prod u)
      (Kernel.scan f) (Kernel.scan g) rate 1 where
  run := by
    rintro ⟨xs, s⟩ b ⟨is, x⟩ k n hr ⟨he, hx⟩
    change is = xs at he
    subst is
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨scanResult g xs x, xs.length + 1, ⟨rfl, rfl⟩, ?_, by simp⟩
    apply scanResult_fits u f g rate step
    exact u.mono (by rw [Nat.mul_succ]; omega) hx

end Buffered
end Engine.Kernel
