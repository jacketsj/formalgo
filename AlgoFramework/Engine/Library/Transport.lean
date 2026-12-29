import Engine.BasicAnalysis

/-! Terminal balances, dual bounds and certificates on directed incidence systems. -/

open scoped BigOperators

namespace Engine.Incidence

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable {g : Incidence V E} {cap x : E → Nat} {s t : V} {q : Int}

/-- Bounded, nonnegative edge quantities carrying a prescribed signed transfer. -/
def Transports (g : Incidence V E) (cap : E → Nat) (s t : V)
    (x : E → Nat) (q : Int) : Prop :=
  (∀ e, x e ≤ cap e) ∧ g.net (fun e => (x e : Int)) = transfer s t q

theorem Transports.zero (g : Incidence V E) (cap : E → Nat) (s t : V) :
    g.Transports cap s t (fun _ => 0) 0 := by
  refine ⟨fun e => Nat.zero_le _, ?_⟩
  funext i
  simp

theorem Transports.internal (h : g.Transports cap s t x q) (i : V)
    (hs : i ≠ s) (ht : i ≠ t) : g.net (fun e => (x e : Int)) i = 0 := by
  rw [h.2]
  simp [transfer, Ne.symm hs, Ne.symm ht]

theorem Transports.source (h : g.Transports cap s t x q) (hst : s ≠ t) :
    g.net (fun e => (x e : Int)) s = q := by
  rw [h.2]
  simp [transfer, Ne.symm hst]

theorem Transports.sink (h : g.Transports cap s t x q) (hst : s ≠ t) :
    g.net (fun e => (x e : Int)) t = -q := by
  rw [h.2]
  simp [transfer, hst]

theorem Transports.of_conservation [Finite V] (hst : s ≠ t)
    (hb : ∀ e, x e ≤ cap e) (hs : g.net (fun e => (x e : Int)) s = q)
    (hi : ∀ i, i ≠ s → i ≠ t → g.net (fun e => (x e : Int)) i = 0) :
    g.Transports cap s t x q := by
  classical
  letI := Fintype.ofFinite V
  refine ⟨hb, ?_⟩
  let z : V → Int := fun i => g.net (fun e => (x e : Int)) i - transfer s t q i
  have hz (i : V) (ht : i ≠ t) : z i = 0 := by
    by_cases h : i = s
    · subst i
      simp [z, hs, transfer, Ne.symm hst]
    · simp [z, hi i h ht, transfer, Ne.symm h, Ne.symm ht]
  have hsum : ∑ i, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, g.sum_net_univ, sum_transfer,
      Finset.mem_univ, if_true, sub_self]
  have ht : z t = 0 := by
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t) (fun i _ => hz i)] at hsum
    exact hsum
  funext i
  have hz' : z i = 0 := by
    by_cases hi' : i = t
    · simpa [hi'] using ht
    · exact hz i hi'
  exact sub_eq_zero.mp hz'

/-- Total capacity on the edges leaving a vertex subset. -/
def crossing (g : Incidence V E) (cap : E → Nat) (S : Finset V) : Int :=
  ∑ e ∈ Finset.univ.filter (fun e => g.src e ∈ S ∧ g.dst e ∉ S), (cap e : Int)

theorem Transports.weak_duality (h : g.Transports cap s t x q) (S : Finset V)
    (hs : s ∈ S) (ht : t ∉ S) : q ≤ g.crossing cap S := by
  exact g.transfer_le_crossing S (fun e => (x e : Int)) (fun e => (cap e : Int))
    s t q h.2 hs ht (fun _ => Int.natCast_nonneg _) (fun e => by exact_mod_cast h.1 e)

theorem Transports.eq_crossing_iff (h : g.Transports cap s t x q) (S : Finset V)
    (hs : s ∈ S) (ht : t ∉ S) :
    q = g.crossing cap S ↔
      (∀ e, g.src e ∈ S → g.dst e ∉ S → x e = cap e) ∧
      (∀ e, g.src e ∉ S → g.dst e ∈ S → x e = 0) := by
  simpa [crossing] using
    g.transfer_eq_crossing_iff S (fun e => (x e : Int)) (fun e => (cap e : Int))
      s t q h.2 hs ht (fun _ => Int.natCast_nonneg _) (fun e => by exact_mod_cast h.1 e)

theorem Transports.eq_crossing_of_closed (h : g.Transports cap s t x q) (S : Finset V)
    (hs : s ∈ S) (ht : t ∉ S)
    (hc : ∀ a, g.tail a ∈ S → 0 < slack cap x a → g.head a ∈ S) :
    q = g.crossing cap S := by
  apply (h.eq_crossing_iff S hs ht).2
  constructor
  · intro e hsrc hdst
    have hzero : slack cap x (e, true) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      exact hdst (hc (e, true) (by simpa [tail]) hp)
    have hb := h.1 e
    simp [slack] at hzero
    omega
  · intro e hsrc hdst
    have hzero : slack cap x (e, false) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hp
      exact hsrc (hc (e, false) (by simpa [tail]) hp)
    simpa [slack] using hzero

theorem Transports.optimal_of_eq_crossing (h : g.Transports cap s t x q)
    (S : Finset V) (hs : s ∈ S) (ht : t ∉ S) (he : q = g.crossing cap S) :
    (∀ y r, g.Transports cap s t y r → r ≤ q) ∧
    (∀ T : Finset V, s ∈ T → t ∉ T → g.crossing cap S ≤ g.crossing cap T) := by
  constructor
  · intro y r hy
    rw [he]
    exact hy.weak_duality S hs ht
  · intro T hsT htT
    rw [← he]
    exact h.weak_duality T hsT htT

theorem Transports.optimal_of_closed (h : g.Transports cap s t x q)
    (S : Finset V) (hs : s ∈ S) (ht : t ∉ S)
    (hc : ∀ a, g.tail a ∈ S → 0 < slack cap x a → g.head a ∈ S) :
    (∀ y r, g.Transports cap s t y r → r ≤ q) ∧
    (∀ T : Finset V, s ∈ T → t ∉ T → g.crossing cap S ≤ g.crossing cap T) :=
  h.optimal_of_eq_crossing S hs ht (h.eq_crossing_of_closed S hs ht hc)

theorem Transports.augment [DecidableEq E] (h : g.Transports cap s t x q)
    {p : List (Direction E)} (hw : g.Walk s p t) (d : Nat) (hn : (p.map Prod.fst).Nodup)
    (hd : ∀ a ∈ p, d ≤ slack cap x a) :
    g.Transports cap s t (moveWalk x p d) (q + d) := by
  refine ⟨moveWalk_le cap x p d h.1 hn hd, ?_⟩
  funext i
  rw [Walk.net_moveWalk g hw cap x d hn hd i, h.2, transfer_add]

theorem Transports.scale (h : g.Transports cap s t x q) (k : Nat)
    (cap' : E → Nat) (hc : ∀ e, k * cap e ≤ cap' e) :
    g.Transports cap' s t (fun e => k * x e) ((k : Int) * q) := by
  refine ⟨fun e => (Nat.mul_le_mul_left k (h.1 e)).trans (hc e), ?_⟩
  have ht (u v i : V) (r : Int) :
      transfer u v ((k : Int) * r) i = (k : Int) * transfer u v r i := by
    unfold transfer
    split <;> split <;> simp
  funext i
  simp only [net, Nat.cast_mul, ht, ← Finset.mul_sum]
  change (k : Int) * g.net (fun e => (x e : Int)) i = _
  rw [h.2]

end Engine.Incidence
