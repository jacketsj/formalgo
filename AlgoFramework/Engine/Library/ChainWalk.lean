import Engine.Library.ParentChain

namespace Engine.Incidence

variable {V E : Type*} {g : Incidence V E}

theorem Walk.append {u v w : V} {p q : List (Direction E)}
    (hp : g.Walk u p v) (hq : g.Walk v q w) : g.Walk u (p ++ q) w := by
  induction hp with
  | nil => exact hq
  | cons a hp ih => exact Walk.cons a (ih hq)

end Engine.Incidence

namespace Engine.Library.Frontier

variable {V E A : Type}

theorem Chain.target_mem {R : Nat → A → Nat → Prop}
    {s u : Nat} {m : Table A} {vs : List Nat} {xs : List A}
    (h : Chain R s m u vs xs) : u ∈ vs := by
  cases h <;> simp

/-- Every earlier edge has both of its endpoints among the discovered keys. -/
theorem Chain.endpoint_mem {g : Incidence V E} {key : V → Nat}
    {arc : A → Engine.Incidence.Direction E} {R : Nat → A → Nat → Prop}
    (he : ∀ u a v, R u a v → key (g.tail (arc a)) = u ∧ key (g.head (arc a)) = v)
    {s u : Nat} {m : Table A} {vs : List Nat} {xs : List A}
    (h : Chain R s m u vs xs) :
    ∀ a ∈ xs, key (g.src (arc a).1) ∈ vs ∧ key (g.dst (arc a).1) ∈ vs := by
  induction h with
  | root _ => simp
  | @attach u v a vs xs before live link fresh ih =>
    intro b hb
    rw [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · exact ⟨List.mem_cons_of_mem _ (ih b hb).1, List.mem_cons_of_mem _ (ih b hb).2⟩
    · subst b
      obtain ⟨ht, hh⟩ := he u a v live
      have ht' : key (g.tail (arc a)) ∈ v :: vs := by
        rw [ht]
        exact List.mem_cons_of_mem _ before.target_mem
      have hh' : key (g.head (arc a)) ∈ v :: vs := by simp [hh]
      cases hdir : (arc a).2 <;>
        simp only [Engine.Incidence.tail, Engine.Incidence.head, hdir, Bool.false_eq_true,
          if_false, if_true] at ht' hh'
      · exact ⟨hh', ht'⟩
      · exact ⟨ht', hh'⟩

theorem Chain.walk {g : Incidence V E} {key : V → Nat}
    (hk : Function.Injective key) {arc : A → Engine.Incidence.Direction E}
    {active : A → Prop} {R : Nat → A → Nat → Prop}
    (he : ∀ u a v, R u a v →
      key (g.tail (arc a)) = u ∧ key (g.head (arc a)) = v ∧ active a)
    {s t : V} {m : Table A} {vs : List Nat} {xs : List A}
    (h : Chain R (key s) m (key t) vs xs) :
    g.Walk s (xs.map arc) t ∧ (xs.map (fun a => (arc a).1)).Nodup ∧
      (∀ a ∈ xs, active a) := by
  suffices aux : ∀ {u vs xs}, Chain R (key s) m u vs xs → ∀ t, key t = u →
      g.Walk s (xs.map arc) t ∧ (xs.map (fun a => (arc a).1)).Nodup ∧
        (∀ a ∈ xs, active a) from aux h t rfl
  intro u vs xs h
  induction h with
  | root _ =>
    intro t ht
    have hts : t = s := hk ht
    subst t
    exact ⟨Engine.Incidence.Walk.nil s, by simp, by simp⟩
  | @attach u v a vs xs before live link fresh ih =>
    intro t ht
    obtain ⟨hTail, hHead, hActive⟩ := he u a v live
    obtain ⟨hw, hn, ha⟩ := ih (g.tail (arc a)) hTail
    have ht' : g.head (arc a) = t := hk (hHead.trans ht.symm)
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_append, List.map_singleton, ← ht']
      exact hw.append (Engine.Incidence.Walk.cons (arc a) (Engine.Incidence.Walk.nil _))
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hn, by simp, ?_⟩
      intro e he' f hf hef
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he'
      have hf' : f = (arc a).1 := by simpa using hf
      have hEq : (arc b).1 = (arc a).1 := hef.trans hf'
      obtain ⟨hSrc, hDst⟩ := before.endpoint_mem
        (fun u a v hr => ⟨(he u a v hr).1, (he u a v hr).2.1⟩) b hb
      rw [hEq] at hSrc hDst
      apply fresh
      rw [← hHead]
      cases hdir : (arc a).2 <;> simp [Engine.Incidence.head, hdir, hSrc, hDst]
    · intro b hb
      rw [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact ha b hb
      · exact hActive

end Engine.Library.Frontier
