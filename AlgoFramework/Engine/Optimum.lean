import Engine.Events

namespace Engine
variable {K V : Type}

/-- A table of optimum witnesses for a relation. Ties are allowed and an
empty fibre must return none. No decision procedure or finiteness is assumed. -/
def Optimum (R : K → V → Prop) (preferred : V → V → Prop) (out : K → Option V) :=
  ∀ k, match out k with
  | none => ¬ ∃ v, R k v
  | some v => R k v ∧ ∀ w, R k w → preferred v w

namespace Optimum
variable {R : K → V → Prop} {prefer : V → V → Prop} {out : K → Option V}

/-- Use a result in the consumer's own proposition, including a literal
`match` on the result. Neither the table nor its implementation is unfolded. -/
@[elab_as_elim]
theorem casesOn (h : Optimum R prefer out) (k : K) {motive : Option V → Prop}
    (absent : (¬ ∃ v, R k v) → motive none)
    (found : ∀ v, (R k v ∧ ∀ w, R k w → prefer v w) → motive (some v)) :
    motive (out k) := by
  specialize h k
  cases e : out k with
  | none => rw [e] at h; exact absent h
  | some v => rw [e] at h; exact found v h

theorem absent (h : Optimum R prefer out) (k : K) :
    out k = none ↔ ¬ ∃ v, R k v := by
  refine h.casesOn k ?_ ?_
  · exact fun no => iff_of_true rfl no
  · exact fun v yes => iff_of_false (by simp) (fun no => no ⟨v,yes.1⟩)

theorem found (h : Optimum R prefer out) {k v} (e : out k = some v) :
    R k v ∧ ∀ w, R k w → prefer v w := by
  specialize h k
  rw [e] at h
  exact h

/-- When the preference is antisymmetric, a feasible optimum uniquely
determines the reported value. -/
theorem found_iff (h : Optimum R prefer out)
    (antisymm : ∀ x y, prefer x y → prefer y x → x = y) {k v} :
    out k = some v ↔ R k v ∧ ∀ w, R k w → prefer v w := by
  refine ⟨h.found, ?_⟩
  intro hv
  cases eq : out k with
  | none => exact ((h.absent k).mp eq ⟨v, hv.1⟩).elim
  | some w =>
    have hw := h.found eq
    exact congrArg some (antisymm w v (hw.2 v hv.1) (hv.2 w hw.1))

/-- Establish the optimum by soundness and a coverage argument, for example
by induction over the mathematical objects witnessing feasibility. -/
theorem of_induction
    (sound : ∀ {k v}, out k = some v → R k v)
    (covers : ∀ {k v}, R k v → ∃ w, out k = some w ∧ prefer w v) :
    Optimum R prefer out := by
  intro k
  cases eq : out k with
  | none =>
    rintro ⟨v, hv⟩
    obtain ⟨w, hw, _⟩ := covers hv
    simp [eq] at hw
  | some v =>
    refine ⟨sound eq, fun w hw => ?_⟩
    obtain ⟨u, hu, le⟩ := covers hw
    rwa [Option.some.inj (hu.symm.trans eq)] at le

/-- Hide a witness or change the reported objective. Every reported answer
must be feasible. Each competitor needs just one representative against
which winning suffices. Neither injectivity nor uniqueness is required. -/
theorem project {W : Type} {T : K → W → Prop} {better : W → W → Prop}
    (h : Optimum R prefer out) (f : K → V → W)
    (sound : ∀ k v, R k v → T k (f k v))
    (cover : ∀ k w, T k w → ∃ u, R k u ∧ ∀ v, R k v → prefer v u → better (f k v) w) :
    Optimum T better (fun k => (out k).map (f k)) := by
  intro k
  dsimp only
  refine h.casesOn k ?_ ?_
  · rintro no ⟨w,hw⟩
    obtain ⟨u,hu,_⟩ := cover k w hw
    exact no ⟨u,hu⟩
  · intro v hv
    refine ⟨sound _ _ hv.1, fun w hw => ?_⟩
    obtain ⟨u,hu,le⟩ := cover k w hw
    exact le v hv.1 (hv.2 u hu)

end Optimum

theorem Optimum.unique {R : K → V → Prop} {preferred : V → V → Prop}
    {a b : K → Option V} (ha : Optimum R preferred a) (hb : Optimum R preferred b)
    (antisymm : ∀ x y, preferred x y → preferred y x → x = y) : a = b := by
  funext k
  specialize ha k
  specialize hb k
  cases ea : a k <;> cases eb : b k <;> simp only [ea,eb] at ha hb
  · rfl
  · exact (ha ⟨_,hb.1⟩).elim
  · exact (hb ⟨_,ha.1⟩).elim
  · exact congrArg some (antisymm _ _ (ha.2 _ hb.1) (hb.2 _ ha.1))

namespace Events

/-- The same semantic theorem works for any implementation of the table.
Relate the original mathematical objects to the generated facts once. -/
theorem Best.optimum {p : Events K (K × V)} {score : V → Nat}
    {m : View K (K × V)} (h : p.Best (fun x => score x.2) m)
    (slot : p.slot = Prod.fst) {R : K → V → Prop}
    (model : ∀ k v, p.Generated (k,v) ↔ R k v) :
    Optimum R (fun x y => score x ≤ score y) (fun k => (m k).map Prod.snd) := by
  intro k
  dsimp only
  cases hx : m k with
  | none =>
    rintro ⟨v,hv⟩
    exact (h.absent k).mp hx ⟨(k,v),by simp [slot],(model _ _).mpr hv⟩
  | some a =>
    obtain ⟨u,x⟩ := a
    have eq : u = k := by simpa only [slot] using (h.sound hx).1
    subst u
    exact ⟨(model _ _).mp (h.sound hx).2, fun w hw =>
      h.minimum hx (show p.slot (k,w) = k by simp [slot]) ((model _ _).mpr hw)⟩

end Events
end Engine
