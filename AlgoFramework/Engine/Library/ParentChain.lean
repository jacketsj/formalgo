import Engine.Library.Frontier

namespace Engine.Library.Frontier

open PartialMap
variable {A : Type}
variable {E : Nat → A → Nat → Prop} {s u v : Nat} {m m' : Table A}
variable {vs : List Nat} {xs : List A}

theorem Chain.nodup (h : Chain E s m v vs xs) : vs.Nodup := by
  induction h with
  | root _ => simp
  | attach _ _ _ fresh ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩

theorem Chain.mem_marked (h : Chain E s m v vs xs) {w : Nat} (hw : w ∈ vs) :
    marked m w := by
  induction h with
  | root hs =>
    simp only [List.mem_singleton] at hw
    simpa [hw] using hs
  | attach _ _ link _ ih =>
    rcases List.mem_cons.mp hw with he | ht
    · subst w
      simp [marked, link]
    · exact ih ht

theorem Chain.source_mem (h : Chain E s m v vs xs) : s ∈ vs := by
  induction h with
  | root _ => simp
  | attach _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Chain.length_eq (h : Chain E s m v vs xs) : vs.length = xs.length + 1 := by
  induction h with
  | root _ => rfl
  | attach _ _ _ _ ih => simp [ih]

theorem Chain.length_le (h : Chain E s m v vs xs) : xs.length ≤ m.length := by
  have hsub : vs ⊆ List.range m.length := by
    intro w hw
    apply List.mem_range.mpr
    by_contra hn
    have he : m.length ≤ w := Nat.le_of_not_gt hn
    exact h.mem_marked hw (by simp [cells, List.getElem?_eq_none he])
  have hlen : vs.length ≤ (List.range m.length).length :=
    (h.nodup.subperm hsub).length_le
  rw [List.length_range, h.length_eq] at hlen
  exact Nat.le_of_succ_le hlen

theorem Chain.mono (h : Chain E s m v vs xs) (ext : Extends (cells m) (cells m')) :
    Chain E s m' v vs xs := by
  induction h with
  | root hs => exact Chain.root (ext.retains hs)
  | attach _ live link fresh ih => exact Chain.attach ih live (ext link) fresh

theorem Forest.insert (h : Forest E s m) (old : marked m u) {a : A} (live : E u a v)
    (put : PartialMap.Insert (cells m) (cells m') v (u, a)) : Forest E s m' := by
  refine ⟨put.kept h.root, ?_⟩
  intro w hw
  by_cases he : w = v
  · subst w
    obtain ⟨vs, xs, path⟩ := h.sound u old
    have fresh : v ∉ vs := fun hv => path.mem_marked hv put.before
    exact ⟨v :: vs, xs ++ [a], Chain.attach (path.mono put.extendsMap) live put.after fresh⟩
  · have prior : marked m w := by
      simpa only [marked, put.other w he] using hw
    obtain ⟨vs, xs, path⟩ := h.sound w prior
    exact ⟨vs, xs, path.mono put.extendsMap⟩

theorem Chain.previous_iterate [Inhabited A] (h : Chain E s m v vs xs)
    (fuel : Nat) (enough : xs.length ≤ fuel) (suffix : List A) :
    History.atStep (previous m s) (v, suffix) fuel = (s, xs ++ suffix) := by
  induction h generalizing fuel suffix with
  | root _ =>
    induction fuel with
    | zero => rfl
    | succ fuel ih =>
      rw [History.atStep_succ, ih (by simp)]
      simp [previous]
  | @attach u v a vs xs before live link fresh ih =>
    have ne : v ≠ s := fun hv => fresh (hv ▸ before.source_mem)
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have hb : xs.length ≤ fuel := by simpa using enough
      unfold History.atStep
      rw [Function.iterate_succ_apply]
      simp only [previous, ne, if_false, link, Option.getD_some]
      change History.atStep (previous m s) (u, a :: suffix) fuel = _
      rw [ih fuel hb (a :: suffix)]
      simp

theorem Chain.trace_eq [Inhabited A] (h : Chain E s m v vs xs) :
    trace m s v = xs := by
  unfold trace
  rw [h.previous_iterate m.length h.length_le []]
  simp

theorem Forest.trace_chain [Inhabited A] (h : Forest E s m) (v : Nat) (hv : marked m v) :
    ∃ vs, Chain E s m v vs (trace m s v) := by
  obtain ⟨vs, xs, path⟩ := h.sound v hv
  exact ⟨vs, path.trace_eq ▸ path⟩

end Engine.Library.Frontier
