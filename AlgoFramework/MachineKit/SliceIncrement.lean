import MachineKit.FlowRules

/-! An additive allowance may concern only a selected slice of the live
state. Independent protected fields supply its initial parameter cap. -/
namespace MachineKit.Control
open Engine

structure SliceIncrement {A B : Type} [Layout A] [Layout B]
    (keep live : A → A) (out : B → B) (p : Kernel A B) where
  delta : Envelope
  sound : ∀ {m n x y k}, 1 < m → m ≤ n → SizeOK n (live x) → SizeOK m (keep x) →
    p.run x y k → SizeOK (n + delta.eval m k) (out y)

namespace SliceIncrement

variable {A B C : Type} [Layout A] [Layout B] [Layout C]
  {keep live : A → A} {out : B → B} {p : Kernel A B}

/-- Compose increments of the selected slice through a preserved
parameter cap. -/
def thenDo {q : Kernel B C} {mid : B → B} {last : C → C}
    (h : SliceIncrement keep live out p) (held : Preserves keep mid p)
    (next : SliceIncrement mid out last q) :
    SliceIncrement keep live last (p.thenDo q) where
  delta := h.delta.add next.delta
  sound := by
    intro m n x z k hm hmn hs hk hr
    obtain ⟨y, i, j, hp, hq, rfl⟩ := hr
    have hsize := h.sound hm hmn hs hk hp
    have hmid := held hm hk hp
    have hfinal := next.sound hm (hmn.trans (Nat.le_add_right _ _)) hsize hmid hq
    have hi : h.delta.eval m i ≤ h.delta.eval m (i + j) :=
      h.delta.mono le_rfl (Nat.le_add_right _ _)
    have hj : next.delta.eval m j ≤ next.delta.eval m (i + j) :=
      next.delta.mono le_rfl (Nat.le_add_left _ _)
    apply hfinal.widen
    change n + h.delta.eval m i + next.delta.eval m j ≤
      n + (h.delta.eval m (i + j) + next.delta.eval m (i + j))
    omega

def branch {q : Kernel A B}
    (h : SliceIncrement keep live out p) (other : SliceIncrement keep live out q)
    (g : A → Prop) : SliceIncrement keep live out (Kernel.branch g p q) where
  delta := h.delta.join other.delta
  sound := by
    intro m n x y k hm hmn hs hk hr
    rcases hr with ⟨_, i, hp, rfl⟩ | ⟨_, i, hq, rfl⟩
    · have hi : h.delta.eval m i ≤ (h.delta.join other.delta).eval m (1 + i) :=
        (h.delta.mono le_rfl (Nat.le_add_left _ _)).trans (Nat.le_max_left _ _)
      exact (h.sound hm hmn hs hk hp).widen (Nat.add_le_add_left hi n)
    · have hi : other.delta.eval m i ≤ (h.delta.join other.delta).eval m (1 + i) :=
        (other.delta.mono le_rfl (Nat.le_add_left _ _)).trans (Nat.le_max_right _ _)
      exact (other.sound hm hmn hs hk hq).widen (Nat.add_le_add_left hi n)

/-- Accumulate slice growth across iterations using the original
parameter cap and the total work. -/
def loop {p : Kernel A A} (h : SliceIncrement keep live live p)
    (held : Preserves keep keep p) (g : A → Prop) :
    SliceIncrement keep live live (Kernel.loop g p) where
  delta := h.delta.repeated
  sound := by
    intro m n x y k hm hmn hs hk hr
    change Kernel.Repeat g p x y k at hr
    induction hr generalizing n with
    | stop => exact hs.widen (Nat.le_add_right _ _)
    | @step x y z i j _ hb tail ih =>
      have hsize := h.sound hm hmn hs hk hb
      have hprotected := held hm hk hb
      have hfinal := ih (hmn.trans (Nat.le_add_right _ _)) hsize hprotected
      have hjpos : 1 ≤ j := by cases tail <;> omega
      have hi : h.delta.eval m i ≤ h.delta.eval m (1 + i + j) :=
        h.delta.mono le_rfl (by omega)
      have hj : h.delta.eval m j ≤ h.delta.eval m (1 + i + j) :=
        h.delta.mono le_rfl (by omega)
      have hjmul := Nat.mul_le_mul_left j hj
      have hsum : h.delta.eval m (1 + i + j) + j * h.delta.eval m (1 + i + j) ≤
          (1 + i + j) * h.delta.eval m (1 + i + j) := by
        have hm := Nat.mul_le_mul_right (h.delta.eval m (1 + i + j))
          (show 1 + j ≤ 1 + i + j by omega)
        simpa only [Nat.add_mul, Nat.one_mul] using hm
      apply hfinal.widen
      change n + h.delta.eval m i + max 1 j * h.delta.eval m j ≤
        n + max 1 (1 + i + j) * h.delta.eval m (1 + i + j)
      rw [max_eq_right hjpos, max_eq_right (show 1 ≤ 1 + i + j by omega)]
      omega

def narrow (h : SliceIncrement keep live out p) (target : B → B)
    (ok : Protected out target) : SliceIncrement keep live target p where
  delta := h.delta
  sound hm hmn hs hk hr :=
    ok.sound ((hm.trans_le hmn).trans_le (Nat.le_add_right _ _)) (h.sound hm hmn hs hk hr)

def weakenInput (h : SliceIncrement keep live out p) (fixed start : A → A)
    (hk : Protected fixed keep) (hl : Protected start live) :
    SliceIncrement fixed start out p where
  delta := h.delta
  sound hm hmn hs hb := h.sound hm hmn (hl.sound (hm.trans_le hmn) hs) (hk.sound hm hb)

/-- The selected input slice also supplies an absolute bound on the
selected output, while an independent flow bounds the full state. -/
def flow {tmp : B → B} (h : SliceIncrement keep live out p) (full : Flow keep tmp p)
    (ok : Protected live keep) : Flow live out p where
  cap := full.cap.join (Envelope.stable.add h.delta)
  sound := by
    intro m n x y k hm hmn hs hk hr
    have hprotected := ok.sound hm hk
    have hsize := (full.sound hm hmn hs hprotected hr).1
    have hout := h.sound hm le_rfl hk hprotected hr
    exact ⟨hsize.widen (Nat.add_le_add_left (le_max_left _ _) _), hout.widen (le_max_right _ _)⟩

def scope (out : B → B) (drop : C → C) {q : Kernel A (B × C)}
    (h : SliceIncrement keep live (fun z => (out z.1, drop z.2)) q) :
    SliceIncrement keep live out (Kernel.scope q) where
  delta := h.delta
  sound := by
    intro m n x y k hm hmn hs hk hr
    obtain ⟨extra, j, hq, rfl⟩ := hr
    have hsize := h.sound hm hmn hs hk hq
    have le := h.delta.mono (Nat.le_refl m) (Nat.le_add_right j 1)
    exact (SizeOK.pair_iff.mp hsize).1.widen (Nat.add_le_add_left le n)

/-- Only the output carried into the next iteration needs an additive
bound. Temporary values are covered by the implementation certificate. -/
def effect {p : Kernel A A} (h : SliceIncrement keep id id p)
    (stable : Preserves keep keep p) : Effect keep keep p where
  delta := h.delta
  sound hm hmn hs hk run := ⟨h.sound hm hmn hs hk run, stable hm hk run⟩

end SliceIncrement
end MachineKit.Control
