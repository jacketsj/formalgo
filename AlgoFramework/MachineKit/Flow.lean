import MachineKit.Effect
import MachineKit.Protected
import Engine.Scope

/-! Track polynomial bounds on selected output fields as well as the
growth of the full live state. A later stage can use the derived fields
of an earlier stage as its bounded input. -/
namespace MachineKit.Control
open Engine

structure Flow {A B : Type} [Layout A] [Layout B]
    (keep : A → A) (out : B → B) (p : Kernel A B) where
  cap : Envelope
  sound : ∀ {m n x y k}, 1 < m → m ≤ n → SizeOK n x → SizeOK m (keep x) →
    p.run x y k → SizeOK (n + cap.eval m k) y ∧ SizeOK (cap.eval m k) (out y)

namespace Flow

variable {A B C : Type} [Layout A] [Layout B] [Layout C]
  {keep : A → A} {out : B → B} {p : Kernel A B}

/-- The bounded portion of the first output supplies the second input's
cap. The whole live state may increase by both allowances. -/
def thenDo {q : Kernel B C} {finish : C → C}
    (h : Flow keep out p) (next : Flow out finish q) : Flow keep finish (p.thenDo q) where
  cap := h.cap.add (h.cap.thenDo next.cap)
  sound := by
    intro m n x z k hm hmn hs hk hr
    obtain ⟨y, i, j, hp, hq, rfl⟩ := hr
    obtain ⟨hsize, hbounded⟩ := h.sound hm hmn hs hk hp
    have hm' : 1 < h.cap.eval m i := hm.trans_le (h.cap.covers m i)
    obtain ⟨hfinal, hout⟩ := next.sound hm' (Nat.le_add_left _ _) hsize hbounded hq
    have hi : h.cap.eval m i ≤ h.cap.eval m (i + j) :=
      h.cap.mono le_rfl (Nat.le_add_right _ _)
    have hj : next.cap.eval (h.cap.eval m i) j ≤ next.cap.eval (h.cap.eval m (i + j)) (i + j) :=
      next.cap.mono hi (Nat.le_add_left _ _)
    refine ⟨hfinal.widen ?_, hout.widen ?_⟩
    · change n + h.cap.eval m i + next.cap.eval (h.cap.eval m i) j ≤
        n + (h.cap.eval m (i + j) + next.cap.eval (h.cap.eval m (i + j)) (i + j))
      omega
    · exact hj.trans (Nat.le_add_left _ _)

/-- Join the bounds of both alternatives, accounting for the guard's
contribution to the total work. -/
def branch {q : Kernel A B} (h : Flow keep out p) (next : Flow keep out q) (g : A → Prop) :
    Flow keep out (Kernel.branch g p q) where
  cap := h.cap.join next.cap
  sound := by
    intro m n x y k hm hmn hs hk hr
    rcases hr with ⟨_, i, hp, rfl⟩ | ⟨_, i, hq, rfl⟩
    · obtain ⟨hsize, hout⟩ := h.sound hm hmn hs hk hp
      have hi : h.cap.eval m i ≤ (h.cap.join next.cap).eval m (1 + i) :=
        (h.cap.mono le_rfl (Nat.le_add_left _ _)).trans (Nat.le_max_left _ _)
      exact ⟨hsize.widen (Nat.add_le_add_left hi _), hout.widen hi⟩
    · obtain ⟨hsize, hout⟩ := next.sound hm hmn hs hk hq
      have hi : next.cap.eval m i ≤ (h.cap.join next.cap).eval m (1 + i) :=
        (next.cap.mono le_rfl (Nat.le_add_left _ _)).trans (Nat.le_max_right _ _)
      exact ⟨hsize.widen (Nat.add_le_add_left hi _), hout.widen hi⟩

/-- Retain only the observed output fields needed by the subsequent
computation. -/
def narrow (h : Flow keep out p) (target : B → B) (ok : Protected out target) :
    Flow keep target p where
  cap := h.cap
  sound hm hmn hs hk hr := by
    obtain ⟨hsize, hout⟩ := h.sound hm hmn hs hk hr
    exact ⟨hsize, ok.sound (hm.trans_le (h.cap.covers _ _)) hout⟩

def weakenInput (h : Flow keep out p) (source : A → A) (ok : Protected source keep) :
    Flow source out p where
  cap := h.cap
  sound hm hmn hs hk := h.sound hm hmn hs (ok.sound hm hk)

/-- A separate preservation proof can recover an effect on any stable
output fields, using the established bound for the full live state. -/
def toEffect (h : Flow keep out p) {stable : B → B}
    (preserved : ∀ {m x y k}, 1 < m → SizeOK m (keep x) → p.run x y k → SizeOK m (stable y)) :
    Effect keep stable p where
  delta := h.cap
  sound hm hmn hs hk hr := ⟨(h.sound hm hmn hs hk hr).1, preserved hm hk hr⟩

/-- Dropping private workspace preserves the bounds of the retained
public component. -/
def scope (out : B → B) (drop : C → C)
    {q : Kernel A (B × C)} (h : Flow keep (fun y => (out y.1, drop y.2)) q) :
    Flow keep out (Kernel.scope q) where
  cap := h.cap
  sound := by
    intro m n x y k hm hmn hs hk hr
    obtain ⟨extra, j, hq, rfl⟩ := hr
    obtain ⟨hsize, hout⟩ := h.sound hm hmn hs hk hq
    have le := h.cap.mono (Nat.le_refl m) (Nat.le_add_right j 1)
    exact ⟨(SizeOK.pair_iff.mp hsize).1.widen (Nat.add_le_add_left le n),
      (SizeOK.pair_iff.mp hout).1.widen le⟩

end Flow

/-- A preserved bound is also a polynomial bound on the selected output. -/
def Effect.flow {A B : Type} [Layout A] [Layout B] {keep : A → A} {out : B → B}
    {p : Kernel A B} (h : Effect keep out p) : Flow keep out p where
  cap := h.delta
  sound hm hmn hs hk hr := by
    obtain ⟨hsize, hout⟩ := h.sound hm hmn hs hk hr
    exact ⟨hsize, hout.widen (h.delta.covers _ _)⟩

end MachineKit.Control
