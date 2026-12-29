import Engine.Library.Dense
import Engine.Library.Screen

/-! Equivalence of the affine iteration under changes of finite coordinates,
and a dense representation of the same finite family of forms. -/
namespace Engine.Library

namespace AffineTable

variable {I J K L : Type}

/-- Read the rows and columns of a table in new coordinates. -/
def reorder (e : K ≃ I) (f : L ≃ J) (p : AffineTable I J) : AffineTable K L :=
  ⟨fun k => p.base (e k), fun k l => p.coeff (e k) (f l)⟩

theorem atScale_reorder [Fintype J] [Fintype L]
    (e : K ≃ I) (f : L ≃ J) (p : AffineTable I J)
    (d : Nat) (x : J → Nat) (k : K) :
    (p.reorder e f).atScale d (x ∘ f) k = p.atScale d x (e k) := by
  unfold atScale FinitePairing.mulVec reorder
  congr 1
  exact f.sum_comp (fun j => p.coeff (e k) j * x j)

theorem price_reorder [Fintype I] [Fintype K]
    (e : K ≃ I) (f : L ≃ J) (p : AffineTable I J) (w : I → Nat) (l : L) :
    (p.reorder e f).price (w ∘ e) l = p.price w (f l) := by
  unfold price FinitePairing.pair reorder
  exact e.sum_comp (fun i => w i * p.coeff i (f l))

theorem small_reorder [Fintype J] [Fintype L]
    (e : K ≃ I) (f : L ≃ J) (p : AffineTable I J) (B : Nat) :
    Averaging.Small (p.reorder e f) B ↔ Averaging.Small p B := by
  have h (k : K) : FinitePairing.total ((p.reorder e f).coeff k) =
      FinitePairing.total (p.coeff (e k)) := f.sum_comp (p.coeff (e k))
  unfold Averaging.Small
  constructor
  · intro hp i
    have hi := hp (e.symm i)
    rw [h] at hi
    simpa [reorder] using hi
  · intro hp k
    rw [h]
    exact hp (e k)

end AffineTable

namespace Averaging

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  (e : K ≃ I) (f : L ≃ J) (p q : AffineTable I J)

omit [Fintype J] [Fintype L] in
theorem best_reorder (w : I → Nat) :
    best (p.reorder e f) (q.reorder e f) (w ∘ e) = best p q w ∘ f := by
  funext l
  simp [best, AffineTable.price_reorder, Function.comp_apply]

theorem step_reorder (s : State I J) :
    step (p.reorder e f) (q.reorder e f) (s.1 ∘ e, s.2 ∘ f) =
      ((step p q s).1 ∘ e, (step p q s).2 ∘ f) := by
  unfold step
  simp only [best_reorder, AffineTable.atScale_reorder, Function.comp_apply]
  rfl

theorem path_reorder (t : Nat) :
    path (p.reorder e f) (q.reorder e f) t =
      ((path p q t).1 ∘ e, (path p q t).2 ∘ f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold path at *
    rw [History.atStep_succ, ih, step_reorder, History.atStep_succ]

theorem counts_reorder (T : Nat) :
    counts (p.reorder e f) (q.reorder e f) T = counts p q T ∘ f := by
  rw [counts, path_reorder]
  rfl

namespace Dense

variable {m n : Nat} {I J : Type} (e : Fin m ≃ I) (f : Fin n ≃ J)

/-- Materialize both sides of a family of forms with the given enumerations. -/
def pack (p q : I → Form J) (B : Nat) : Input :=
  (m, n, B,
    (Coordinates.materialize (fun i => (p (e i)).base),
      Rectangle.materialize (fun i j => (p (e i)).coeff (f j))),
    (Coordinates.materialize (fun i => (q (e i)).base),
      Rectangle.materialize (fun i j => (q (e i)).coeff (f j))))

variable (p q : I → Form J) (B : Nat)

@[simp] theorem left_pack : left (pack e f p q B) = (Form.table p).reorder e f := by
  unfold left read
  simp [pack, AffineTable.reorder, Form.table]

@[simp] theorem right_pack : right (pack e f p q B) = (Form.table q).reorder e f := by
  unfold right read
  simp [pack, AffineTable.reorder, Form.table]

@[simp] theorem rounds_pack [Fintype I] :
    rounds (pack e f p q B) = Form.scale I B := by
  have h : m = Fintype.card I := by simpa using Fintype.card_congr e
  simp only [rounds, rows, width, pack, Form.scale, h]

theorem solve_pack [Fintype I] [Fintype J]
    (hp : ∀ i, (p i).atScale 1 (fun _ => 1) ≤ B) (j : Fin n) :
    solve (pack e f p q B) j = Form.candidate p q B (f j) := by
  have h : Small (left (pack e f p q B)) (width (pack e f p q B)) := by
    rw [left_pack]
    exact (AffineTable.small_reorder e f (Form.table p) B).mpr
      ((Form.table_small p B).mpr hp)
  rw [solve_counts _ h, left_pack, right_pack]
  change counts ((Form.table p).reorder e f) ((Form.table q).reorder e f)
    (rounds (pack e f p q B)) j = _
  rw [counts_reorder, rounds_pack]
  rfl

@[simp] theorem work_pack :
    work (pack e f p q B) = (m * B ^ 2 + 2) * (m + 1) * (n + 1) := by
  rfl

theorem pack_lengths :
    (pack e f p q B).2.2.2.1.1.length = m ∧
    (pack e f p q B).2.2.2.1.2.length = m * n ∧
    (pack e f p q B).2.2.2.2.1.length = m ∧
    (pack e f p q B).2.2.2.2.2.length = m * n := by
  simp [pack]

theorem pack_size :
    (pack e f p q B).2.2.2.1.1.length + (pack e f p q B).2.2.2.1.2.length +
      (pack e f p q B).2.2.2.2.1.length + (pack e f p q B).2.2.2.2.2.length =
      2 * m * (n + 1) := by
  simp [pack, Nat.mul_add, Nat.mul_assoc]
  omega

end Dense
end Averaging
end Engine.Library
