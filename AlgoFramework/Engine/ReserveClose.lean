import Engine.Reserve
import Engine.Order

/-! Close a buffered simulation by establishing its initial reserve before
execution and observing its final result. The initial reserve is supplied
explicitly from a proved work budget; it is never inferred from an unknown run. -/
namespace Engine

/-- A public value paired with a supplied natural-number allowance. The
allowance is part of the concrete input rather than a hidden work parameter. -/
def Reserve.supply (A : Type) : Reserve A (A × Nat) where
  fits n a x := x.1 = a ∧ n ≤ x.2
  mono h r := ⟨r.1, Nat.le_trans h r.2⟩

namespace Kernel.Buffered

variable {A B X Y : Type} {src : Reserve A X} {dst : Reserve B Y}
    {p : Kernel A B} {q : Kernel X Y} {rate factor : Nat}

/-- A bounded abstract run consumes at most the reserve paid for its entire
work allowance. The remaining zero-reserve assertion still relates the result. -/
theorem meets (h : Buffered src dst p q rate factor) {a : A} {x : X}
    {goal : B → Prop} {time : Nat} (source : p.Meets a goal time)
    (fit : src.fits (rate * time) a x) :
    q.Meets x (fun y => ∃ b, goal b ∧ dst.fits 0 b y) (factor * time) := by
  obtain ⟨b, k, hp, hg, hk⟩ := source
  have hreserve : src.fits (rate * k + 0) a x :=
    src.mono (by simpa only [Nat.add_zero] using Nat.mul_le_mul_left rate hk) fit
  obtain ⟨y, j, hq, hr, hj⟩ := h.run hp hreserve
  exact ⟨y, j, hq, ⟨b, hg, hr⟩, Nat.le_trans hj (Nat.mul_le_mul_left factor hk)⟩

/-- A separate preparation establishes the required reserve for the input's
proved time allowance. The final observer recovers the public result. -/
theorem solves (h : Buffered src dst p q rate factor) {setup : Kernel A X}
    {goal : A → B → Prop} {time build : A → Nat} (source : p.Solves goal time)
    (prepared : setup.Solves (fun a x => src.fits (rate * time a) a x) build)
    (recover : Y → B) (finish : ∀ b y, dst.fits 0 b y → recover y = b) :
    ((setup.thenDo q).map recover).Solves goal (fun a => build a + factor * time a + 1) := by
  intro a
  have run := (prepared a).thenDo (fun x hx => h.meets (source a) hx)
  exact run.map recover (fun y ⟨b, hg, hr⟩ => by rw [finish b y hr]; exact hg)

/-- An unchanged output representation requires no final observation action. -/
theorem solvesSame {q : Kernel X B} (h : Buffered src (Reserve.same B) p q rate factor)
    {setup : Kernel A X} {goal : A → B → Prop} {time build : A → Nat}
    (source : p.Solves goal time)
    (prepared : setup.Solves (fun a x => src.fits (rate * time a) a x) build) :
    (setup.thenDo q).Solves goal (fun a => build a + factor * time a) := by
  intro a
  have run := (prepared a).thenDo (fun x hx => h.meets (source a) hx)
  refine run.weaken ?_ (Nat.le_refl _)
  rintro y ⟨b, hg, hr⟩
  change y = b at hr
  rwa [hr]

/-- Preparation may have its own uniform constant overhead relative to the
source time estimate. Closure retains that estimate as a RunsIn bound. -/
theorem runsIn (h : Buffered src dst p q rate factor) {setup : Kernel A X}
    {goal : A → B → Prop} {time : A → Nat} (source : p.Solves goal time)
    (prepared : setup.RunsIn (fun a x => src.fits (rate * time a) a x) time)
    (recover : Y → B) (finish : ∀ b y, dst.fits 0 b y → recover y = b) :
    ((setup.thenDo q).map recover).RunsIn goal time := by
  obtain ⟨C, build⟩ := prepared
  refine ⟨C + factor + 1, (h.solves source build recover finish).bound ?_⟩
  intro a
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- Hide the constant factors when the concrete output is already public. -/
theorem runsInSame {q : Kernel X B} (h : Buffered src (Reserve.same B) p q rate factor)
    {setup : Kernel A X} {goal : A → B → Prop} {time : A → Nat}
    (source : p.Solves goal time)
    (prepared : setup.RunsIn (fun a x => src.fits (rate * time a) a x) time) :
    (setup.thenDo q).RunsIn goal time := by
  obtain ⟨C, build⟩ := prepared
  refine ⟨C + factor, (h.solvesSame source build).bound ?_⟩
  intro a
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- Provision a concrete allowance using an explicit input-dependent work
bound. This action supplies only the amount justified by that bound; the
buffered kernel itself realizes the subsequent reserve management. -/
theorem provision {q : Kernel (A × Nat) B}
    (h : Buffered (Reserve.supply A) (Reserve.same B) p q rate factor)
    {goal : A → B → Prop} {time : A → Nat} (source : p.Solves goal time) :
    (q.prepare (fun a => (a, rate * time a))).Solves goal (fun a => 1 + factor * time a) :=
  h.solvesSame source (solves_act _ (fun _ => ⟨rfl, Nat.le_refl _⟩))

/-- The explicitly provisioned kernel also has the original order of work. -/
theorem provisionRunsIn {q : Kernel (A × Nat) B}
    (h : Buffered (Reserve.supply A) (Reserve.same B) p q rate factor)
    {goal : A → B → Prop} {time : A → Nat} (source : p.Solves goal time) :
    (q.prepare (fun a => (a, rate * time a))).RunsIn goal time := by
  refine ⟨factor + 1, (h.provision source).bound ?_⟩
  intro a
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

end Kernel.Buffered
end Engine
