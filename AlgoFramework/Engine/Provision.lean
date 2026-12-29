import Engine.IntervalReserve
import Engine.ReserveClose
import Engine.ReserveMap
import Engine.Collect
import Engine.Domain

/-! Before running a buffered program, allocate its private storage using
the proved public work budget. Each new buffer contributes linearly to
the construction price. -/
namespace Engine

variable {A B C X Y : Type}

structure Provision (u : Reserve B Y) (seed : A → B) (init : Kernel (A × Nat) (Y × Nat))
    (cost : Nat) : Prop where
  ready : init.Solves (fun x y => y.2 = x.2 ∧ u.fits x.2 (seed x.1) y.1)
    (fun x => cost * (x.2 + 1))

namespace Provision

/-- Start with the public input and the supplied reserve in a scalar. -/
theorem root (A : Type) :
    Provision (Reserve.same A) id (Kernel.act (id : A × Nat → A × Nat)) 1 where
  ready := by
    intro x
    refine ⟨x, 1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    change 1 ≤ 1 * (x.2 + 1)
    omega

variable {u : Reserve B Y} {seed : A → B} {init : Kernel (A × Nat) (Y × Nat)} {cost : Nat}

/-- Allocate another independent empty interval, with spare capacity at
both ends. The prior provision and the supplied reserve are retained. -/
theorem fresh (h : Provision u seed init cost) (R : Type) [Inhabited R] :
    Provision (u.prod (IntervalBuffer.view R)) (fun a => (seed a, ([] : List R)))
      ((init.thenDo (Kernel.allocateRows R (fun x => x.2 + x.2))).map
        (fun t => ((t.1.1, (t.1.2, t.1.2, t.2)), t.1.2))) (cost + 2) where
  ready := by
    intro x
    obtain ⟨t, k, hr, ⟨hn, ht⟩, hk⟩ := h.ready x
    let backing := List.replicate (t.2 + t.2) (default : R)
    refine ⟨((t.1, (t.2, t.2, backing)), t.2), k + (t.2 + t.2 + 1) + 1,
      ⟨(t, backing), k + (t.2 + t.2 + 1), 1,
        ⟨t, k, t.2 + t.2 + 1, hr, ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      ⟨hn, ht, ?_⟩, ?_⟩
    · rw [← hn]
      exact IntervalBuffer.empty_fits t.2
    · change k ≤ cost * (x.2 + 1) at hk
      change k + (t.2 + t.2 + 1) + 1 ≤ (cost + 2) * (x.2 + 1)
      rw [hn, Nat.add_mul]
      omega

/-- Close a buffered computation by provisioning its initial state,
applying the initial representation map, and invoking the concrete tail.
The entire construction and run has a uniform multiple of the public
work budget plus one. -/
private theorem execute (h : Provision u seed init cost) {v : Reserve C X}
    {f : B → C} {g : Y → X} {startRate rate factor : Nat}
    {D Z : Type} {dst : Reserve D Z} {p : Kernel C D} {q : Kernel X Z}
    (first : Reserve.Maps u v f g startRate)
    (tail : Kernel.Buffered v dst p q rate factor)
    {a : A} {goal : D → Prop} {time : A → Nat}
    (source : (p.prepare (fun a => f (seed a))).Meets a goal (time a)) :
    (((init.prepare (fun x => (x, startRate + rate * time x))).map
      (fun t => g t.1)).thenDo q).Meets a (fun z => ∃ b, goal b ∧ dst.fits 0 b z)
      ((cost * (startRate + rate + 1) + factor + 2) * (time a + 1)) := by
  have pre := Kernel.Meets.prepare (fun x => (x, startRate + rate * time x))
    (h.ready (a, startRate + rate * time a))
  have setup := pre.map (fun t => g t.1) (fun t ht =>
    first.run (rate * time a) (seed a) t.1 ht.2)
  have abstract : p.Meets (f (seed a)) goal (time a) := by
    obtain ⟨b, k, ⟨_, _, j, ⟨rfl, rfl⟩, hr, rfl⟩, hb, hk⟩ := source
    exact ⟨b, j, hr, hb, by omega⟩
  have run := setup.thenDo (fun x hx => tail.meets abstract hx)
  refine run.weaken (fun _ hy => hy) ?_
  have hcap : startRate + rate * time a + 1 ≤ (startRate + rate + 1) * (time a + 1) := by
    rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hc := Nat.mul_le_mul_left cost hcap
  change 1 + cost * (startRate + rate * time a + 1) + 1 + factor * time a ≤
    (cost * (startRate + rate + 1) + factor + 2) * (time a + 1)
  rw [← Nat.mul_assoc] at hc
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add factor, Nat.mul_one, Nat.mul_add 2, Nat.mul_one]
  omega

/-- Execute with an unchanged public output representation on an
encoded input domain. -/
theorem solveOn (h : Provision u seed init cost) {v : Reserve C X}
    {f : B → C} {g : Y → X} {startRate rate factor : Nat}
    {D E : Type} {d : Domain E A} {p : Kernel C D} {q : Kernel X D}
    (first : Reserve.Maps u v f g startRate)
    (tail : Kernel.Buffered v (Reserve.same D) p q rate factor)
    {goal : E → D → Prop} {time : A → Nat}
    (source : (p.prepare (fun a => f (seed a))).SolvesOn d goal time) :
    (((init.prepare (fun x => (x, startRate + rate * time x))).map
      (fun t => g t.1)).thenDo q).SolvesOn d goal
      (fun x => (cost * (startRate + rate + 1) + factor + 2) * (time x + 1)) := by
  intro a
  apply (h.execute first tail (time := time) (source a)).weaken _ (Nat.le_refl _)
  rintro y ⟨b, hb, hy⟩
  change y = b at hy
  rwa [hy]

/-- Execute and recover the public result on an encoded input domain. -/
theorem recoverOn (h : Provision u seed init cost) {v : Reserve C X}
    {f : B → C} {g : Y → X} {startRate rate factor : Nat}
    {D E Z : Type} {d : Domain E A} {dst : Reserve D Z} {p : Kernel C D} {q : Kernel X Z}
    (first : Reserve.Maps u v f g startRate)
    (tail : Kernel.Buffered v dst p q rate factor)
    (finish : Z → D) (correct : ∀ c z, dst.fits 0 c z → finish z = c)
    {goal : E → D → Prop} {time : A → Nat}
    (source : (p.prepare (fun a => f (seed a))).SolvesOn d goal time) :
    ((((init.prepare (fun x => (x, startRate + rate * time x))).map
      (fun t => g t.1)).thenDo q).map finish).SolvesOn d goal
      (fun x => (cost * (startRate + rate + 1) + factor + 3) * (time x + 1)) := by
  intro a
  have run := (h.execute first tail (time := time) (source a)).map finish
    (fun z ⟨b, hb, hz⟩ => by rwa [correct b z hz])
  refine run.weaken (fun _ hy => hy) ?_
  change (cost * (startRate + rate + 1) + factor + 2) * (time (d.encode a) + 1) + 1 ≤
    (cost * (startRate + rate + 1) + factor + 3) * (time (d.encode a) + 1)
  rw [Nat.add_mul, Nat.add_mul _ 3]
  omega

/-- Execute with an unchanged public output representation. -/
theorem solve (h : Provision u seed init cost) {v : Reserve C X}
    {f : B → C} {g : Y → X} {startRate rate factor : Nat}
    {D : Type} {p : Kernel C D} {q : Kernel X D}
    (first : Reserve.Maps u v f g startRate)
    (tail : Kernel.Buffered v (Reserve.same D) p q rate factor)
    {goal : A → D → Prop} {time : A → Nat}
    (source : (p.prepare (fun a => f (seed a))).Solves goal time) :
    (((init.prepare (fun x => (x, startRate + rate * time x))).map
      (fun t => g t.1)).thenDo q).Solves goal
      (fun x => (cost * (startRate + rate + 1) + factor + 2) * (time x + 1)) :=
  h.solveOn (d := Domain.id A) first tail source

/-- Execute and recover the public result with one final observation. -/
theorem recover (h : Provision u seed init cost) {v : Reserve C X}
    {f : B → C} {g : Y → X} {startRate rate factor : Nat}
    {D Z : Type} {dst : Reserve D Z} {p : Kernel C D} {q : Kernel X Z}
    (first : Reserve.Maps u v f g startRate)
    (tail : Kernel.Buffered v dst p q rate factor)
    (finish : Z → D) (correct : ∀ c z, dst.fits 0 c z → finish z = c)
    {goal : A → D → Prop} {time : A → Nat}
    (source : (p.prepare (fun a => f (seed a))).Solves goal time) :
    ((((init.prepare (fun x => (x, startRate + rate * time x))).map
      (fun t => g t.1)).thenDo q).map finish).Solves goal
      (fun x => (cost * (startRate + rate + 1) + factor + 3) * (time x + 1)) :=
  h.recoverOn (d := Domain.id A) first tail finish correct source

end Provision
end Engine
