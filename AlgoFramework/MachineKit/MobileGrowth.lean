import MachineKit.MobileOutput
import MachineKit.Entry

/-! # Propagate pricing bounds through compiled regions

Once a prefix has a mobile implementation, every polynomial charge
on its result is polynomial in the original input metric. This lemma
is for the machine word cap. The actual time bound remains the sum
of the source charges at the intermediate states.
-/

namespace MachineKit.Control
open Engine Formalgo Formalgo.Lib.IR Layout

variable {A B : Type} [Layout A] [Layout B] [Formalgo.Code A Nat] [Formalgo.Code B Nat]
  [r : Loader A] {p : Kernel A B} {limit : Nat} {f : A → B} {time : A → Nat}

theorem Loader.sizeOK (x : A) : SizeOK (capacity r.reserve x) x := by
  obtain ⟨_,_,_,_,h⟩ := Loader.initialize 0 x
  simpa only [Nat.zero_add] using h.sizeOK

omit [Layout A] [Layout B] r in
theorem Growth.afterMetric (cost : B → Nat) [hg : Growth cost]
    (u : A → B) [Growth (fun x => inputMetric (u x))] :
    Growth (fun x => cost (u x)) := by
  obtain ⟨C,d,h⟩ := hg.bound
  exact Growth.of_le (g := fun x => C * (inputMetric (u x) + 2)^d) (fun x => h _)

variable [MetricBound B] [Growth time]

-- Sketch: Load the actual input, run the verified implementation, then
-- turn its live layout bound into an encoded metric bound.
theorem Mobile.metricGrowth (c : Mobile p limit)
    (h : p.Solves (fun x y => y = f x) time) :
    Growth (fun x => inputMetric (f x)) := by
  let cap := capacity (A := A) (limit + r.reserve)
  letI : Growth cap := by unfold cap capacity; infer_instance
  letI : Growth (fun x => c.range.eval (cap x) (time x)) :=
    c.range.small inferInstance inferInstance
  apply Growth.of_le (g := fun x => width (A := B) * c.range.eval (cap x) (time x))
  intro x
  obtain ⟨s,_,_,_,hs⟩ := Loader.initialize limit x
  obtain ⟨_,k,run,rfl,hk⟩ := h x
  obtain ⟨_,_,_,out,_⟩ := c.sound run hs
  exact MetricBound.bound (out.sizeOK.widen (c.range.mono le_rfl hk))

theorem Mobile.nextGrowth (c : Mobile p limit)
    (h : p.Solves (fun x y => y = f x) time) (cost : B → Nat) [Growth cost] :
    Growth (fun x => cost (f x)) := by
  letI := c.metricGrowth h
  exact Growth.afterMetric cost f

end MachineKit.Control
