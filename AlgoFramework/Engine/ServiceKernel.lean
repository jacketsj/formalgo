import Engine.BatchKernel
import Engine.KernelMap

/-! A service initializes its private state, handles requests, then returns
only the replies. Two services may also be connected at each request. -/
namespace Engine.Kernel
variable {S T I J O M N : Type}

/-- Close the conversation over its initial private state. -/
def serve (p : Kernel (S × I) (S × O)) (start : S) : Kernel (List I) (List O) :=
  (p.batch.prepare (fun xs => (xs, start))).map Prod.fst

namespace Serves
variable {p : Kernel (S × I) (S × O)} {spec : Protocol I O M}
    {rep : S → M → Prop} {credit : S → Nat}

/-- A constant-fee service solves the protocol's entire input-output
specification, including initialization and final projection. -/
theorem serve {c : Nat} (h : p.Serves spec rep credit (fun _ => c)) {start : S}
    (initial : rep start spec.initial) :
    (p.serve start).Solves spec.accepts (fun xs => (1 + c) * xs.length + credit start + 3) := by
  intro xs
  have prepared := Meets.prepare (fun xs => (xs, start)) (h.accepts_constant initial xs)
  exact (prepared.map Prod.fst (fun _ hy => hy)).weaken (fun _ hy => hy) (by
    change 1 + ((1 + c) * xs.length + credit start + 1) + 1 ≤
      (1 + c) * xs.length + credit start + 3
    omega)

/-- A single abstract action costs one unit and needs no stored credit. -/
theorem of_action (f : S × I → S × O)
    (step : ∀ i s m, rep s m →
      ∃ n, spec.step i m (f (s, i)).2 n ∧ rep (f (s, i)).1 n) :
    (act f).Serves spec rep (fun _ => 0) (fun _ => 1) := by
  intro i s m related
  obtain ⟨n, hs, hr⟩ := step i s m related
  exact ⟨(f (s, i)).1, (f (s, i)).2, 1, n, ⟨rfl, rfl⟩, hs, hr, Nat.le_refl 1⟩

/-- For a functional protocol the local obligation is an output agreement
and the relation on the successor states. -/
theorem of_function (f : S × I → S × O) (initial : M) (g : I → M → O × M)
    (step : ∀ i s m, rep s m →
      (f (s, i)).2 = (g i m).1 ∧ rep (f (s, i)).1 (g i m).2) :
    (act f).Serves (Protocol.function initial g) rep (fun _ => 0) (fun _ => 1) := by
  apply of_action
  intro i s m related
  obtain ⟨out, next⟩ := step i s m related
  exact ⟨(g i m).2, Prod.ext out rfl, next⟩

end Serves

/-- Run the left service on its state and request, then the right service on
its state and the intermediate reply. The regrouping actions keep the two
private states in their original order. -/
def pipe (p : Kernel (S × I) (S × J)) (q : Kernel (T × J) (T × O)) :
    Kernel ((S × T) × I) ((S × T) × O) :=
  (((p.first T).prepare (fun x => ((x.1.1, x.2), x.1.2))).thenDo
    ((q.second S).prepare (fun x => (x.1.1, (x.2, x.1.2))))).map
    (fun x => ((x.1, x.2.1), x.2.2))

theorem pipe_run {p : Kernel (S × I) (S × J)} {q : Kernel (T × J) (T × O)}
    {s s' : S} {t t' : T} {i : I} {j : J} {o : O} {k l : Nat}
    (hp : p.run (s, i) (s', j) k) (hq : q.run (t, j) (t', o) l) :
    (p.pipe q).run ((s, t), i) ((s', t'), o) ((1 + k) + (1 + l) + 1) := by
  exact ⟨(s', (t', o)), (1 + k) + (1 + l), 1,
    ⟨((s', j), t), 1 + k, 1 + l,
      ⟨((s, i), t), 1, k, ⟨rfl, rfl⟩, ⟨hp, rfl⟩, rfl⟩,
      ⟨(s', (t, j)), 1, l, ⟨rfl, rfl⟩, ⟨hq, rfl⟩, rfl⟩, rfl⟩,
    ⟨rfl, rfl⟩, rfl⟩

/-- Local service certificates compose. The right service's uniform fee
pays for any intermediate reply, and three more units pay for regrouping. -/
theorem Serves.pipe {p : Kernel (S × I) (S × J)} {q : Kernel (T × J) (T × O)}
    {left : Protocol I J M} {right : Protocol J O N} {repS : S → M → Prop} {repT : T → N → Prop}
    {creditS : S → Nat} {creditT : T → Nat} {fee : I → Nat} {c : Nat}
    (hp : p.Serves left repS creditS fee) (hq : q.Serves right repT creditT (fun _ => c)) :
    (p.pipe q).Serves (left.pipe right) (fun s m => repS s.1 m.1 ∧ repT s.2 m.2)
      (fun s => creditS s.1 + creditT s.2) (fun i => fee i + c + 3) := by
  rintro i ⟨s, t⟩ ⟨m, n⟩ related
  obtain ⟨s', j, k, m', hl, hls, hlr, hlp⟩ := hp i s m related.1
  obtain ⟨t', o, l, n', hr, hrs, hrr, hrp⟩ := hq j t n related.2
  refine ⟨(s', t'), o, (1 + k) + (1 + l) + 1, (m', n'), pipe_run hl hr,
    ⟨j, hls, hrs⟩, ⟨hlr, hrr⟩, ?_⟩
  change l + creditT t' ≤ c + creditT t at hrp
  change (1 + k) + (1 + l) + 1 + (creditS s' + creditT t') ≤
    (fee i + c + 3) + (creditS s + creditT t)
  omega

end Engine.Kernel
