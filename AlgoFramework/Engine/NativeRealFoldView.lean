import Engine.NativeRealFoldRoundTrip
import Engine.DomainStages

/-! Source presentations for the native real indexed machine. Arithmetic
rows, parameters and the initial accumulator are direct field selections
supplied by the reifier. The original semantic input is represented by a
checked domain into structural real-tape codes and retained verbatim as an
extra suffix. No original fields are discarded. -/

namespace Engine.NativeReal.FoldLayout
open Formalgo

variable (l : FoldLayout) {A P : Type} [Formalgo.Code P ℝ]

/-- Append the original represented source data to the arithmetic view. -/
noncomputable def retain (d : Domain A P) (view : A → l.Input) (x : A) : l.Input :=
  { view x with retained := Formalgo.Code.encode (d.encode x) }

/-- The source code is injective whenever its structural representation
can be decoded. The original input is recovered from its retained words. -/
@[implicit_reducible] noncomputable def sourceCoding (d : Domain A P)
    (view : A → l.Input) : Formalgo.Code A ℝ where
  encode x := l.words (l.retain d view x)
  decode stream :=
    let (y, tail) := l.coding.decode stream
    (d.decode (Formalgo.Code.decode (prepend y.retained (fun _ => 0))).1, tail)

theorem source_roundTrip [RoundTrip P] (d : Domain A P) (view : A → l.Input) :
    letI := l.sourceCoding d view
    RoundTrip A := by
  letI := l.sourceCoding d view
  constructor
  intro x tail
  change (l.sourceCoding d view).decode (prepend (l.words (l.retain d view x)) tail) = _
  let stream := prepend (l.words (l.retain d view x)) tail
  change (d.decode (Formalgo.Code.decode
    (prepend (l.coding.decode stream).1.retained (fun _ => 0))).1,
      (l.coding.decode stream).2) = _
  have hdec : l.coding.decode stream = (l.retain d view x, tail) :=
    l.coding_roundTrip _ _
  rw [hdec]
  change (d.decode (Formalgo.Code.decode
    (prepend (Formalgo.Code.encode (d.encode x)) (fun _ => 0))).1, tail) = (x, tail)
  rw [RoundTrip.decode_prepend, d.left]

/-- The retained representation has a linear overhead over the actual rows
and index list. In particular, the extra payload has exactly the length of
the original structural encoding. -/
theorem source_length (d : Domain A P) (view : A → l.Input) (x : A) :
    ((l.sourceCoding d view).encode x).length =
      l.base + (view x).n * l.width + (view x).order.length +
        (Formalgo.Code.encode (Value := ℝ) (d.encode x)).length := by
  change (l.words (l.retain d view x)).length = _
  rw [l.words_length]
  rfl

noncomputable def sourceWork (e : Expr) (d : Domain A P) (view : A → l.Input) (x : A) : Nat :=
  l.work e (view x) + ((l.sourceCoding d view).encode x).length

/-- A source function coincides with the native real fold on the generated
view. The equality checks the entire original function and is proved by
the compiler; the mathematical correctness certificate is kept separate. -/
theorem source_solvable (e : Expr) (hread : e.maxRead ≤ l.args)
    (hscratch : e.scratchWords ≤ l.scratchWords) (d : Domain A P) (view : A → l.Input)
    (_ : RoundTrip P) (source : A → ℝ) (agree : ∀ x, l.evaluate e (view x) = source x)
    (post : A → ℝ → Prop) (correct : ∀ x, post x (source x)) :
    letI := l.sourceCoding d view
    sem.SolvableWithin ⟨post⟩ (l.sourceWork e d view) := by
  letI := l.sourceCoding d view
  apply CodeFragment.solvableWithin (l.foldCode e) sem .halt (fun _ => rfl)
  intro x
  obtain ⟨u, hu, hout⟩ := l.fold_run e hread hscratch (l.retain d view x)
  refine ⟨u, l.work e (view x) - 1, hu, ?_, ?_⟩
  · change post x (l.tapeCoding.decode u)
    rw [hout, show l.evaluate e (l.retain d view x) = l.evaluate e (view x) from rfl, agree]
    exact correct x
  · unfold sourceWork work
    omega

end Engine.NativeReal.FoldLayout
