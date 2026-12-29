import BlockFlow.Impl.BuildDataRep

/-!
# L5: existence of the data used for the linear refinement solve

Paper §4. Singleton blocks are exactly the case in which the load
block map has an inverse. For those instances there is an input
representation, and the evaluated data builder gives a representation
of the actual numbered saddle system. The finite enumerations below
witness the contract only. Runtime construction and its cost are separate.
-/

namespace BlockFlow.Impl

open BlockFlow.Ipm.Saddle BlockFlow.Spec Finset

variable {I : BlockInstance}

/-- Availability of the method's input is equivalent to singleton load
blocks, independently of all values of the current iterate. -/
-- Sketch: Read the two inverse equations in the representation. Conversely
-- enumerate each incident edge set, group fiber, and cut without repetition.
theorem ipmIn_exists_iff (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) (α h mu : ℝ) :
    (∃ x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K, x.Rep I X y st w 𝒞 α h mu) ↔
      Function.Bijective I.block := by
  constructor
  · rintro ⟨x, _, _, _, _, _, hr, hl, _⟩
    exact ⟨Function.LeftInverse.injective (g := x.blockInv) hl,
      Function.RightInverse.surjective (g := x.blockInv) hr⟩
  · intro hb
    let b := Equiv.ofBijective I.block hb
    let x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K := {
      tail := I.G.tail
      head := I.G.head
      group := I.group
      groupSize := I.groupSize
      blockOf := I.block
      blockInv := b.symm
      inc := fun v => (univ.filter fun e => I.G.tail e = v ∨ I.G.head e = v).toList
      members := fun j => (univ.filter fun e => I.group e = j).toList
      cuts := fun k => (𝒞.get k).toList
      coeff := I.coeff
      flow := I.flowOf X
      slack := I.slackOf X
      load := I.loadOf X
      yBal := fun v => y (.inl v)
      yCap := fun e => y (.inr (.inl e))
      yLoad := fun j => y (.inr (.inr j))
      cFlow := fun e => st.c (.inl e)
      cSlack := fun e => st.c (.inr (.inl e))
      cLoad := fun j => st.c (.inr (.inr j))
      tau := st.tau
      w := w
      alpha := α
      h := h
      mu := mu
      sDemand := I.shiftedDemand
      cap := I.cap }
    refine ⟨x, rfl, rfl, rfl, rfl, rfl, b.apply_symm_apply, b.symm_apply_apply,
      ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl⟩ <;> simp [x, Finset.nodup_toList]

-- Sketch: Apply the verified exact-service postcondition at buildVal.
theorem IpmIn.Rep.buildVal_rep {X : I.Coord → ℝ} {y : I.Row → ℝ} {st : I.Stage}
    {w : Fin I.J → ℝ} {𝒞 : List (Finset (Fin (I.n + I.m)))} {h α mu : ℝ}
    {x : IpmIn ℝ I.n I.m I.J 𝒞.length I.K} (hx : x.Rep I X y st w 𝒞 α h mu)
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau) :
    (buildVal x).1.Rep (sysE I X y st w 𝒞 hyp hτ) :=
  (evalExact_of_link (buildDataM_rep I X y st w 𝒞 hyp hτ x hx)).1

-- Sketch: Take the data produced by the builder from an input witness.
theorem sysE_data_exists {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    (w : Fin I.J → ℝ) (𝒞 : List (Finset (Fin (I.n + I.m)))) {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 (fun _ => w) h α mu) (hτ : 0 ≤ st.tau)
    (hb : Function.Bijective I.block) :
    let S := sysE I X y st w 𝒞 hyp hτ
    ∃ d : SysData ℝ S.N S.p S.q, d.Rep S := by
  obtain ⟨x, hx⟩ := (ipmIn_exists_iff X y st w 𝒞 α h mu).mpr hb
  exact ⟨(buildVal x).1, hx.buildVal_rep hyp hτ⟩

end BlockFlow.Impl
