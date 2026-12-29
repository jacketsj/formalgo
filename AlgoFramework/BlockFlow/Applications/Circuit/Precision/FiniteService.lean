import BlockFlow.Applications.Circuit.Precision.FloatBackward
import BlockFlow.Applications.Circuit.Precision.FloatBackWork
import BlockFlow.Applications.Circuit.Precision.FloatRescaleCode
import BlockFlow.Applications.Circuit.Precision.FinalScale

/-! # The finite scalar circuit service

Represented leaves feed a single shared floating forward table.
The normalized reverse pass uses a signed fixed grid, then the
actual signed floating rescaling produces each ordinary partial
derivative. The scalar work records every arithmetic subcall,
including final conversion and rescaling. Indexing and table
materialization are separate responsibilities of the caller's
stored-table executor.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

open Engine.FixedGrid Gen.Curvature

variable {J : Nat}

structure FiniteResult (J : Nat) where
  cost : Words
  gradient : Vector SignedWords J
  scalarWork : Nat

def seed (b : Nat) (c : Circuit J) : Vector Parts c.size :=
  (Vector.replicate c.size (0,0)).set c.out.val (scale b,0)

def zeros (J : Nat) : Vector Parts J := Vector.replicate J (0,0)

def finishArg (b : Nat) (c : Circuit J) (v : Vector Words c.size)
    (a : Vector Parts J) (x : Fin J → Words) (j : Fin J) : RescaleInput :=
  (b,scale b,v[c.out.val],a[j.val],x j)

noncomputable def finiteService (b : Nat) (c : Circuit J)
    (literal : ℝ → Words) (x : Fin J → Words) : FiniteResult J :=
  let f := forwardCounted b literal x c.dag
  let a := normalizedWords b c f.1
  ⟨f.1[c.out.val],Vector.ofFn (fun j => rescaleWords (finishArg b c f.1 a x j)),
    f.2+backwardBill b c.dag f.1 (seed b c) (zeros J)+
      ∑ j : Fin J, rescaleWork (finishArg b c f.1 a x j)⟩

/-- The leaf representation is the only external conversion
boundary in the finite scalar service. -/
def LeafRep (b : Nat) (literal : ℝ → Words) (input : Fin J → Words) (x : Fin J → ℝ) : Prop :=
  (∀ a, 0 ≤ a → Valid b (literal a) ∧ real b (literal a) = floatingRound b a) ∧
  ∀ j, Valid b (input j) ∧ real b (input j) = floatingRound b (x j)

theorem forward_table_map (b : Nat) (literal : ℝ → Words) (input : Fin J → Words)
    (x : Fin J → ℝ) (c : Circuit J) (hl : LeafRep b literal input x) :
    (forwardCounted b literal input c.dag).1.map (real b) = forward (floatingRound b) x c.dag := by
  have h := forward_exact b literal input x c.dag hl.1 hl.2
  ext i hi
  simpa only [Vector.getElem_map] using (h.1 ⟨i,hi⟩).2

theorem normalized_coordinate (b : Nat) (literal : ℝ → Words) (input : Fin J → Words)
    (x : Fin J → ℝ) (c : Circuit J) (hl : LeafRep b literal input x) (j : Fin J) :
    Engine.FixedGrid.value (scale b) (normalizedWords b c (forwardCounted b literal input c.dag).1)[j.val] =
      (normalized c x (floatingRound b) (gridRound b) (gridRound b))[j.val] := by
  have h := forward_exact b literal input x c.dag hl.1 hl.2
  have he := normalized_words_exact b c _ x (fun i => (h.1 i).1)
    (forward_table_map b literal input x c hl)
  simpa only [Vector.getElem_map] using congrArg (fun (w : Vector ℝ J) => w[j.val]) he

/-- The actual finite result uses the same three-round final
rescaling as the signed relative-error analysis. -/
theorem finite_service_exact (b : Nat) (c : Circuit J) (literal : ℝ → Words)
    (input : Fin J → Words) (x : Fin J → ℝ) (hl : LeafRep b literal input x) :
    real b (finiteService b c literal input).cost = value c x (floatingRound b) ∧
      ∀ j : Fin J, signedReal b (finiteService b c literal input).gradient[j.val] =
        rescale b (value c x (floatingRound b))
          (normalized c x (floatingRound b) (gridRound b) (gridRound b))[j.val]
          (floatingRound b (x j)) := by
  let f := (forwardCounted b literal input c.dag).1
  let a := normalizedWords b c f
  have hf := forward_exact b literal input x c.dag hl.1 hl.2
  have hY : real b f[c.out.val] = value c x (floatingRound b) := (hf.1 c.out).2
  refine ⟨hY,?_⟩
  intro j
  have h := rescale_correct b f[c.out.val] (input j) a[j.val] (hf.1 c.out).1 (hl.2 j).1
  change signedReal b (Vector.ofFn (fun j => rescaleWords (finishArg b c f a input j)))[j.val] = _
  rw [Vector.getElem_ofFn]
  change signedReal b (rescaleWords (b,scale b,f[c.out.val],a[j.val],input j)) = _
  rw [h.1,hY,normalized_coordinate b literal input x c hl j,(hl.2 j).2]

/-- End-to-end finite value and gradient error, with final input
rounding, input-grid conversion and signed arithmetic charged. -/
theorem finite_service_error (b : Nat) (hb : 1 ≤ b) (c : Circuit J)
    (literal : ℝ → Words) (input : Fin J → Words) (x : Fin J → ℝ)
    (hl : LeafRep b literal input x) (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (Q : Nat) (hQ : 1 ≤ Q) (hdegree : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ Q)
    (hsmall : 2*((c.size : ℝ)*(2/(scale b : ℝ))*Q) ≤ 1) :
    let η := 2/(scale b : ℝ)
    let E := (c.size : ℝ)*η*Q
    let B := 2*(c.size : ℝ)*Q*(6*E+η+η)
    let M := (c.formalDegree : ℝ)+2*(c.size : ℝ)*η*Q
    |real b (finiteService b c literal input).cost-c.cost x| ≤ 3*E*c.cost x ∧
      ∀ j : Fin J, |signedReal b (finiteService b c literal input).gradient[j.val]-costGrad c.cost x j| ≤
        (4*B+3*E*Q+12*η*M+16*(7/(scale b : ℝ))*M)*c.cost x/x j := by
  let η := 2/(scale b : ℝ)
  have hη : 0 ≤ η := by dsimp [η,scale]; positivity
  have hη1 : η ≤ 1 := by
    have hh := scale_half b hb
    dsimp [η]
    nlinarith only [hh,show (2 : ℝ)/(scale b : ℝ) = 2*(1/(scale b : ℝ)) by ring]
  have hθ : 0 ≤ (7 : ℝ)/(scale b : ℝ) := by unfold scale; positivity
  have hr := floating_rounds b hb
  have hsp := grid_split b
  have htr := grid_abs b
  have hf := finite_service_exact b c literal input x hl
  refine ⟨?_,?_⟩
  · rw [hf.1]
    have he : Rel ((c.size : ℝ)*η*Q) (c.cost x) (value c x (floatingRound b)) :=
      (value_rel c x (floatingRound b) hη hr hs (fun j => (hx j).le)).mono
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hdegree c.out) (by positivity))
    exact he.abs_error (by positivity) (by linarith)
  · intro j
    have hX := hr (x j) (hx j).le
    have hZ := rescale_rounds b (value c x (floatingRound b))
      (normalized c x (floatingRound b) (gridRound b) (gridRound b))[j.val] (floatingRound b (x j))
    rw [hf.2 j]
    exact final_gradient_error c x hs hx Q hQ hdegree (floatingRound b) (gridRound b) (gridRound b)
      hη hη1 hη hη hθ hr hsp htr hsmall j _ _ hX hZ

end BlockFlow.Applications.Circuit.Precision.FloatWords
