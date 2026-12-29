import BlockFlow.Impl.Fair.ResidualBoxSource

/-! # The physical residual box agrees with the rational source -/

namespace BlockFlow.Impl.Fair.ResidualBoxWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open CMGPrep.EndpointCells

variable {n m w C : ℕ} (G : Digraph n m) (S : Vector Bool n) (c f : Fin m → ℚ) (θ : ℚ)

def input (C : Nat) : Input :=
  (C,encode θ,ProgressWords.input G S,List.ofFn (encode ∘ c),List.ofFn (encode ∘ f))

theorem size_eq : size (input G S c f θ C) = m := List.length_ofFn

theorem start_eq :
    start (input G S c f θ C) = (ResidualRows.pack c f θ C,input G S c f θ C) := by
  rw [start,size_eq,ResidualRows.pack]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < m := by simpa using hj
    simp [input,read,Coordinates.read,hi',ResidualRows.row]

-- Sketch: Each paired read accesses the original capacity and flow.
-- Endpoint indices in the same row select the two cut membership bits.
theorem output_eq (hc : ∀ i, RatWidth w (c i)) (hf : ∀ i, RatWidth w (f i))
    (ht : RatWidth w θ) (hw : 1 ≤ w) (hC : 2 ^ Registers.width w 4 ≤ C) :
    output (input G S c f θ C) =
      (List.ofFn (BoxWords.edge G (model G S c f θ)),input G S c f θ C) := by
  have hrows := ResidualRows.exact_rows c f θ hc hf ht hw hC
  simp only [output,publish,prepared,start_eq,size_eq]
  refine Prod.ext ?_ rfl
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < m := by simpa using hj
    let e : Fin m := ⟨i,hi'⟩
    have hg : Coordinates.read (graphEdges G) i = ((G.tail e).val,(G.head e).val) := by
      simp [Coordinates.read,graphEdges,e,hi']
    have hr : Coordinates.read (List.ofFn (ResidualRows.answer c f θ)) i =
        ResidualRows.answer c f θ e := by
      simp [Coordinates.read,e,hi']
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    simp only [atEdge,hrows,input,ProgressWords.input,hg,hr,ProgressWords.mark]
    exact Prod.ext rfl (Prod.ext rfl (selected (c e) (f e) θ S[(G.tail e).val] S[(G.head e).val]))

theorem price (W : Nat) :
    work (input G S c f θ (2^W)) = m * (96*(W+1)+326) + 36 := by
  have hg : Guard.work (2^W,0,zero,zero) = 24*(W+1)+71 := by
    have h : (max 1 (2^W)).log2 = W := by
      rw [max_eq_right (Nat.pow_pos (by decide)),Nat.log2_two_pow]
    simp [Guard.work,Guard.cap,h]
  simp only [work,ResidualRows.work,RegisterBatch.buildWork,start,size_eq]
  change 2*(3*m+5) + (3*4+4+(4+1)+(m+1)+1+
    m*(2*4+3+4*(Guard.work (2^W,0,zero,zero)+4)+3+5)+3) = _
  rw [hg]
  ring

end BlockFlow.Impl.Fair.ResidualBoxWords
