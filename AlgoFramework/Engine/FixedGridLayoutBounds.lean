import Engine.FixedGridFlatController
import MachineKit.RowChanges

/-!
# Relate the raw finite envelope to the actual packed layout

The layout's size cap covers both array lengths and every encoded
record word. Coordinates and caches have signed-part pairs, so
their magnitudes need at most twice an initial word bound. The
retained mutable state always has the same three array lengths,
including on malformed input.
-/

namespace Engine.FixedGrid.Storage
open MachineKit.Control

private theorem szFst {A B : Type} [Layout A] [Layout B] {m : Nat} {x : A×B}
    (h : SizeOK m x) : SizeOK m x.1 := (SizeOK.pair_iff.mp h).1

private theorem szSnd {A B : Type} [Layout A] [Layout B] {m : Nat} {x : A×B}
    (h : SizeOK m x) : SizeOK m x.2 := (SizeOK.pair_iff.mp h).2

private theorem sizeParts {m : Nat} {p : Parts} (h : SizeOK m p) :
    magnitude p ≤ 2*m := by
  have h₁ := SizeOK.nat_iff.mp (szFst h)
  have h₂ := SizeOK.nat_iff.mp (szSnd h)
  unfold magnitude
  omega

private theorem read_property {A : Type} [Inhabited A] {p : A → Prop}
    {xs : List A} (hz : p default) (hs : ∀ x ∈ xs, p x) (i : Nat) :
    p (Storage.read xs i) := by
  unfold Storage.read Coordinates.read
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi]
    exact hs _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega : xs.length ≤ i)]
    exact hz

theorem staticWithin_of_size {m : Nat} {s : Static} (h : SizeOK m s) :
    StaticWithin (2*m) s := by
  have he := Layout.RowForm.size_iff.mp (szFst (szSnd h))
  have hc := Layout.RowForm.size_iff.mp (szSnd (szSnd h))
  have hb := Layout.RowForm.size_iff.mp (szFst h)
  refine ⟨by omega,?_,?_,?_⟩
  · exact read_property (p := fun e : Entry => magnitude e.2 ≤ 2*m)
      (by change 0 ≤ 2*m; omega)
      (fun e he' => sizeParts (szSnd (he.2.2 e he')))
  · exact read_property (p := fun c : Column => magnitude c.1 ≤ 2*m ∧ c.2 ≤ 2*m)
      (by change 0 ≤ 2*m ∧ 0 ≤ 2*m; omega)
      (fun c hc' => ⟨sizeParts (szFst (hc.2.2 c hc')),
        (SizeOK.nat_iff.mp (szSnd (hc.2.2 c hc'))).le.trans (by omega)⟩)
  · intro i
    apply read_property (p := fun b : Block => magnitude b.2.2.2.1 ≤ 2*m)
      (by change 0 ≤ 2*m; omega) _ i
    exact fun b hb' => sizeParts (szFst (szSnd (szSnd (szSnd (hb.2.2 b hb')))))

theorem liveWithin_of_size {m : Nat} {s : Mutable} (h : SizeOK m s) :
    LiveWithin (2*m) (2*m) m m s := by
  have hr := Layout.RowForm.size_iff.mp (szFst (szFst h))
  have hv := Layout.RowForm.size_iff.mp (szFst (szSnd (szFst h)))
  have hL := SizeOK.nat_iff.mp (szSnd (szSnd (szFst h)))
  have hH := SizeOK.list_iff.mp (szSnd h)
  exact ⟨⟨fun r hm => sizeParts (hr.2.2 r hm),
      fun z hz => sizeParts (szFst (hv.2.2 z hz))⟩,
    fun z hz => ⟨sizeParts (szFst (szSnd (hv.2.2 z hz))),
      (SizeOK.nat_iff.mp (szSnd (szSnd (hv.2.2 z hz)))).le.trans (by omega)⟩,
    hL.le,fun w hw => (hH.2 w hw).le⟩

/-- The mutable tuple has exactly these three varying storage blocks;
its point replacements never grow or shrink them. -/
def mutableLengths (s : Mutable) : Nat × Nat × Nat :=
  (s.1.1.length,s.1.2.1.length,s.2.length)

private theorem applyPrice_lengths (a : Shape) (s : Mutable) (u : Updates.ColumnUpdate) :
    mutableLengths (applyPrice a s u)=mutableLengths s := by
  unfold mutableLengths applyPrice setColumn writeLeaf
  simp only [setColumnState_primal,setColumnState_columns,List.length_set]
  rw [Engine.NaturalMassTree.replace_length,Engine.NaturalMassTree.replace_length]

private theorem blockStart_lengths (x : BlockWrite) :
    mutableLengths (blockStart x)=mutableLengths x.2.2.2.2 := by
  unfold mutableLengths blockStart writeLeaf
  simp only [setPrimal_primal,setPrimal_columns,List.length_set]
  rw [Engine.NaturalMassTree.replace_length]

private theorem fold_price_lengths (a : Shape) (us : List Updates.ColumnUpdate) (s : Mutable) :
    mutableLengths (us.foldl (applyPrice a) s)=mutableLengths s := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldl_cons,ih,applyPrice_lengths]

theorem selectedStep_lengths (x : SelectedInput) :
    mutableLengths (selectedStep x)=mutableLengths x.2.2.2.1 := by
  unfold selectedStep
  split
  · exact applyPrice_lengths _ _ _
  · split
    · unfold blockStep applyBlock
      rw [fold_price_lengths,blockStart_lengths]
      rfl
    · rfl

theorem tick_lengths (e : TrialEnv) (s : Mutable) (x : Draw) :
    mutableLengths (tick e s x)=mutableLengths s := by
  unfold tick
  split
  · rfl
  · exact selectedStep_lengths _

def lengthsWithin (m : Nat) (s : Mutable) : Prop :=
  s.1.1.length ≤ m ∧ s.1.2.1.length ≤ m ∧ s.2.length ≤ m

theorem lengthsWithin_eq {s t : Mutable} {m : Nat}
    (h : mutableLengths s=mutableLengths t) : lengthsWithin m s ↔ lengthsWithin m t := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun z : Nat × Nat × Nat => z.2.1) h
  have h₃ := congrArg (fun z : Nat × Nat × Nat => z.2.2) h
  unfold mutableLengths at h₁ h₂ h₃
  unfold lengthsWithin
  dsimp only at h₁ h₂ h₃
  rw [h₁,h₂,h₃]

theorem lengthsWithin_of_size {m : Nat} {s : Mutable} (h : SizeOK m s) :
    lengthsWithin m s :=
  ⟨(Layout.RowForm.size_iff.mp (szFst (szFst h))).1.le,
    (Layout.RowForm.size_iff.mp (szFst (szSnd (szFst h)))).1.le,
    (SizeOK.list_iff.mp (szSnd h)).1.le⟩

private theorem parts_fit {r : Parts} {P M : Nat} (hr : magnitude r ≤ P) (hP : P < M) :
    SizeOK M r := by
  have h := part_le_magnitude r
  exact SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (h.1.trans_lt (hr.trans_lt hP)),
    SizeOK.nat_iff.mpr (h.2.trans_lt (hr.trans_lt hP))⟩

/-- Include the physical packed payload widths in the output size
bound. Five words per column state, two per primal coordinate. -/
theorem liveWithin_size {P A L H m M : Nat} {s : Mutable}
    (h : LiveWithin P A L H s) (hlen : lengthsWithin m s)
    (hp : P < M) (ha : A < M) (hl : L < M) (hh : H < M) (hm : 5*m < M) :
    SizeOK M s := by
  have h0 : m < M := by omega
  have hpr : SizeOK M s.1.1 := by
    apply Layout.RowForm.size_iff.mpr
    refine ⟨hlen.1.trans_lt h0,?_,fun r hr => parts_fit (h.coordinates.primal r hr) hp⟩
    change 2*s.1.1.length < M
    have hlen' := hlen.1
    omega
  have hco : SizeOK M s.1.2.1 := by
    apply Layout.RowForm.size_iff.mpr
    refine ⟨hlen.2.1.trans_lt h0,?_,?_⟩
    · change 5*s.1.2.1.length < M
      have hl := hlen.2.1
      omega
    · intro z hz
      have h' := h.cache z hz
      exact SizeOK.pair_iff.mpr ⟨parts_fit (h.coordinates.price z hz) hp,
        SizeOK.pair_iff.mpr ⟨parts_fit h'.1 ha,SizeOK.nat_iff.mpr (h'.2.trans_lt ha)⟩⟩
  exact SizeOK.pair_iff.mpr ⟨SizeOK.pair_iff.mpr ⟨hpr,
    SizeOK.pair_iff.mpr ⟨hco,SizeOK.nat_iff.mpr (h.norm.trans_lt hl)⟩⟩,
    SizeOK.list_iff.mpr ⟨hlen.2.2.trans_lt h0,fun w hw => (h.heap w hw).trans_lt hh⟩⟩

end Engine.FixedGrid.Storage
