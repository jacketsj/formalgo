import BlockFlow.Word.Setup
import BlockFlow.Word.Trial.Copy
import MachineKit.MobileRecode
import MachineKit.Rows

/-!
# Linear-in-length context copy for `Setup.FullCtx Store`

Builds `VerifiedRegion (fun x : Setup.FullCtx Store => (x, x))` costing
`copyStore.plan.cost x.1.1 + C * fullCtxLen x`, avoiding the `inputMetric` term
in `Setup.copyCtx_region`.

Also provides the generic O(1)-compile-time `rowListCopy` combinator for any packed
row array `List (A × B)` via `Mobile.recodeLayout` over `prodCopy natCopy natList`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.CopyFullCtx

open Engine Engine.SignedRatio MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Word BlockFlow.Word.BlockStep BlockFlow.Word.Setup
open BlockFlow.Word.Trial.HeadCopy

private noncomputable def rawRowsCopy : VerifiedRegion (fun z : ℕ × List ℕ => (z, z)) :=
  prodCopy natCopy natList

private theorem rawRowsCopy_cost (z : ℕ × List ℕ) :
    rawRowsCopy.plan.cost z = 3 * z.2.length + 7 := by
  have h := prodCopy_cost natCopy natList z
  have hn : natCopy.plan.cost z.1 = 1 := natCopy_cost z.1
  have hl : natList.plan.cost z.2 = 3 * z.2.length + 4 := rfl
  change (prodCopy natCopy natList).plan.cost z = _
  omega

/-- Generic linear-in-length copy region for any packed row array `List (A × B)` with
flat rows, reusing `rawRowsCopy` via `Mobile.recodeLayout` (zero compiler quotation). -/
noncomputable def rowListCopy (A B : Type)
    [Layout (A × B)] [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Layout.Flat (A × B)] :
    VerifiedRegion (fun l : List (A × B) => (l, l)) :=
  let k : Kernel (List (A × B)) (List (A × B) × List (A × B)) :=
    ⟨fun l out steps => out = (l, l) ∧ rawRowsCopy.plan.kernel.run (rows l) (rows l, rows l) steps⟩
  let w (l : List (A × B)) : ℕ := 3 * (Layout.width (A := A × B) * l.length) + 7
  let hw (l : List (A × B)) : rawRowsCopy.plan.cost (rows l) = w l := by
    rw [rawRowsCopy_cost, length_payload]
  let hsol : k.Solves (fun l out => out = (l, l)) w := fun l => by
    obtain ⟨y, s, hrun, hy, hs⟩ := rawRowsCopy.plan.correct (rows l)
    rw [hy] at hrun
    exact ⟨(l, l), s, ⟨rfl, hrun⟩, rfl, hw l ▸ hs⟩
  let hrec : Kernel.Recode (rows (A := A × B))
      (fun p : List (A × B) × List (A × B) => (rows p.1, rows p.2))
      k rawRowsCopy.plan.kernel :=
    ⟨fun h => by obtain ⟨rfl, hrun⟩ := h; exact hrun⟩
  let hgrowth : Growth w := by unfold w; infer_instance
  ⟨⟨k, w, hsol⟩, hgrowth, rawRowsCopy.limit,
    rawRowsCopy.code.recodeLayout hrec ⟨fun _ => rfl, fun _ => rfl⟩
      ⟨fun _ => rfl, fun _ => rfl⟩⟩

theorem rowListCopy_cost (A B : Type)
    [Layout (A × B)] [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] [Layout.Flat (A × B)]
    (l : List (A × B)) :
    (rowListCopy A B).plan.cost l = 3 * (Layout.width (A := A × B) * l.length) + 7 := rfl

private noncomputable def blockHeadList : VerifiedRegion (fun l : List BlockHead => (l, l)) :=
  rowListCopy ℕ (ℕ × ℕ × ℕ)

private noncomputable def ctxMemberList : VerifiedRegion (fun l : List CtxMember => (l, l)) :=
  rowListCopy ℕ (Ratio × Ratio × Ratio × Ratio)

noncomputable def pair2 : VerifiedRegion (fun x : ℕ × ℕ => (x, x)) :=
  prodCopy natCopy natCopy

noncomputable def triple3 : VerifiedRegion (fun x : ℕ × ℕ × ℕ => (x, x)) :=
  prodCopy natCopy pair2

noncomputable def ratioCopy : VerifiedRegion (fun x : Ratio => (x, x)) :=
  prodCopy pair2 natCopy

private noncomputable def ratio3Copy : VerifiedRegion (fun x : Ratio × Ratio × Ratio => (x, x)) :=
  prodCopy ratioCopy (prodCopy ratioCopy ratioCopy)

private noncomputable def ctxScalarsCopy : VerifiedRegion (fun x : CtxScalars => (x, x)) :=
  prodCopy triple3 (prodCopy triple3 (prodCopy pair2 (prodCopy ratio3Copy ratio3Copy)))

private noncomputable def resWordsCopy : VerifiedRegion (fun x : Setup.ResWords => (x, x)) :=
  prodCopy triple3 (prodCopy triple3 triple3)

private noncomputable def blockDataCopy : VerifiedRegion (fun x : BlockData => (x, x)) :=
  prodCopy ctxScalarsCopy (prodCopy blockHeadList (prodCopy natList ctxMemberList))

/-- Compiled linear-in-length copy region for `Setup.FullCtx Store`. -/
noncomputable def copyFullCtxRegion {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [Layout.MetricBound Store]
    (copyStore : VerifiedRegion (fun s : Store => (s, s))) :
    VerifiedRegion (fun x : Setup.FullCtx Store => (x, x)) :=
  prodCopy (prodCopy copyStore blockDataCopy) resWordsCopy

theorem copyFullCtxRegion_cost {Store : Type}
    [Layout Store] [Formalgo.Code Store ℕ]
    [Loader Store] [Layout.MetricBound Store]
    (copyStore : VerifiedRegion (fun s : Store => (s, s)))
    (x : Setup.FullCtx Store) :
    (copyFullCtxRegion copyStore).plan.cost x ≤
      copyStore.plan.cost x.1.1 +
        200 * (x.1.2.2.1.length + x.1.2.2.2.1.length + x.1.2.2.2.2.length + 1) := by
  have hn : ∀ n, natCopy.plan.cost n = 1 := natCopy_cost
  have h1 : ∀ l, natList.plan.cost l = 3 * l.length + 4 := fun _ => rfl
  have h2 : ∀ l, blockHeadList.plan.cost l =
      3 * (Layout.width (A := BlockHead) * l.length) + 7 := fun _ => rfl
  have h3 : ∀ l, ctxMemberList.plan.cost l =
      3 * (Layout.width (A := CtxMember) * l.length) + 7 := fun _ => rfl
  have hw2 : Layout.width (A := BlockHead) = 4 := rfl
  have hw3 : Layout.width (A := CtxMember) = 13 := rfl
  simp only [copyFullCtxRegion, blockDataCopy, ctxScalarsCopy, resWordsCopy, ratio3Copy, ratioCopy,
    triple3, pair2, prodCopy_cost, hn, h1, h2, h3, hw2, hw3]
  omega

end BlockFlow.Word.Program.RefineRegion.CopyFullCtx
