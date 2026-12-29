import BlockFlow.Ipm.Nonlinear.CostTable.Layout

/-! # Inverse local indices

One traversal of the materialized rows builds a global table
of local positions. This table lets an original circuit input
index be converted to its local coordinate by a single lookup.
The table is prepared once, independently of the load values. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Engine Engine.Library BlockFlow.Gen.BinaryRounding Finset

variable {J K : Nat}

def rankEntries (L : Layout J K) : List (Fin J×Nat) :=
  (List.finRange K).flatMap fun B=>(List.finRange (width L B)).map fun l=>(slot L B l,l.val)

theorem rankEntries_length (L : Layout J K) : (rankEntries L).length=∑ B,width L B := by
  simp [rankEntries,List.length_flatMap,Buckets.sum_finRange]

/-- The entries plan traverses each original block and local
coordinate once. Charge producing indexed records and the row
control/concatenation work of the flat map. -/
def rankEntriesPlan (L : Layout J K) : Charged (List (Fin J×Nat)) :=
  let es := rankEntries L
  Charged.pay (5*es.length+3*K) es

def rankFold : List (Fin J×Nat)→Vector Nat J→Charged (Vector Nat J)
  | [],v => Charged.free v
  | e::es,v => (rankFold es v).thenDo fun w=>Charged.pay 2 (w.set e.1.val e.2)

def rankPlan (L : Layout J K) : Charged (Vector Nat J) :=
  (rankEntriesPlan L).thenDo fun es=>
    (Charged.pay J (Vector.replicate J 0)).thenDo (rankFold es)

theorem rankFold_cost (es : List (Fin J×Nat)) (v : Vector Nat J) :
    (rankFold es v).cost=2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [rankFold,ih,Nat.mul_succ]

theorem rankPlan_cost {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key) :
    (rankPlan L).cost≤8*J+3*K := by
  simp [rankPlan,rankEntriesPlan,rankFold_cost,rankEntries_length,width_sum h]
  omega

theorem mem_rankEntries (L : Layout J K) (B : Fin K) (l : Fin (width L B)) :
    (slot L B l,l.val)∈rankEntries L := by
  unfold rankEntries
  apply List.mem_flatMap.mpr
  exact ⟨B,List.mem_finRange B,List.mem_map.mpr ⟨l,List.mem_finRange l,rfl⟩⟩

-- Sketch: Row membership is determined by the global key, and
-- local indices within that row are injective. Thus every record
-- for the same coordinate has the same local rank.
theorem rankEntries_unique {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key)
    (B : Fin K) (l : Fin (width L B)) {e : Fin J×Nat} (he : e∈rankEntries L)
    (hj : e.1=slot L B l) : e.2=l.val := by
  obtain ⟨B',_,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨l',_,rfl⟩ := List.mem_map.mp hm
  have hB : B'=B := (h.belongs B' l').symm.trans ((congrArg key hj).trans (h.belongs B l))
  subst B'
  exact congrArg Fin.val (h.injective B hj)

-- Sketch: A matching record writes its rank at the selected cell;
-- any earlier record for that cell writes the same rank, while
-- records for other cells leave it unchanged.
private theorem rankFold_lookup (es : List (Fin J×Nat)) (v : Vector Nat J) (j : Fin J) (r : Nat)
    (hh : (j,r)∈es) (hu : ∀ e∈es,e.1=j→e.2=r) : vectorFn (rankFold es v).value j=r := by
  induction es with
  | nil => simp at hh
  | cons e es ih =>
    simp only [rankFold,Charged.thenDo_value,Charged.pay_value,vectorFn,Vector.getElem_set,Fin.val_inj]
    by_cases he : e.1=j
    · simp [he,hu e List.mem_cons_self he]
    · simp only [he,if_false]
      exact ih ((List.mem_cons.mp hh).resolve_left (fun h=>he (congrArg Prod.fst h).symm))
        (fun e he' => hu e (List.mem_cons_of_mem _ he'))

theorem rank_lookup {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key) (B : Fin K) (l : Fin (width L B)) :
    vectorFn (rankPlan L).value (slot L B l)=l.val := by
  unfold rankPlan
  simp only [rankEntriesPlan,Charged.thenDo_value,Charged.pay_value]
  exact rankFold_lookup _ _ _ _ (mem_rankEntries L B l) (fun _ he hj=>rankEntries_unique h B l he hj)

/-- A precomputed rank table gives the local position at every
materialized coordinate. The table is passed by value to later
queries, so no preparation is repeated during a lookup. -/
def RankRep (L : Layout J K) (ranks : Vector Nat J) : Prop :=
  ∀ B l,vectorFn ranks (slot L B l)=l.val

theorem rankPlan_rep {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key) :
    RankRep L (rankPlan L).value := rank_lookup h

/-- The inverse local coordinate of a known member, obtained by
one indexed read from the supplied rank table. -/
def localIndex {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key)
    (ranks : Vector Nat J) (hr : RankRep L ranks)
    (B : Fin K) (j : Fin J) (hj : key j=B) : Fin (width L B) :=
  ⟨vectorFn ranks j,by
    obtain ⟨l,hl⟩ := h.covers j
    rw [← hl,hr]
    simpa [hj] using l.isLt⟩

theorem localIndex_slot {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key)
    (ranks : Vector Nat J) (hr : RankRep L ranks) (B : Fin K) (l : Fin (width L B)) :
    localIndex h ranks hr B (slot L B l) (h.belongs B l)=l := Fin.ext (hr B l)

-- Sketch: Coverage supplies the unique local position of the
-- global coordinate, and the rank table identifies that position.
theorem slot_localIndex {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key)
    (ranks : Vector Nat J) (hr : RankRep L ranks) (B : Fin K) (j : Fin J) (hj : key j=B) :
    slot L B (localIndex h ranks hr B j hj)=j := by
  subst B
  obtain ⟨l,hl⟩ := h.covers j
  have he : localIndex h ranks hr (key j) j rfl=l := Fin.ext ((congrArg (vectorFn ranks) hl).symm.trans (hr (key j) l))
  rw [he,hl]

end BlockFlow.Ipm.Nonlinear.CostTable
