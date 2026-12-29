import Engine.Tabulate
import Engine.Countdown

/-! Tabulation with an explicitly retained caller. Each local
subroutine returns the immutable input alongside its row,
so the caller arrays need no alias or implicit copy. -/
namespace Engine.OwnedTabulate

variable {X R : Type} [Inhabited R]
variable (entry : X → ℕ → R)
variable (keep : Algorithm (fun z : X × ℕ => (z,entry z.1 z.2)))

abbrev State (X R : Type) := (X × List R) × ℕ

def next (z : State X R) : State X R := ((z.1.1,z.1.2.set z.2 (entry z.1.1 z.2)),z.2+1)
def fee (z : State X R) := keep.cost (z.1.1,z.2)+2

def body : Algorithm (next entry) :=
  ((keep.first (List R)).prepare (fun z : State X R => ((z.1.1,z.2),z.1.2))).map
    (fun z => ((z.1.1.1,z.2.set z.1.1.2 z.1.2),z.1.1.2+1))

theorem body_cost (z : State X R) : (body entry keep).cost z≤fee entry keep z := by
  change 1+keep.cost (z.1.1,z.2)+1≤_
  unfold fee
  omega

def callBody := Kernel.call (next entry) (fee entry keep)
def traverseWork (len : X → ℕ) (x : X) :=
  ((List.range (len x)).map (fun i => keep.cost (x,i)+4)).sum+3

/-- Exact retained update traversal, with one abstract call per
actual index and its local charge. The call is expanded into body. -/
def traverse (len : X → ℕ) : Algorithm (fun x : X × List R =>
    (x.1,(List.range (len x.1)).foldl (fun ys i => ys.set i (entry x.1 i)) x.2)) where
  kernel := Kernel.rangeLoop (fun z => len z.1) (callBody entry keep)
  cost x := traverseWork entry keep len x.1
  correct := by
    intro x
    let I (z : State X R) : Prop := z.1.1=x.1 ∧ z.1.2=
      (List.range z.2).foldl (fun ys i => ys.set i (entry x.1 i)) x.2 ∧ z.2≤len x.1
    let credit (z : State X R) := (((List.range (len x.1)).drop z.2).map
      (fun i => keep.cost (x.1,i)+4)).sum
    have advance : ∀ z, I z → z.2<len z.1.1 → (callBody entry keep).Meets z
        (fun t => I t ∧ 1+(fee entry keep z+1)+credit t≤credit z) (fee entry keep z+1) := by
      intro z hz hg
      obtain ⟨hp,hr,hi⟩ := hz
      have hlt : z.2<len x.1 := by simpa [hp] using hg
      apply Kernel.meets_call
      constructor
      · refine ⟨hp,?_,by unfold next; dsimp only; omega⟩
        unfold next
        dsimp only
        simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,hp,hr]
      · unfold credit next fee
        dsimp only
        have hd := List.drop_eq_getElem_cons (l:=List.range (len x.1))
          (i:=z.2) (by simpa using hlt)
        simp only [List.getElem_range] at hd
        rw [hd,List.map_cons,List.sum_cons,hp]
        omega
    have done : ∀ z,I z → ¬z.2<len z.1.1 → z.1=(x.1,
        (List.range (len x.1)).foldl (fun ys i => ys.set i (entry x.1 i)) x.2) := by
      intro z hz hg
      obtain ⟨hp,hr,hi⟩ := hz
      have he : z.2=len x.1 := by rw [hp] at hg; omega
      exact Prod.ext hp (by rwa [he] at hr)
    have h := Kernel.meets_counter (g:=fun z : State X R => z.2<len z.1.1)
      (body:=callBody entry keep) (fun _=>0) I credit (fun z=>fee entry keep z+1)
      advance (x:=x) ⟨rfl,rfl,Nat.zero_le _⟩
      (P:=fun y=>y=(x.1,(List.range (len x.1)).foldl (fun ys i=>ys.set i (entry x.1 i)) x.2)) done
    simpa only [Kernel.rangeLoop,credit,List.drop_zero,traverseWork] using h

def plan (len : X → ℕ) : Algorithm (fun x : X => (x,(List.range (len x)).map (entry x))) :=
  ((Algorithm.appendRowsDefault R len).thenDo (traverse entry keep len)).congr (fun x => by
    refine Prod.ext rfl ?_
    change (List.range (len x)).foldl (fun ys i => ys.set i (entry x i))
      (List.replicate (len x) default)=(List.range (len x)).map (entry x)
    rw [Kernel.fold_range_set _ _ _ (by simp)]
    simp)

-- Sketch: Allocation precedes the actual traversal and is
-- charged exactly once, independently of all row calls.
theorem plan_cost (len : X → ℕ) (x : X) : (plan entry keep len).cost x=
    len x+1+traverseWork entry keep len x := rfl

end Engine.OwnedTabulate
