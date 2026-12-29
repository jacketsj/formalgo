import Engine.WordMetric
import Engine.Algorithm
import MachineKit.Growth

/-! Exact primitive code metric without first serializing a
new flat code array. Fixed-size rows have their word count
and maximum computed by local arithmetic. An actual list
fold visits every stored row once, and record products combine
the independent scans. All original arrays remain retained. -/

namespace Engine.RawMetricPlan
open Formalgo Formalgo.Lib.IR MachineKit.Control

abbrev Stats := ℕ × ℕ
def merge (a b : Stats) : Stats := (a.1+b.1,max a.2 b.2)
def codeStats (xs : List ℕ) : Stats := (xs.length,xs.foldr max 0)

-- Sketch: Concatenation adds lengths and takes the larger maximum.
theorem codeStats_append (xs ys : List ℕ) :
    codeStats (xs++ys)=merge (codeStats xs) (codeStats ys) := by
  apply Prod.ext
  · simp [codeStats,merge]
  · unfold codeStats merge
    change (xs++ys).foldr max 0=max (xs.foldr max 0) (ys.foldr max 0)
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.cons_append,List.foldr_cons,ih,max_assoc]

class Row (A : Type) [Code A ℕ] where
  stats : A → Stats
  exactStats : ∀ x, stats x=codeStats (Code.encode (Value:=ℕ) x)

instance : Row ℕ where
  stats x := (1,x)
  exactStats x := by change (1,x)=(1,max x 0); simp
instance {A B : Type} [Code A ℕ] [Code B ℕ] [ha : Row A] [hb : Row B] : Row (A × B) where
  stats x := merge (ha.stats x.1) (hb.stats x.2)
  exactStats x := by
    rw [ha.exactStats,hb.exactStats,←codeStats_append]
    rfl

def rowStats {A : Type} [Code A ℕ] [h : Row A] (x : A) := h.stats x
def listStats {A : Type} [Code A ℕ] [Row A] (xs : List A) :=
  xs.foldl (fun z a => merge z (rowStats a)) (1,xs.length)

-- Sketch: Induct over the actual row enumeration, adding its
-- fixed local code contribution to the current accumulated result.
theorem listStats_exact {A : Type} [Code A ℕ] [h : Row A] (xs : List A) :
    listStats xs=codeStats (Code.encode (Value:=ℕ) xs) := by
  have aux (ys : List A) (z : Stats) :
      ys.foldl (fun z a => merge z (rowStats a)) z=
        merge z (codeStats (ys.flatMap (Code.encode (Value:=ℕ)))) := by
    induction ys generalizing z with
    | nil => simp [merge,codeStats]
    | cons a ys ih =>
      rw [List.foldl_cons,ih,List.flatMap_cons,codeStats_append]
      rw [show rowStats a=codeStats (Code.encode (Value:=ℕ) a) from h.exactStats a]
      rcases z with ⟨u,v⟩
      simp [merge,Nat.add_assoc,max_assoc]
  unfold listStats
  rw [aux]
  rw [show (1,xs.length)=codeStats [xs.length] by simp [codeStats]]
  rw [←codeStats_append]
  rfl

class Measure (A : Type) [Code A ℕ] where
  stats : A → Stats
  plan : Algorithm (fun x => (x,stats x))
  exactStats : ∀ x, stats x=codeStats (Code.encode (Value:=ℕ) x)

instance : Measure ℕ where
  stats := rowStats
  plan := Algorithm.act _
  exactStats := Row.exactStats
instance {A : Type} [Code A ℕ] [Row A] : Measure (List A) where
  stats := listStats
  plan :=
    let p : Algorithm (fun z : List A × Stats =>
      (z.1,z.1.foldl (fun z a => merge z (rowStats a)) z.2)) :=
      ⟨Kernel.fold _, (fun z => z.1.length+1),
        (Kernel.fold_correct _).refine (fun _ _ h => Prod.ext h.1 h.2)⟩
    p.prepare (fun xs : List A => (xs,1,xs.length))
  exactStats := listStats_exact
instance {A B : Type} [Code A ℕ] [Code B ℕ] [ha : Measure A] [hb : Measure B] : Measure (A × B) where
  stats x := merge (ha.stats x.1) (hb.stats x.2)
  plan := (((ha.plan.first B).thenDo (hb.plan.second (A × Stats))).map
    (fun z => ((z.1.1,z.2.1),merge z.1.2 z.2.2)))
  exactStats x := by
    rw [ha.exactStats,hb.exactStats,←codeStats_append]
    rfl

def measure {A : Type} [Code A ℕ] [h : Measure A] (x : A) := h.stats x
def plan (A : Type) [Code A ℕ] [h : Measure A] := h.plan
def work {A : Type} [Code A ℕ] [Measure A] (x : A) := (plan A).cost x

-- Sketch: The original metric uses code length as its initial
-- maximum, equivalent to taking that maximum after the scan.
theorem metric_eq {A : Type} [Code A ℕ] [h : Measure A] (x : A) :
    max (measure x).1 (measure x).2=inputMetric x := by
  rw [show measure x=codeStats (Code.encode (Value:=ℕ) x) from h.exactStats x]
  unfold codeStats inputMetric
  let ws := Code.encode (Value:=ℕ) x
  change max ws.length (ws.foldr max 0)=ws.foldr max ws.length
  have aux (xs : List ℕ) (a : ℕ) : max a (xs.foldr max 0)=xs.foldr max a := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      rw [List.foldr_cons,List.foldr_cons,←ih]
      ac_rfl
  exact aux ws ws.length

@[simp] theorem work_nat (x : ℕ) : work x=1 := rfl
@[simp] theorem work_list {A : Type} [Code A ℕ] [Row A] (xs : List A) :
    work xs=xs.length+2 := by change 1+(xs.length+1)=_; omega
@[simp] theorem work_prod {A B : Type} [Code A ℕ] [Code B ℕ] [Measure A] [Measure B]
    (x : A × B) : work x=work x.1+work x.2+1 := rfl

instance : Growth (work (A:=ℕ)) := by change Growth (fun _ : ℕ => 1); infer_instance
instance {A : Type} [Code A ℕ] [Row A] : Growth (work (A:=List A)) := by
  exact Growth.of_le (g:=fun xs : List A => xs.length+2) (fun x => (work_list x).le)
instance {A B : Type} [Code A ℕ] [Code B ℕ] [Measure A] [Measure B]
    [Growth (work (A:=A))] [Growth (work (A:=B))] : Growth (work (A:=A×B)) := by
  letI := Growth.fst (B:=B) (work (A:=A))
  letI := Growth.snd (A:=A) (work (A:=B))
  change Growth (fun x : A×B => work x.1+work x.2+1)
  infer_instance

end Engine.RawMetricPlan
