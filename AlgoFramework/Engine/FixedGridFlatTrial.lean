import Engine.FixedGridTrial

/-!
# Flat word tape for the finite trial

Each draw pair occupies two consecutive natural words. Bind the
number of complete pairs once before entering the shared-state loop.
The loop reads two indexed words per iteration, leaving the immutable
tape in one array. The odd trailing word of malformed input is ignored.
-/

namespace Engine.FixedGrid.Storage

def packDraws (xs : List Draw) : List Nat := xs.flatMap fun x => [x.1,x.2]

def drawAt (xs : List Nat) (i : Nat) : Draw := (xs.getD (2*i) 0,xs.getD (2*i+1) 0)

@[simp] theorem packDraws_length (xs : List Draw) : (packDraws xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [packDraws,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

theorem drawAt_pack (xs : List Draw) (i : Nat) (hi : i<xs.length) :
    drawAt (packDraws xs) i=xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h := ih i (by simpa using hi)
      change drawAt ([x.1,x.2]++packDraws xs) (i+1)=_
      unfold drawAt at h ⊢
      rw [show 2*(i+1)=2+2*i by omega,show 2+2*i+1=2+(2*i+1) by omega]
      simpa only [List.getD_eq_getElem?_getD,List.singleton_append,List.cons_append,
        show 2+2*i = Nat.succ (Nat.succ (2*i)) by omega,
        show 2+(2*i+1) = Nat.succ (Nat.succ (2*i+1)) by omega,List.getElem?_cons_succ,
        List.getElem_cons_succ,List.nil_append] using h

private theorem pack_lookup (xs : List Draw) :
    (List.range xs.length).map (drawAt (packDraws xs))=xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact drawAt_pack xs i hj

abbrev FlatTrialInput := (List Nat × TrialEnv) × Mutable
abbrev FlatEnv := Nat × List Nat × TrialEnv

def flatStep (x : FlatEnv) (s : Mutable) (i : Nat) : Mutable :=
  tick x.2.2 s (drawAt x.2.1 i)

def flatFrame (x : FlatTrialInput) : FlatEnv × Mutable :=
  ((x.1.1.length/2,x.1.1,x.1.2),x.2)

def flatTrial (x : FlatTrialInput) : Mutable :=
  (List.range (x.1.1.length/2)).foldl (flatStep (x.1.1.length/2,x.1.1,x.1.2)) x.2

def flatTickPlan : Algorithm (fun z : FlatEnv × Mutable × Nat => flatStep z.1 z.2.1 z.2.2) :=
  tickPlan.prepare (fun z : FlatEnv × Mutable × Nat => (z.1.2.2,z.2.1,drawAt z.1.2.1 z.2.2))

def flatTrialPlan : Algorithm flatTrial :=
  ((Algorithm.rangeCalls (fun e : FlatEnv => e.1) flatStep flatTickPlan).map Prod.snd).prepare flatFrame

/-- The flat tape is just the ordinary draw tape in fixed-width
storage, preserving every draw pair and its order. -/
theorem flatTrial_eq (xs : List Draw) (e : TrialEnv) (s : Mutable) :
    flatTrial ((packDraws xs,e),s)=runTrial ((xs,e),s) := by
  unfold flatTrial flatStep runTrial
  dsimp only
  rw [packDraws_length,show 2*xs.length/2=xs.length by omega,← List.foldl_map,
    pack_lookup]

end Engine.FixedGrid.Storage
