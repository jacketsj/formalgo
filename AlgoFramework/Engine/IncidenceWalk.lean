import Engine.IncidencePairing

/-! Directed traversal of signed edge quantities and changes within intervals. -/
namespace Engine.Incidence

variable {V E : Type*} (g : Incidence V E)

/-- A direction consists of an edge identifier and a flag indicating forward traversal. -/
abbrev Direction (E : Type*) := E × Bool

def tail (a : Direction E) : V := if a.2 then g.src a.1 else g.dst a.1

def head (a : Direction E) : V := if a.2 then g.dst a.1 else g.src a.1

def flip (a : Direction E) : Direction E := (a.1, !a.2)

@[simp] theorem flip_flip (a : Direction E) : flip (flip a) = a := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl

@[simp] theorem tail_flip (a : Direction E) : g.tail (flip a) = g.head a := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl

@[simp] theorem head_flip (a : Direction E) : g.head (flip a) = g.tail a := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl

/-- Available change in the chosen direction within the interval from zero to capacity. -/
def slack (cap x : E → Nat) (a : Direction E) : Nat :=
  if a.2 then cap a.1 - x a.1 else x a.1

section Change
variable [DecidableEq E]

/-- Change just one coordinate by the given amount in the indicated direction. -/
def move (x : E → Nat) (a : Direction E) (d : Nat) : E → Nat :=
  Function.update x a.1 (if a.2 then x a.1 + d else x a.1 - d)

@[simp] theorem move_self (x : E → Nat) (a : Direction E) (d : Nat) :
    move x a d a.1 = (if a.2 then x a.1 + d else x a.1 - d) := by
  simp [move]

theorem move_other (x : E → Nat) (a : Direction E) (d : Nat) (e : E)
    (h : e ≠ a.1) : move x a d e = x e := by
  simp [move, h]

theorem move_le (cap x : E → Nat) (a : Direction E) (d : Nat)
    (hx : ∀ e, x e ≤ cap e) (hd : d ≤ slack cap x a) :
    ∀ e, move x a d e ≤ cap e := by
  intro e
  by_cases he : e = a.1
  · subst e
    have h := hx a.1
    rcases a with ⟨e, b⟩
    cases b <;> simp [slack, move] at * <;> omega
  · rw [move_other x a d e he]
    exact hx e

theorem slack_move_other (cap x : E → Nat) (a b : Direction E) (d : Nat)
    (h : b.1 ≠ a.1) : slack cap (move x a d) b = slack cap x b := by
  simp only [slack, move_other x a d b.1 h]

theorem slack_move (cap x : E → Nat) (a : Direction E) (d : Nat) :
    slack cap (move x a d) a = slack cap x a - d := by
  rcases a with ⟨e, b⟩
  cases b <;> simp [slack, move]
  omega

theorem slack_move_flip (cap x : E → Nat) (a : Direction E) (d : Nat)
    (hx : x a.1 ≤ cap a.1) (hd : d ≤ slack cap x a) :
    slack cap (move x a d) (flip a) = slack cap x (flip a) + d := by
  rcases a with ⟨e, b⟩
  cases b <;> simp [slack, flip, move] at *
  omega

variable [DecidableEq V] [Fintype E]

/-- A feasible single change transfers its amount from the tail to the head. -/
theorem net_move (cap x : E → Nat) (a : Direction E) (d : Nat)
    (hd : d ≤ slack cap x a) (i : V) :
    g.net (fun e => (move x a d e : Int)) i =
      g.net (fun e => (x e : Int)) i + transfer (g.tail a) (g.head a) (d : Int) i := by
  rcases a with ⟨e, b⟩
  have h : (fun j => (move x (e, b) d j : Int)) =
      Function.update (fun j => (x j : Int)) e
        (if b then (x e : Int) + d else (x e : Int) - d) := by
    funext j
    by_cases hj : j = e
    · subst j
      cases b
      · simp [slack] at hd
        simp [move, Int.ofNat_sub hd]
      · simp [move]
    · rw [move_other x (e, b) d j hj]
      simp [hj]
  rw [h, g.net_update]
  cases b <;> simp [tail, head, transfer]
  split <;> split <;> omega

end Change

/-- A list of directed steps whose consecutive endpoints agree. -/
inductive Walk : V → List (Direction E) → V → Prop
  | nil (u : V) : Walk u [] u
  | cons (a : Direction E) {p : List (Direction E)} {v : V} :
      Walk (g.head a) p v → Walk (g.tail a) (a :: p) v

section WalkChange
variable [DecidableEq E]

/-- Apply the same signed amount along each step of a walk. -/
def moveWalk (x : E → Nat) (p : List (Direction E)) (d : Nat) : E → Nat :=
  p.foldl (fun y a => move y a d) x

@[simp] theorem moveWalk_nil (x : E → Nat) (d : Nat) : moveWalk x [] d = x := rfl

@[simp] theorem moveWalk_cons (x : E → Nat) (a : Direction E)
    (p : List (Direction E)) (d : Nat) :
    moveWalk x (a :: p) d = moveWalk (move x a d) p d := rfl

theorem moveWalk_other (x : E → Nat) (p : List (Direction E)) (d : Nat) (e : E)
    (h : e ∉ p.map Prod.fst) : moveWalk x p d e = x e := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [moveWalk_cons, ih _ h.2, move_other x a d e h.1]

theorem moveWalk_le (cap x : E → Nat) (p : List (Direction E)) (d : Nat)
    (hx : ∀ e, x e ≤ cap e) (hn : (p.map Prod.fst).Nodup)
    (hd : ∀ a ∈ p, d ≤ slack cap x a) : ∀ e, moveWalk x p d e ≤ cap e := by
  induction p generalizing x with
  | nil => exact hx
  | cons a p ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [moveWalk_cons]
    apply ih _ (move_le cap x a d hx (hd a (by simp))) hn.2
    intro b hb
    have hne : b.1 ≠ a.1 := by
      intro h
      exact hn.1 (h ▸ List.mem_map_of_mem hb)
    rw [slack_move_other cap x a b d hne]
    exact hd b (by simp [hb])

/-- In a walk with distinct edge identifiers, each used coordinate changes exactly once. -/
theorem moveWalk_at (x : E → Nat) (p : List (Direction E)) (d : Nat)
    (hn : (p.map Prod.fst).Nodup) (a : Direction E) (ha : a ∈ p) :
    moveWalk x p d a.1 = move x a d a.1 := by
  induction p generalizing x with
  | nil => simp at ha
  | cons b p ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [moveWalk_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact moveWalk_other (move x a d) p d a.1 hn.1
    · have hne : a.1 ≠ b.1 := by
        intro h
        exact hn.1 (h ▸ List.mem_map_of_mem ha)
      rw [ih (move x b d) hn.2 ha, move_self, move_self, move_other x b d a.1 hne]

theorem slack_moveWalk (cap x : E → Nat) (p : List (Direction E)) (d : Nat)
    (hn : (p.map Prod.fst).Nodup) (a : Direction E) (ha : a ∈ p) :
    slack cap (moveWalk x p d) a = slack cap x a - d := by
  rw [← slack_move cap x a d]
  simp only [slack, moveWalk_at x p d hn a ha]

theorem slack_moveWalk_flip (cap x : E → Nat) (p : List (Direction E)) (d : Nat)
    (hn : (p.map Prod.fst).Nodup) (a : Direction E) (ha : a ∈ p)
    (hx : x a.1 ≤ cap a.1) (hd : d ≤ slack cap x a) :
    slack cap (moveWalk x p d) (flip a) = slack cap x (flip a) + d := by
  rw [← slack_move_flip cap x a d hx hd]
  simp only [slack, flip, moveWalk_at x p d hn a ha]

theorem slack_moveWalk_other (cap x : E → Nat) (p : List (Direction E)) (d : Nat)
    (a : Direction E) (ha : a.1 ∉ p.map Prod.fst) :
    slack cap (moveWalk x p d) a = slack cap x a := by
  simp only [slack, moveWalk_other x p d a.1 ha]

variable [DecidableEq V] [Fintype E]

/-- Local transfers telescope along a walk whose identifiers are distinct.
The available amount is checked against the original coordinates. -/
theorem Walk.net_moveWalk {u v : V} {p : List (Direction E)}
    (hw : g.Walk u p v) (cap x : E → Nat) (d : Nat)
    (hn : (p.map Prod.fst).Nodup)
    (hd : ∀ a ∈ p, d ≤ slack cap x a) (i : V) :
    g.net (fun e => (moveWalk x p d e : Int)) i =
      g.net (fun e => (x e : Int)) i + transfer u v (d : Int) i := by
  induction hw generalizing x with
  | nil => simp
  | cons a hw ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rw [moveWalk_cons, ih (move x a d) hn.2, g.net_move cap x a d (hd a (by simp)),
      add_assoc, transfer_trans]
    intro b hb
    have hne : b.1 ≠ a.1 := by
      intro h
      exact hn.1 (h ▸ List.mem_map_of_mem hb)
    rw [slack_move_other cap x a b d hne]
    exact hd b (by simp [hb])

end WalkChange

/-- A potential increasing by at most one on each step increases by at most the walk length. -/
theorem Walk.potential_le {u v : V} {p : List (Direction E)}
    (hw : g.Walk u p v) (f : V → Nat)
    (hf : ∀ a ∈ p, f (g.head a) ≤ f (g.tail a) + 1) :
    f v ≤ f u + p.length := by
  induction hw with
  | nil => simp
  | cons a hw ih =>
    have hstep := hf a (by simp)
    have hrest := ih (fun b hb => hf b (by simp [hb]))
    simp only [List.length_cons]
    omega

/-- When the length bound is sharp, every step increases the potential by one. -/
theorem Walk.potential_eq {u v : V} {p : List (Direction E)}
    (hw : g.Walk u p v) (f : V → Nat)
    (hf : ∀ a ∈ p, f (g.head a) ≤ f (g.tail a) + 1)
    (he : f v = f u + p.length) :
    ∀ a ∈ p, f (g.head a) = f (g.tail a) + 1 := by
  induction hw with
  | nil => simp
  | @cons a p v hw ih =>
    have hstep := hf a (by simp)
    have htail : ∀ b ∈ p, f (g.head b) ≤ f (g.tail b) + 1 :=
      fun b hb => hf b (by simp [hb])
    have hrest := Walk.potential_le g hw f htail
    simp only [List.length_cons] at he
    have hstep' : f (g.head a) = f (g.tail a) + 1 := by omega
    have hrest' : f v = f (g.head a) + p.length := by omega
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hstep'
    · exact ih htail hrest' b hb

end Engine.Incidence

