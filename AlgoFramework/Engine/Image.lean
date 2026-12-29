import Engine.OfflineSource

/-! A batch computation over a sparse initial image, followed by a projection. -/
namespace Engine.Access.Offline
open MachineKit (Input Requests)

/-- Zero denotes an unused address or value in the sparse image. -/
structure Image where
  capacity : ℕ
  entries : Requests
  cursor : ℕ
  output : List ℕ
  present : ∀ e ∈ entries, e.1 ≠ 0 ∧ e.2 ≠ 0
  readable : ∀ i ∈ output, i ≠ 0

def load (a : Array ℕ) (entries : Requests) :=
  entries.foldl (fun a e => a.setIfInBounds e.1 e.2) a

def Image.initial (d : Image) := load (Array.replicate d.capacity 0) d.entries

@[simp] theorem load_size (a : Array ℕ) (entries : Requests) :
    (load a entries).size = a.size := by
  induction entries generalizing a with
  | nil => rfl
  | cons e es ih =>
    change (load (a.setIfInBounds e.1 e.2) es).size = a.size
    rw [ih, Array.size_setIfInBounds]

@[simp] theorem Image.initial_size (d : Image) : d.initial.size = d.capacity := by
  simp [initial]

def Image.encode (d : Image) : Input :=
  (d.capacity, d.entries ++ (d.cursor, 0) :: d.output.map (0, ·))

def Image.decode (d : Image) (ys : List ℕ) := ys.drop (d.entries.length + 1)

def Image.compute (d : Image) (f : Request) :=
  (walk f d.capacity 0 d.capacity d.cursor).run d.initial

def Image.result (d : Image) (f : Request) :=
  d.output.map (cell (d.compute f).2)

/-- The public contract ignores responses to initialization writes and the start signal. -/
def task (R : Image → List ℕ → Prop) : Formalgo.IOSpec Input (List ℕ) :=
  ⟨fun q ys => ∀ d : Image, q = d.encode → R d (d.decode ys)⟩

def spec (f : Request) := task (fun d ys => ys = d.result f)

private theorem readout (f : Request) (n : ℕ) (a : Array ℕ) (keys : List ℕ)
    (h : ∀ i ∈ keys, i ≠ 0) :
    trace (program f).request n a (keys.map (0, ·)) = keys.map (cell a) := by
  induction keys with
  | nil => rfl
  | cons i keys ih =>
    have hi := h i (by simp)
    have step : ((program f).request n 0 i).run a = (cell a i, a) := by
      by_cases hf : cell a 0 = 0 <;>
        walk_step [program, beginRequest, endRequest, hf, hi, eq_self]
    simp only [List.map_cons, trace, step]
    exact congrArg _ (ih (fun j hj => h j (by simp [hj])))

private theorem load_trace (f : Request) (n : ℕ) (a : Array ℕ) (xs rest : Requests)
    (hf : cell a 0 = 0) (h : ∀ e ∈ xs, e.1 ≠ 0 ∧ e.2 ≠ 0) :
    (trace (program f).request n a (xs ++ rest)).drop xs.length =
      trace (program f).request n (load a xs) rest ∧ cell (load a xs) 0 = 0 := by
  induction xs generalizing a with
  | nil => exact ⟨rfl, hf⟩
  | cons pair xs ih =>
    obtain ⟨i,x⟩ := pair
    obtain ⟨hi,hx⟩ := h (i,x) (by simp)
    change i ≠ 0 at hi
    change x ≠ 0 at hx
    have step : ((program f).request n i x).run a =
        (cell (a.setIfInBounds i x) x, a.setIfInBounds i x) := by
      walk_step [program, beginRequest, endRequest, hf, hi, hx]
    simp only [List.cons_append, trace, step, List.length_cons, List.drop_succ_cons]
    exact ih _ (by simp [cell_write, Ne.symm hi, hf]) (fun e he => h e (by simp [he]))

theorem decode_run (f : Request) (d : Image) :
    d.decode (run (program f).request d.encode) = d.result f := by
  obtain ⟨ready,hf⟩ := load_trace f d.capacity (Array.replicate d.capacity 0) d.entries
    ((d.cursor,0) :: d.output.map (0, ·)) (cell_empty ..) d.present
  change cell d.initial 0 = 0 at hf
  have step : ((program f).request d.capacity d.cursor 0).run d.initial =
      ((d.compute f).1, (d.compute f).2.setIfInBounds 0 1) := by
    walk_step [program, beginRequest, endRequest, hf, eq_self, Image.compute]
  unfold Image.decode run Image.encode
  rw [← List.drop_drop, ready]
  change (trace _ _ d.initial _).drop 1 = _
  simp only [trace, step, List.drop_succ_cons, List.drop_zero, readout _ _ _ _ d.readable]
  apply List.map_congr_left
  intro j hj
  simp [cell_write, d.readable j hj]

theorem correct (f : Request) : MachineKit.Refines (program f).spec (spec f) := by
  intro q ys hy d hq
  change ys = run (program f).request q at hy
  subst ys q
  exact decode_run f d

theorem verify {f : Request} {R : Image → List ℕ → Prop} (h : ∀ d, R d (d.result f)) :
    MachineKit.Refines (spec f) (task R) := by
  intro q ys hy d hd
  rw [show d.decode ys = d.result f from hy d hd]
  exact h d

end Engine.Access.Offline
