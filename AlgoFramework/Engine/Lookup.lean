import Engine.Answer
import Engine.Storage

namespace Engine

/-- A monotone feasibility question can be answered from the optimum alone. -/
def Answer.within {K V : Type} {R : K → V → Prop} {score : V → Nat}
    (a : Answer R score) (k : K) (limit : Nat) : Bool :=
  (a.get k).any (fun v => score v ≤ limit)

theorem Answer.within_iff {K V : Type} {R : K → V → Prop} {score : V → Nat}
    (a : Answer R score) (k : K) (limit : Nat) :
    a.within k limit = true ↔ ∃ v, R k v ∧ score v ≤ limit := by
  unfold within
  cases h : a.get k with
  | none =>
    have e := (a.absent k).mp h
    simp only [Option.any_none, Bool.false_eq_true, false_iff]
    exact fun ⟨v,hv,_⟩ => e ⟨v,hv⟩
  | some v =>
    obtain ⟨hv,least⟩ := a.found h
    simp only [Option.any_some,decide_eq_true_eq]
    exact ⟨fun le => ⟨_,hv,le⟩,fun ⟨_,hw,le⟩ => (least _ hw).trans le⟩

namespace Dictionary
variable {K V : Type} [DecidableEq K] (d : Implementation K V)

/-- Build a table once and allow proof-free reads of the stored values. -/
structure Cache (f : K → V) where
  state : d.State
  complete : ∀ k, d.lookup state k = some (f k)

variable {d} {f : K → V}
def Cache.get (t : Cache d f) (k : K) : V :=
  (d.lookup t.state k).get (by simp [t.complete])

@[simp] theorem Cache.get_eq (t : Cache d f) (k : K) : t.get k = f k := by
  simp [get,t.complete]

def tabulate (d : Implementation K V) (keys : List K) (all : ∀ k, k ∈ keys) (f : K → V) :
    Cache d f where
  state := keys.foldr (fun k s => d.update s k (f k)) d.empty
  complete k := by
    suffices h : ∀ xs : List K, k ∈ xs →
        d.lookup (xs.foldr (fun j s => d.update s j (f j)) d.empty) k = some (f k)
      from h keys (all k)
    intro xs
    induction xs with
    | nil => simp
    | cons j xs ih =>
      intro h
      by_cases e : j = k
      · simp [d.lookup_update,e]
      · simp [d.lookup_update,e,ih (by simpa [Ne.symm e] using h)]

end Dictionary
end Engine
