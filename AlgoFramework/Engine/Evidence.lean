import Engine.Lineage

/-! Partial maps can store certificates for a least closed set of keys.
Each stored witness must be supported by the very same table. The order
in which outstanding certificates are considered is unconstrained. -/
namespace Engine

/-- A witness for a key is either given or justified by an established
premise. A premise can have any number of consequences with different
kinds of witnesses. -/
structure Evidence (K W : Type*) where
  seeds : List (K × W)
  issue : K → List (K × W)

namespace Evidence
open PartialMap

variable {K W : Type*} (p : Evidence K W)

/-- A finite justification whose steps all pass a local witness check. -/
inductive Derivation (check : K → W → Prop) : K → Prop where
  | seed {k v} : (k, v) ∈ p.seeds → check k v → Derivation check k
  | infer {a k v} : Derivation check a → (k, v) ∈ p.issue a → check k v → Derivation check k

/-- Independent mathematical reachability, ignoring all storage. -/
def Derives := p.Derivation (fun _ _ => True)

/-- Retain only derivations whose witnesses are present in the answer. -/
def Supported (m : K → Option W) := p.Derivation (fun k v => m k = some v)

/-- Every derivable key has an answer, and every answer has a finite
derivation using only the witnesses actually stored. -/
structure Complete (m : K → Option W) : Prop where
  exactKeys : ∀ k, m k ≠ none ↔ p.Derives k
  support : ∀ k, m k ≠ none → p.Supported m k

def Preserves (P : K → Prop) : Prop :=
  (∀ x ∈ p.seeds, P x.1) ∧ ∀ k, P k → ∀ y ∈ p.issue k, P y.1

/-- A pending certificate cites an established premise or an initial rule.
Every consequence is already settled or its own certificate is pending. -/
structure Pending (m : K → Option W) (q : List (K × W)) : Prop where
  support : ∀ k, m k ≠ none → p.Supported m k
  ready : ∀ y ∈ q, y ∈ p.seeds ∨ ∃ a, m a ≠ none ∧ y ∈ p.issue a
  seeds : ∀ y ∈ p.seeds, m y.1 ≠ none ∨ y ∈ q
  issued : ∀ a, m a ≠ none → ∀ y ∈ p.issue a, m y.1 ≠ none ∨ y ∈ q

variable {p} {m n : K → Option W} {k : K} {v : W}

theorem Derivation.map {P Q : K → W → Prop} (h : p.Derivation P k)
    (keep : ∀ ⦃a w⦄, P a w → Q a w) : p.Derivation Q k := by
  induction h with
  | seed ha valid => exact .seed ha (keep valid)
  | infer _ ha valid ih => exact .infer ih ha (keep valid)

theorem Supported.mono (h : p.Supported m k) (keep : Extends m n) : p.Supported n k :=
  Derivation.map h keep

theorem Supported.derives (h : p.Supported m k) : p.Derives k :=
  Derivation.map h fun _ _ _ => trivial

@[elab_without_expected_type]
theorem Preserves.key {P : K → Prop} (h : p.Preserves P) (derived : p.Derives k) : P k := by
  induction derived with
  | seed hs _ => exact h.1 _ hs
  | infer _ he _ ih => exact h.2 _ ih _ he

namespace Pending

variable {xs ys : List (K × W)} {x : K × W}

theorem empty (p : Evidence K W) : p.Pending (fun _ => none) p.seeds where
  support _ h := (h rfl).elim
  ready _ h := .inl h
  seeds _ h := .inr h
  issued _ h := (h rfl).elim

theorem blank (p : Evidence Nat W) (n : Nat) :
    p.Pending (cells (List.replicate n none)) p.seeds := by
  rw [show cells (List.replicate n (none : Option W)) =
    fun _ => none from funext (cells_replicate_none n)]
  exact empty p

theorem head (h : p.Pending m (x :: xs)) : p.Derives x.1 := by
  rcases h.ready x List.mem_cons_self with hs | ⟨a, ha, he⟩
  · exact .seed hs trivial
  · exact .infer (h.support a ha).derives he trivial

theorem required (h : p.Pending m xs) {a : K} (live : m a ≠ none)
    (rule : (k, v) ∈ p.issue a) (missing : m k = none) : (k, v) ∈ xs :=
  (h.issued a live _ rule).resolve_left fun ne => ne missing

/-- Moving or duplicating outstanding certificates cannot invalidate
their justification or lose coverage. -/
theorem memCongr (h : p.Pending m xs) (same : ∀ y, y ∈ xs ↔ y ∈ ys) :
    p.Pending m ys where
  support := h.support
  ready y hy := h.ready y ((same y).mpr hy)
  seeds y hy := (h.seeds y hy).imp_right (same y).mp
  issued a ha y hy := (h.issued a ha y hy).imp_right (same y).mp

theorem discard (h : p.Pending m (x :: xs)) (found : m x.1 ≠ none) : p.Pending m xs := by
  have keep (y : K × W) (old : m y.1 ≠ none ∨ y ∈ x :: xs) : m y.1 ≠ none ∨ y ∈ xs := by
    rcases old with hold | hmem
    · exact .inl hold
    rcases List.mem_cons.mp hmem with rfl | hy
    · exact .inl found
    · exact .inr hy
  exact ⟨h.support, fun y hy => h.ready y (List.mem_cons_of_mem _ hy),
    fun y hy => keep _ (h.seeds y hy), fun a ha y hy => keep _ (h.issued a ha y hy)⟩

/-- One new entry, with any arrangement of the remaining certificates
and the consequences of that entry. -/
theorem insert (h : p.Pending m (x :: xs)) (put : Insert m n x.1 x.2)
    (contents : ∀ y, y ∈ ys ↔ y ∈ p.issue x.1 ∨ y ∈ xs) : p.Pending n ys := by
  have present : n x.1 ≠ none := by simp [put.after]
  have before {j} (hj : n j ≠ none) : j = x.1 ∨ m j ≠ none := by
    by_cases he : j = x.1
    · exact .inl he
    · exact .inr (by rwa [put.other _ he] at hj)
  have keep (y : K × W) (old : m y.1 ≠ none ∨ y ∈ x :: xs) : n y.1 ≠ none ∨ y ∈ ys := by
    rcases old with hold | hmem
    · exact .inl (put.kept hold)
    rcases List.mem_cons.mp hmem with rfl | hy
    · exact .inl present
    · exact .inr ((contents _).mpr (.inr hy))
  refine ⟨?_, ?_, fun y hy => keep _ (h.seeds y hy), ?_⟩
  · intro k hk
    rcases before hk with rfl | old
    · rcases h.ready x List.mem_cons_self with hs | ⟨a, ha, he⟩
      · exact .seed hs put.after
      · exact .infer ((h.support a ha).mono put.extendsMap) he put.after
    · exact (h.support k old).mono put.extendsMap
  · intro y hy
    rcases (contents _).mp hy with new | old
    · exact .inr ⟨_, present, new⟩
    rcases h.ready y (List.mem_cons_of_mem _ old) with hs | ⟨a, ha, he⟩
    · exact .inl hs
    · exact .inr ⟨a, put.kept ha, he⟩
  · intro a ha y hy
    rcases before ha with rfl | old
    · exact .inr ((contents _).mpr (.inl hy))
    · exact keep _ (h.issued a old y hy)

theorem prepend (h : p.Pending m (x :: xs)) (put : Insert m n x.1 x.2) :
    p.Pending n (p.issue x.1 ++ xs) :=
  h.insert put fun _ => List.mem_append

theorem append (h : p.Pending m (x :: xs)) (put : Insert m n x.1 x.2) :
    p.Pending n (xs ++ p.issue x.1) :=
  h.insert put fun _ => List.mem_append.trans or_comm

theorem complete (h : p.Pending m []) : p.Complete m where
  support := h.support
  exactKeys k := by
    refine ⟨fun hk => (h.support k hk).derives, ?_⟩
    intro d
    induction d with
    | seed hs _ => exact (h.seeds _ hs).resolve_right (by simp)
    | infer _ he _ ih => exact (h.issued _ ih _ he).resolve_right (by simp)

end Pending
end Evidence
end Engine
