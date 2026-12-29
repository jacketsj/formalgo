import Engine.Incremental

namespace Engine.Aggregate
variable {K R G H : Type} [DecidableEq K] [AddCommGroup G] [AddCommGroup H]

/-- An additive transformation can be applied before or after grouping.
Duplicate keys count with multiplicity. -/
theorem distribute (f : G →+ H) (entries : List (K × G)) (k : K) :
    Delta.total (entries.map fun p => (p.1, f p.2)) k =
      f (((entries.filter fun p => decide (p.1 = k)).map Prod.snd).sum) := by
  induction entries with
  | nil => simp
  | cons p entries ih =>
    by_cases eq : p.1 = k
    · simp [eq,ih]
    · simp [eq,Ne.symm eq,ih]

/-- Build an incremental view directly from the per-record source data
and additive map. The mathematical result groups before applying the map. -/
def transform (entries : R → List (K × G)) (f : R → G →+ H) : Aggregate R K H where
  contribution r k := f r ((((entries r).filter fun p => decide (p.1 = k)).map Prod.snd).sum)
  emit r := (entries r).map fun p => (p.1, f r p.2)
  local_eq r k := distribute (f r) (entries r) k

@[simp] theorem transform_length (entries : R → List (K × G)) (f : R → G →+ H)
    (r : R) : ((transform entries f).emit r).length = (entries r).length := List.length_map _

end Engine.Aggregate
