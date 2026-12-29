# Mathematical contracts for binary trees

Use `import Engine.Basic`, `open Engine` and `open Engine.Tree`.
[DEVICE.md](DEVICE.md) gives the recursion, call and service rules.
The facts below concern arbitrary labels and relations. They do not
choose a data structure, an update order or a search algorithm.

## Represent a mathematical set

For a label type α, choose two relations `L R : α → α → Prop`.
At `.node a l r`, all labels b on the left must satisfy `L a b`
and all on the right `R a b`. Each may be a conjunction.

* `contents t : Set α` has membership by equality with a node label.
  `simp` knows the empty and node cases.
* `All P t` means `∀ x ∈ contents t, P x`. Use `h.mono (fun x hx => ...)`.
* `Valid L R t` checks all nodes. `valid_nil L R` handles `.nil`.
  For a node, `hv.left` and `hv.right` give validity of the children.
  `hv.all_left` and `hv.all_right` give the bounds above.
  Build a node via `valid_node.mpr ⟨hl, hr, allL, allR⟩`.
* `Model L R t S` has fields `.valid` and `.eq : contents t = S`.
  From validity, `hv.model` takes S to be `contents t`. An existing
  model `m` can be retargeted by `m.cast (show S = T from ...)`.
  `Model.nil L R` gives the empty set and `Model.one L R a`
  gives the singleton with root a.
* For a bound on a label projection `f`, use
  `have all := hv.lower f root (fun b h => ...) (fun b h => ...)`.
  Given `root : c ≤ f a`, both implications prove `f a ≤ f b`
  from the child relations. The result is `All (fun b => c ≤ f b) (.node a l r)`.
  There is a symmetric `hv.upper`. Use `all b hb` for one member or
  `exact other.combine all (fun b p q => ...)` for two bounds at once.
* To prove `All P (.node a l r)` from validity hv, use
  `refine hv.all_of_root ?_ ?_ ?_` with **all three holes** so Lean
  can infer the predicate from the goal. Prove P at a and show
  `∀ b, L a b → P b` and `∀ b, R a b → P b`. For a projection that
  increases on both sides this is reflexivity and two projections.
* `Across D s t` means `∀ x ∈ contents s, ∀ y ∈ contents t, D x y`.
  With s a node, `h.root_left` gives `All (D a) t`.
  `h.left_left` and `h.left_right` restrict s to each child.
  With t a node, `h.root_right` gives `All (fun x => D x a) s`,
  and `h.right_left`, `h.right_right` restrict t.

## Divide the contents between two outputs

For a paired result z use `Partition L R P source z`. This gives
`h.first` and `h.second`, selections by P and its negation. Each
includes validity, exact contents and a height bound. The following
rules prove both selections together.

* `Partition.nil L R P` handles the pair of empty outputs.
* If the source is a node with value a, its left child l and its
  right child r, take `hv` to be validity of the whole source.
  When P a holds, `h.keep_left hv ha left` extends a partition h
  of r by attaching a and l to its first output. Supply
  `ha : P a` and `left : ∀ y, L a y → P y`.
* When P a fails, `h.keep_right hv ha right` extends a partition h
  of l by attaching a and r to its second output. Supply
  `ha : ¬ P a` and `right : ∀ y, R a y → ¬ P y`.
* `h.across (fun x y hp hn => ...)` proves a relation across the
  outputs given P x and ¬ P y. Use `refine h.across ?_` to let
  the goal determine the relation. Use `h.heights` for the maximum of
  the two heights bounded by the source height.

Keep the result z as one variable in a call proof. With
`intro z hz`, both `hz.first.height` and `hz.second.height` use the
same projections as the calling code. To name the two results
individually use a curried postcondition and `bindParts` in
[the procedure guide](DEVICE.md).

## Combine several changes to one abstract set

Keep predicates separate from set membership for the whole composition.
In particular, `omega` can prove an equivalence of arithmetic predicates.
It cannot distribute a membership condition over a disjunction.
Use the following rules when several calls select parts of one source, merge
them in any order, and possibly add fresh data. Let `source : Model L R s S`.

* `sel.slice source` for `sel : Selection L R P s t` describes t
  as the part of S satisfying P, with no additions. Combine successive
  selections with `(first.trans second).slice source`.
* For `u : UnionModel L R a b c`, `u.combine left right` combines
  slices from S, taking the disjunction of their filters. Use
  `u.addRight left m` or `u.addLeft m right` to add an arbitrary
  model m to a slice. A singleton model is `Model.one L R a`.
* With the resulting slice h, for a goal
  `Model L R c {x ∈ S | Q x}` use `apply h.filter`. For
  `Model L R c (insert a {x ∈ S | Q x})` use `apply h.insert`.
  For a union with an arbitrary additional set use `apply h.union`.
  The remaining goal is the equivalence of **predicates alone**.
  For inequalities, `intro x; omega` is often enough. No membership
  in S appears. When necessary, expose the goal's set expression
  with `simp only [update, branchFact, if_true]` before applying the rule.

## Compose relations using local facts

Keep bounds on the contents of each argument as `All` proofs.
If `h : All P s` and `k : All Q t`, prove an `Across D s t` goal
with `apply Across.of_all h k`. For two selections p and q use
`apply Across.of_all p.all q.all`. The remaining goal is
`∀ x y, P x → Q y → D x y`. For a singleton on the right, use
`apply Across.one_right h` to get only `∀ x, P x → D x y`, where the
singleton y comes from the goal. Use `apply Across.one_left k` on
the other side. With an explicitly chosen predicate use
`All.one (P := P) x hx`. The predicates can differ on the two sides.

If a selection or union yields u, `h.across_left` builds
`Across D u t` from the same relation on each input of h.
Use `h.across_right` to replace the other side. For example, if
`h : UnionModel L R a b u`, the rule `h.across_left ha hb` uses
`ha : Across D a t` and `hb : Across D b t`. These rules keep
set identities out of order arguments.

Use `occupied t` for a Boolean observation of nonemptiness.
From `h : Model L R t S`, `h.occupied_iff` gives
`occupied t = true ↔ S.Nonempty` and `h.occupied_eq` gives
`occupied t = decide S.Nonempty` with a decidability instance.

## Retain a subset

`Selection L R P s t` proves validity of t, exact filtering of s by P,
and that height did not grow. Its fields are `.model` for
`{x ∈ contents s | P x}` and `.height : t.height ≤ s.height`.
Use `.all` to obtain `All P t`, `.mem` for a membership equivalence,
and `h.on m` to replace `contents s` by the abstract set in a model m.

* `Selection.nil L R P` keeps an empty tree.
* Given `hv : Valid L R (.node x l r)` and `h : Selection L R P r r'`,
  use `h.keep_left hv hx hl` to produce `.node x l r'` when
  `hx : P x` and `hl : All P l`.
  Use `h.omit_left hn hl` to produce r' when `hn : ¬ P x` and
  `hl : All (fun x => ¬ P x) l`. The symmetric rules are
  `keep_right` and `omit_right`.
* For selections h and k with predicates P and Q, prove the cross
  relation by `apply Across.of_all h.all k.all`. The hypotheses
  are `P x` and `Q y`. For consecutive filters use `h.trans k`.

## Combine two sets

`UnionModel L R s t u` gives `.model` for the union of the contents
and `.height : u.height ≤ s.height + t.height`.

* `UnionModel.nil_left ht` and `UnionModel.nil_right hs` require
  validity of the non-discarded tree.
* If `h : UnionModel L R r t u`, `hs : Valid L R (.node a l r)`
  and `ht : All (R a) t`, then `h.node_left hs ht` gives
  `UnionModel L R (.node a l r) t (.node a l u)`.
* If `h : UnionModel L R s l u`, `ht : Valid L R (.node a l r)`
  and `hs : All (L a) s`, then `h.node_right ht hs` gives
  `UnionModel L R s (.node a l r) (.node a u r)`.
* Given models m and n for the inputs, `h.on m n` gives a model
  of the union of their abstract sets. Given selections p and q
  from the same tree followed by a union h, `p.union q h` gives
  the model for the disjunction of their predicates.
  `p.partition q h` recovers the original model when the second
  predicate is the negation of the first.
* Show set equalities using `ext x` and `simp`. Membership in
  the filtered set reduces by `Set.mem_sep_iff`.

To retarget a model `m` using membership, use `apply m.cast_mem`
and `intro x`. For a filter on a fixed set, `apply m.filter_congr`
leaves only the equivalence of the two predicates at each x.
`apply h.congr` changes a selection's predicate on the source tree.
When membership and inequalities occur together, use
`simp [yourSetDefinition] <;> grind`. Pure arithmetic can use `omega`.

To work only with an abstract set, use `m.mem` to change a
membership claim and `(m.across_iff n D).mpr` to prove a relation
using the sets in two models. After reducing membership in unions,
singletons and filtered sets with `simp`, `grind` can combine
propositional case splits with order facts. Keep `simp only` if the
order of disjuncts matters. Bare `grind` unfolds every `abbrev`.
Only include `def` declarations as extra arguments to `grind`.

## Size

For an entire service representing sets, bound how many new elements
each abstract update can introduce. Given `sep : Tree.Separated L R`,

```lean
section
variable {A I O : Type} {L R : A → A → Prop} {update : Set A × I → Set A × O}

example (sep : Tree.Separated L R)
    (adds : ∀ i S, ∃ x, (update (S,i)).1 ⊆ insert x S) (a b : Nat) :
    Growth (Model L R) update (fun t => a * t.numNodes + b) (a * 1) :=
  (sep.growth_one adds).affine a b
end
```

With a named `size` use `exact (sep.growth_one adds).affine a b`
when the service asks for exactly these numbers. With a different
spelling of the size or growth use

```lean
  refine (sep.growth_one adds).reprice a b ?_ ?_
  · intro t
    rfl
  · omega
```

More generally, `sep.growth` asks for
`∀ i S, ∃ added : Finset A, added.card ≤ k ∧ (update (S,i)).1 ⊆ S ∪ ↑added`.
It gives growth k for `BinaryTree.numNodes`. These statements also
allow removal of any number of old elements.

When ordering by `key : A → B`, use
`Tree.Separated.by_key key (fun a b h => ...) (fun a b h => ...)`.
Show that the left relation implies `key b < key a` and the right
one implies `key a < key b`. B can have any preorder.

`Tree.Separated L R` has three fields `∀ x, ¬ L x x`,
`∀ x, ¬ R x x` and `∀ x y, L x y → R x y → False`. With
`sep : Tree.Separated L R`, `prev : Model L R s S` and
`next : Model L R t T`, use `next.nodes_le prev sep sub` when
`sub : T ⊆ S`. Use `next.nodes_le_insert prev sep sub` when
`sub : T ⊆ insert a S`. These bound `t.numNodes` by `s.numNodes`
and `s.numNodes + 1`, respectively. `BinaryTree.height_le_numNodes t`
bounds height by size. For decreasing ranks use
`Tree.height_left_lt a l r` and `Tree.height_right_lt a l r`.
