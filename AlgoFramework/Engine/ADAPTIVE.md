# Proving an algorithm with an adaptive dependency

Use `import Engine.Basic` and `open Engine`. Write two ordinary
mathematical proofs. One concerns every possible response allowed by
the interface. The other explains how the implementation answers one
request. Link the two results with `correct.link impl`.

## The mathematical contract

`Interface P I O M` uses configuration P, requests I, replies O and
logical states M. For constant setup and constant amortized price per
request write `Interface.flat spec` with `spec : P → Protocol I O M`.
`(spec p).initial` is the starting state.
`(spec p).step i m o n` allows reply o and next state n for request i
in state m. Use `Protocol.action start f` for a deterministic model.
Its step is `(n,o) = f (m,i)`.

If what matters is the full history, define
`answer : P → List I → O → Prop` and `port := Interface.history answer`.
The newest request is first. This is a flat interface whose initial
state is `[]` and whose step is exactly
`answer p (i :: m) o ∧ n = i :: m`. To use a step hypothesis h, write
`change answer p (i :: m) o ∧ n = i :: m at h` or use `h.1` and `h.2`
directly. Only the proof sees the history.

## The adaptive client

A is the input type, C is the state of the caller, B is the result.
Use ordinary natural numbers, flags, pairs or records in the program.
Keep the mathematical witnesses in the invariant. For a dependency
without configuration one can take P to be Nat and configure with
`fun _ => 0`.

```lean
-- configure : A → P, init : A → C
-- more : C → Prop, ask : C → I, update : C → O → C, finish : C → B
def client := port.drive configure init more ask update finish
theorem correct : client.RunsIn goal time := by
  refine Interface.drive.ranked inv rank ?_ ?_ ?_
  · intro x
    -- inv x (init x) m ∧ rank x (init x) m ≤ time x, for m initially
  · intro x c m o n ih active step
    -- ih : inv x c m, active : more c
    -- step : (port.spec (configure x)).step (ask c) m o n
    -- prove inv x (update c o) n ∧ rank x (update c o) n < rank x c m
  · intro x c m ih done
    -- done : ¬ more c. Prove goal x (finish c)
```

`inv : A → C → M → Prop` and `rank : A → C → M → Nat`.
`goal : A → B → Prop` and `time : A → Nat`.
The theorem holds for every component satisfying the contract. The
program opens the component once, asks while `more`, processes one
reply each time, and returns `finish` of the final state.

## The implementation

For constant-time expressions use `Component.simple initStore handle`.
Here `initStore : P → S` and `handle : S × I → S × O` use the chosen
private state S. For an interface defined by history, supply a
mathematical summary `view : P → List I → S`.

```lean
def provider := Component.simple initStore handle
theorem impl : port.Accepts provider := by
  refine Interface.summary view ?_ ?_
  · intro p
    -- initStore p = view p []
  · intro p xs i
    -- let next := handle (view p xs, i)
    -- next.1 = view p (i :: xs) ∧ answer p (i :: xs) next.2

def installed := correct.link impl
-- build_all verified from installed
```

For another protocol, use `Interface.simple` with a proof of
`∀ p, (Protocol.action (initStore p) handle).Refines (port.spec p)`.
Any `c : Client port.Accepts A B` with proof `h : c.RunsIn goal time`
gives `h.link impl : (c.link provider).RunsIn goal time`.
Use `h.thenDo g price` for consecutive clients, where
`price : ∀ x y, goal x y → nextTime y ≤ estimate x`. The new work
bound is `fun x => time x + estimate x`. The result retains the
intermediate witness and both specifications.

## Variable prices and partial operations

Set the optional `legal p m i`, `build p`, `fee p m i` fields on an
`Interface`. Apply `Interface.drive.funded inv left`. Include
`port.build (configure x)` in the initial budget. Give one further
proof before the move, establishing legality for active states. In
the move, show the remaining allowance drops by at least
`port.fee (configure x) m (ask c) + 1`. Use `fundedFor` for a
`RunsFor` theorem whose initial case assumes an input promise.

Use `Interface.amortized` to relate charged operations to those
prices with a private potential. For a second change of representation,
`Interface.amortizes` lets one interface pay for another. Compose these
proofs with `h.trans g`, then use `impl.refine h` to change the contract
provided by a component without changing a line of its clients.

## Install a verified data structure

A dependency can itself have dependencies. `correct.install adapter`
keeps the statement and time bound of the client, changing only what
must be supplied. `correct.link impl` closes the remaining dependency
when given a concrete implementation proof. Automatic supply also works
after installation.

Suppose `rule : Protocol I O M`, `fee : M → I → Nat`,
`port := rule.offer P fee` and `correct : client.RunsIn goal time`
for a client of `port`. A [recursive service](DEVICE.md) with proof
`sim : PricedSimulation start op rule rel size growth` can use that
same proof to answer adaptive requests.

```lean
def installed := correct.install (sim.adapt (by
  intro i s m h
  -- prove (op i s).cost ≤ fee m i using h : rel s m
  ...))
-- build_all verified from installed
```

For amortization use `sim.amortized credit zero pay`, where
`zero : credit start = 0` and `pay i s m h` proves

```lean
(op i s).cost + credit (op i s).value.1 ≤ fee m i + credit s
```

When only the adaptive client matters, the caller already supplies
the running time. Use a single local proof with no growth or size bound.

```lean
def installed := correct.install (Interface.procedure start op rel credit
  (by
    intro p
    -- initial representation and credit ≤ port.build p
    ...)
  (by
    intro p s m i related legal
    unfold Charged.Ensures
    -- For out := (op i s).value, exhibit n with
    -- (port.spec p).step i m out.2 n, rel p out.1 n and
    -- (op i s).cost + credit p out.1 n ≤ port.fee p m i + credit p s m
    ...))
-- build_all verified from installed
```

Here `rel : P → S → M → Prop` and `credit : P → S → M → Nat`
may depend on the configuration and both states. They are private to
the proof. `op : I → S → Charged (S × O)` has a fixed initial state.

Compose adapters `a.trans b` to change a requirement twice.
Use `a.prod b` for independent requirements of two consecutive clients,
or `a.pair b` to discharge both using one supplier. A proof
`h : a.Refines b` gives `h.adapter` for clients expecting b.
