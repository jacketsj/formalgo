# Manager revision of BCF45 and BCF48

The first capped solver chose a margin-preserving exit from an
existence proof. BCF51 and BCF53 compute it using a maximum forest,
postorder routing and an explicit test. Use that same deterministic
stage action for the solver and its call log.

The two revised definitions are `Block.Capped.law` and
`Ipm.Nonlinear.Work.actions`. The statements of the probability,
certificate and work theorems are unchanged. The older existential
driver stays available independently in `Block.Law`.
