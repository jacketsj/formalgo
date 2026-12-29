# Undirected graph author rounds E and F

The [target, admission rules and author instructions](Graphs-D.md)
are unchanged. The two general guides and the compiler evolved.

* [BasicDFS02](../logs/BasicDFS02/first.lean.txt) used `c75d476`.
  The author wrote a standard pointwise symmetry law. Its application
  to the link extension rule [failed](../logs/BasicDFS02/output) at
  the rule's strict implicit endpoints.
* [BasicDFS03](../logs/BasicDFS03/first.lean.txt) used `4aa6792`.
  The symmetry law applied directly. The author also wrote an optional
  decoder witness, which had an [extra tactic](../logs/BasicDFS03/output)
  after simplification had discharged its goal.

Both attempts failed before deployment. The mathematical input promise
now suffices in a source theorem. The short guide omits instructions for
supplying optional code instances. See `Engine.Promise` and
`MachineKit.PromisedInput` for that interface.
