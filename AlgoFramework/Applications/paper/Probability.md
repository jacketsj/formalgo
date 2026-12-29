# Bounded random choice

Use the [isolation rules](Basic-A.md), the [chance guide](../../Engine/CHANCE.md)
and `import Engine.BasicChance`. Each GPT-6.2 Sol author at medium effort
received a fresh context, a single submission, and no earlier drafts or
interactive feedback.

## Task

Design a three-way random index sampler from independent fair bits on a
tape of type `List (Bool × Bool)`. Give a decision procedure and an
algorithm returning `Option Nat`. Specify the first accepted result
independently and prove correctness on every tape, the exact failure
probability after `n` pairs, equal exact mass for each of 0, 1 and 2,
absence of all other results, and consumption of at most `2*n` bits.
A geometric sum is an acceptable probability formula. Use the same
algorithm in the probability and pointwise statements. Include
`-- build_all verified within work for solve from ok` for linear work.

## Outcomes

| Round | Original draft | Writing | Checking | First outcome |
| --- | --- | ---: | ---: | --- |
| A | [BasicIndex01](../logs/BasicIndex01/first.lean.txt) | 62 s | 1 s | [Source failed](../logs/BasicIndex01/output) |
| A | [BasicIndex02](../logs/BasicIndex02/first.lean.txt) | 74 s | 1 s | [Source failed](../logs/BasicIndex02/output) |
| B | [BasicIndex03](../logs/BasicIndex03/first.lean.txt) | 46 s | 2 s | [Pass](../logs/BasicIndex03/output) |
| B | [BasicIndex04](../logs/BasicIndex04/first.lean.txt) | 47 s | 3 s | [Pass](../logs/BasicIndex04/output) |

The first round exposed two separate problems. Reducing a singleton
probability through a finite set left an opaque decision procedure.
Reasoning by evaluation of the whole process also exposed the internal
state in first-success proofs. Round B used the public singleton-event
law, equations for independent draws and rules for the first successful
observation. Each author still had to design the outcomes, relate
them to the tape specification and compute the probabilities.
The machine statements concern the deterministic algorithm on a supplied
tape. The distribution on tapes is a separate mathematical hypothesis.
