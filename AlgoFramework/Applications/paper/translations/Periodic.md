# Maintaining a hierarchy of estimates

Read Young's [Nearly Linear-Work Algorithms for Mixed
Packing/Covering and Facility-Location Linear Programs](https://arxiv.org/pdf/1407.3015#page=5),
Section 2.1, proof of Lemma 3, in particular “Maintaining the estimates
using periodic sampling” on PDF pages 5–6. The following service isolates
the multiscale scan. It allows arbitrary incoming timestamps and
strictly more general ratios. One record represents one group. The claim
counts the scan and the changes of group stamps. The member updates,
the end-of-run flush and the LP solver are outside this claim.

## Claim and procedure

The input consists of a list of natural requests, a natural cap H and
an initial list of pairs (d,t) of naturals. The span of a pair is
s=d+1 and its stamp is t. Requests and initial stamps are at most H.
Every adjacent pair a,b satisfies
2s(a) ≤ s(b) and t(a) < t(b)+s(b). Allow empty lists.

Starting at the head for each request u, change the stamp of every
record with t+s ≤ u to u until encountering the first failure, then
stop. Return the total increase in stamps as the reply for that request.
Prove the whole stream of replies correct. At every request prove

* the input to the request is a front followed by a rest, where the
  front is entirely due and the head of the rest, if any, is not due,
* the result is the front with stamps set to u followed by the
  unchanged rest, with exactly the same ordered list of spans,
* the new stamps sum to the previous sum plus the reply,
* both adjacency conditions persist and u < t+2s at **every** position.

Bound total time on the promised inputs by a constant times the
sum of the initial list length, the number of requests, H and 1.
Give the result on all three targets.

## Proof

At a continuing visit increase the running reply by u−t. At a
stopping visit change nothing. This proves the prefix description
and sum by induction over the visited items. Spans never change.
No stamp exceeds H. In each adjacent pair either both stamps stay
fixed, both become u, or only the left becomes u. In the last case
the right record was tested and failed, so u < t(b)+s(b). This proves
the invariant in all three cases. The new head has u < t+s since
it was either updated or tested and skipped. The weaker doubled
inequality propagates, because u < t(a)+2s(a) and t(a) < t(b)+s(b)
imply u < t(b)+s(b)+2s(a) ≤ t(b)+2s(b).

Charge one stopping visit to each request. At a continuing visit
the integer part of t/s grows by at least one because the new stamp
is at least the previous stamp plus s. The sum of those integer parts
never decreases and is at most 2H, since the spans start at one or
greater and at least double. Thus at most 2H successful visits occur
over the entire stream. Only the proof uses division.
