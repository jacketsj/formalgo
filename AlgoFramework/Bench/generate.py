"""Emit the checked AlgoIR test suite to stdout. Run python3 -m Bench.generate."""
from Engine.lower import suite
from Bench.coverage import check_replays
from Bench.graphs import breadth, depth, shortest, cases
from Bench import treap_program


def workloads():
    clients = [(fn, list(cases(fn))) for fn in (breadth, depth, shortest)]
    clients.append((treap_program.treap, list(treap_program.cases())))
    return clients


def render():
    clients = workloads()
    check_replays(clients)
    return "import Bench.References\n" + suite(clients) + """
open Emitted
-- Compare the same graph with the formally proved reference programs.
#guard (run shortest.body [4,4,0,0,2,2,4,4,1,7,2,0,1,1,2,0]).map Prod.fst == some References.distances
#guard (run breadth.body [4,4,0,0,2,2,4,4,1,2,1,2]).map Prod.fst == some References.hops
#guard (run depth.body [4,6,0,0,2,4,6,6,1,2,0,2,0,1]).map Prod.fst == some References.parents
"""


if __name__ == "__main__":
    print(render())
