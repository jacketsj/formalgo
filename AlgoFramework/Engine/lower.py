"""Compile a deliberately small language with Python syntax to Formalgo AlgoIR.

Use functions of (read, write, alloc), local names, fixed-length arrays, if and
while. Values are natural numbers. Subtraction requires a nonnegative result.
The lowering is untrusted. The Lean evaluator checks the emitted program.
"""
import ast
from inspect import getsource
from textwrap import dedent

OPS = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.FloorDiv: "div",
       ast.Lt: "less", ast.LtE: "le", ast.Eq: "eq", ast.NotEq: "ne"}


def seq(stmts):
    if not stmts:
        return ".skip"
    if len(stmts) == 1:
        return stmts[0]
    mid = len(stmts) // 2
    return f"(.seq {seq(stmts[:mid])}\n  {seq(stmts[mid:])})"


class Lower:
    def __init__(self):
        self.names = {}
        self.count = 0
        self.defined = set()

    def slot(self, name=None):
        if name is not None and name in self.names:
            return self.names[name]
        dst = self.count
        self.count += 1
        if name is not None:
            self.names[name] = dst
        return dst

    def expression(self, e, pre):
        if isinstance(e, ast.Constant) and type(e.value) is int and e.value >= 0:
            return f"(.lit {e.value})"
        if isinstance(e, ast.Name) and e.id in self.defined:
            return f"(.var {self.slot(e.id)})"
        if isinstance(e, ast.Subscript):
            block = self.expression(e.value, pre)
            index = self.expression(e.slice, pre)
            temp = self.slot()
            pre.append(f"(.load {temp} {block} {index})")
            return f"(.var {temp})"
        if isinstance(e, ast.BinOp) or (isinstance(e, ast.Compare) and len(e.ops) == 1):
            op, right = (e.op, e.right) if isinstance(e, ast.BinOp) else (e.ops[0], e.comparators[0])
            left = self.expression(e.left, pre)
            right = self.expression(right, pre)
            if type(op) in (ast.Gt, ast.GtE):
                left, right = right, left
                op = ast.Lt() if isinstance(op, ast.Gt) else ast.LtE()
            if type(op) in OPS:
                return f"(.bin .{OPS[type(op)]} {left} {right})"
        raise ValueError(f"unsupported expression or uninitialized local at {e.lineno}: {ast.unparse(e)}")

    def block(self, body):
        lines = []
        for s in body:
            if isinstance(s, ast.Assign) and len(s.targets) == 1:
                dst, val = s.targets[0], s.value
                if isinstance(dst, ast.Name):
                    i = self.slot(dst.id)
                    if isinstance(val, ast.Call) and not val.keywords:
                        fn = ast.unparse(val.func)
                        if fn == "read" and not val.args:
                            lines.append(f"(.readIn {i})")
                        elif fn == "alloc" and len(val.args) == 2:
                            n, z = (self.expression(a, lines) for a in val.args)
                            lines.append(f"(.alloc {i} {n} {z})")
                        else:
                            raise ValueError(ast.unparse(val))
                    else:
                        lines.append(f"(.setVar {i} {self.expression(val, lines)})")
                    self.defined.add(dst.id)
                    continue
                if isinstance(dst, ast.Subscript):
                    v = self.expression(val, lines)
                    b = self.expression(dst.value, lines)
                    j = self.expression(dst.slice, lines)
                    lines.append(f"(.store {b} {j} {v})")
                    continue
            if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call):
                call = s.value
                if ast.unparse(call.func) == "write" and len(call.args) == 1 and not call.keywords:
                    lines.append(f"(.writeOut {self.expression(call.args[0], lines)})")
                    continue
            if isinstance(s, (ast.If, ast.While)):
                pre = []
                cond = self.expression(s.test, pre)
                lines.extend(pre)
                before = self.defined.copy()
                body_code = self.block(s.body)
                after, self.defined = self.defined, before
                if isinstance(s, ast.If):
                    other = seq(self.block(s.orelse))
                    self.defined.intersection_update(after)
                    lines.append(f"(.ifThenElse {cond} {seq(body_code)} {other})")
                    continue
                if not s.orelse:
                    # Array reads in a loop guard must see every update.
                    lines.append(f"(.whileLoop {cond} {seq(body_code + pre)})")
                    continue
            raise ValueError(f"unsupported statement at {s.lineno}: {ast.unparse(s)}")
        return lines


def lower(fn):
    tree = ast.parse(dedent(getsource(fn))).body[0]
    if [p.arg for p in tree.args.args] != ["read", "write", "alloc"]:
        raise ValueError("expected (read, write, alloc)")
    return seq(Lower().block(tree.body))


def simulate(fn, words):
    stream, out = iter(words), []
    fn(stream.__next__, out.append, lambda n, z: [z] * n)
    if list(stream):
        raise ValueError("unread input")
    return out


def emit(fn, cases):
    """Embed independent reference answers and check them on the lowered code."""
    code = lower(fn)
    name = fn.__name__
    samples = []
    cases = list(cases)
    for data, expected in cases:
        actual = simulate(fn, data)
        if actual != expected:
            raise AssertionError((name, data, actual, expected))
        samples.append(f"({data}, {expected})")
    xs, ys = min(cases, key=lambda t: abs(len(t[0])-16))
    pairs = ",\n  ".join(samples)
    return f"""
namespace {name}
def body : Stmt := {code}
theorem wf : (program body).wf := formed (by decide +kernel)
def tests : List (List ℕ × List ℕ) := [
  {pairs}]
#guard passed body tests
#eval stats "{name}" body tests
set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
theorem sample : Outputs (program body) (2^64) {xs} {ys} := by
  apply certify (fuel := 100000)
  decide +kernel
#print axioms sample
end {name}
"""


def suite(clients):
    return """-- Generated from the benchmark clients by Engine/lower.py.
import Engine.Lift
open Formalgo.Lib.IR Engine
namespace Emitted
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def run (body : Stmt) (xs : List ℕ) :=
  execute (program body) (2^64) 100000 xs

def passed (body : Stmt) (samples : List (List ℕ × List ℕ)) : Bool :=
  samples.all fun (xs, ys) => ((run body xs).map Prod.fst == some ys)

def stats (label : String) (body : Stmt) (samples : List (List ℕ × List ℕ)) :=
  (label, samples.length, samples.take 4 |>.map fun (xs, _) => (run body xs).map Prod.snd)
""" + "".join(emit(fn, cases) for fn, cases in clients) + "\nend Emitted\n"
