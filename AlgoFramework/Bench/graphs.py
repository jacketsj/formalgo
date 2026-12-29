"""Executable clients. CSR row starts have length n+1. Vertex ids are zero based.
A zero response denotes unreachable. Other distances and parent ids are offset by one.
"""
from random import Random


def breadth(read, write, alloc):
    n = read()
    m = read()
    s = read()
    row = alloc(n + 1, 0)
    to = alloc(m, 0)
    i = 0
    while i <= n:
        x = read()
        row[i] = x
        i = i + 1
    i = 0
    while i < m:
        x = read()
        to[i] = x
        i = i + 1
    seen = alloc(n, 0)
    q = alloc(n, 0)
    q[0] = s
    seen[s] = 1
    first = 0
    end = 1
    while first < end:
        u = q[first]
        first = first + 1
        k = row[u]
        while k < row[u+1]:
            v = to[k]
            if seen[v] == 0:
                seen[v] = seen[u] + 1
                q[end] = v
                end = end + 1
            k = k + 1
    i = 0
    while i < n:
        write(seen[i])
        i = i + 1


def depth(read, write, alloc):
    n = read()
    m = read()
    s = read()
    row = alloc(n + 1, 0)
    nextEdge = alloc(n + 1, 0)
    to = alloc(m, 0)
    i = 0
    while i <= n:
        x = read()
        row[i] = x
        nextEdge[i] = x
        i = i + 1
    i = 0
    while i < m:
        x = read()
        to[i] = x
        i = i + 1
    parent = alloc(n, 0)
    parent[s] = s + 1
    u = s
    live = 1
    while live:
        if nextEdge[u] == row[u+1]:
            if u == s:
                live = 0
            else:
                u = parent[u] - 1
        else:
            v = to[nextEdge[u]]
            nextEdge[u] = nextEdge[u] + 1
            if parent[v] == 0:
                parent[v] = u + 1
                u = v
    i = 0
    while i < n:
        write(parent[i])
        i = i + 1


def shortest(read, write, alloc):
    n = read()
    m = read()
    s = read()
    row = alloc(n + 1, 0)
    to = alloc(m, 0)
    weight = alloc(m, 0)
    i = 0
    while i <= n:
        x = read()
        row[i] = x
        i = i + 1
    i = 0
    while i < m:
        x = read()
        to[i] = x
        w = read()
        weight[i] = w
        i = i + 1
    dist = alloc(n, 0)
    keys = alloc(m + 2, 0)
    ids = alloc(m + 2, 0)
    size = 1
    keys[1] = 1
    ids[1] = s
    dist[s] = 1
    while size:
        u = ids[1]
        du = keys[1]
        # Remove the least key. Slot zero is unused.
        last = keys[size]
        item = ids[size]
        size = size - 1
        j = 1
        child = 2
        while child <= size:
            if child < size:
                if keys[child + 1] < keys[child]:
                    child = child + 1
            if last <= keys[child]:
                child = size + 1
            else:
                keys[j] = keys[child]
                ids[j] = ids[child]
                j = child
                child = j + j
        keys[j] = last
        ids[j] = item
        # Stale entries do no edge work. Push only on strict improvement.
        if dist[u] == du:
            k = row[u]
            while k < row[u+1]:
                v = to[k]
                d = du + weight[k]
                if (dist[v] == 0) + (d < dist[v]):
                    dist[v] = d
                    size = size + 1
                    j = size
                    while d < keys[j // 2]:
                        keys[j] = keys[j // 2]
                        ids[j] = ids[j // 2]
                        j = j // 2
                    keys[j] = d
                    ids[j] = v
                k = k + 1
    i = 0
    while i < n:
        write(dist[i])
        i = i + 1


def cases(fn):
    rng = Random(42)
    for n in [8, 16, 32, 64, 1, 2, 4] + [rng.randrange(1, 18) for _ in range(22)]:
        edges = [[] for _ in range(n)]
        source = rng.randrange(n)
        for _ in range(2*n if n >= 8 else rng.randrange(4*n)):
            u, v, w = rng.randrange(n), rng.randrange(n), rng.randrange(5)
            edges[u].append((v, w))
            if fn == depth:
                edges[v].append((u, w))
        if n == 4:
            source = 0
            edges = [[(1, 7), (2, 0)], [], [(1, 1), (2, 0)], []]
            if fn == depth:
                edges = [[(1, 0), (2, 0)], [(0, 0), (2, 0)], [(0, 0), (1, 0)], []]
        row = [0]
        flat = []
        for adj in edges:
            row.append(row[-1] + len(adj))
            for v, w in adj:
                flat.append(v)
                if fn == shortest:
                    flat.append(w)
        data = [n, row[-1], source] + row + flat
        if fn == depth:
            parent, routes = [0]*n, {}
            def visit(u, path):
                parent[u] = (path[-1] if path else u) + 1
                routes[u] = path + [u]
                for v, _ in edges[u]:
                    if parent[v] == 0:
                        visit(v, routes[u])
            visit(source, [])
            for u in routes:
                for v, _ in edges[u]:
                    assert v in routes[u] or u in routes[v]
            expected = parent
        else:
            # Independent Bellman-Ford oracle, including zero arcs and disconnection.
            d = [float("inf")]*n
            d[source] = 0
            for _ in range(n - 1):
                for u, adj in enumerate(edges):
                    for v, w in adj:
                        d[v] = min(d[v], d[u] + (w if fn == shortest else 1))
            expected = [0 if x == float("inf") else 1+x for x in d]
        yield data, expected
