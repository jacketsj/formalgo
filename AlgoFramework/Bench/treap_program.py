import random


def treap(read, write, alloc):
    # Input: request count, then (opcode, key, priority) for each request.
    # Opcodes 0, 1, 2 mean insert, delete, and membership respectively.
    # Each request emits a success bit. The final snapshot emits root ID,
    # then (insertion ID, key, left ID, right ID) in insertion order, and 0.
    count = read()
    keys = alloc(count + 1, 0)
    priorities = alloc(count + 1, 0)
    parents = alloc(count + 1, 0)
    live = alloc(count + 1, 0)
    children = alloc(2 * (count + 1), 0)
    root = 0
    used = 0
    request = 0
    while request < count:
        opcode = read()
        key = read()
        priority = read()
        node = root
        previous = 0
        side = 0
        while node != 0:
            if keys[node] == key:
                previous = node
                node = 0
                side = 2
            else:
                previous = node
                side = 0
                if keys[node] < key:
                    side = 1
                node = children[2 * node + side]
        moving = 0
        success = 0
        if opcode == 0:
            if side != 2:
                used = used + 1
                keys[used] = key
                priorities[used] = priority
                parents[used] = previous
                live[used] = 1
                if previous == 0:
                    root = used
                else:
                    children[2 * previous + side] = used
                moving = used
                success = 1
        else:
            if side == 2:
                success = 1
                if opcode == 1:
                    moving = previous
        write(success)
        while moving != 0:
            # Insertions bubble up. Deletions promote the better child
            # until the target is a leaf. Earlier IDs win priority ties.
            child = 0
            top = moving
            if opcode == 0:
                top = parents[moving]
                if top != 0:
                    if priorities[moving] < priorities[top]:
                        child = moving
            else:
                left = children[2 * moving]
                right = children[2 * moving + 1]
                child = left
                if left == 0:
                    child = right
                else:
                    if right != 0:
                        if priorities[right] < priorities[left]:
                            child = right
                        else:
                            if priorities[right] == priorities[left]:
                                if right < left:
                                    child = right
            if child == 0:
                if opcode == 1:
                    parent = parents[moving]
                    if parent == 0:
                        root = 0
                    else:
                        if children[2 * parent] == moving:
                            children[2 * parent] = 0
                        else:
                            children[2 * parent + 1] = 0
                    live[moving] = 0
                moving = 0
            else:
                # Rotate child into top's position, then reconnect the
                # child subtree that crosses the rotated edge.
                parent = parents[top]
                side = 0
                if children[2 * top + 1] == child:
                    side = 1
                middle = children[2 * child + (1 - side)]
                children[2 * top + side] = middle
                if middle != 0:
                    parents[middle] = top
                children[2 * child + (1 - side)] = top
                parents[top] = child
                parents[child] = parent
                if parent == 0:
                    root = child
                else:
                    if children[2 * parent] == top:
                        children[2 * parent] = child
                    else:
                        children[2 * parent + 1] = child
        request = request + 1
    write(root)
    node = 1
    while node <= used:
        if live[node] == 1:
            write(node)
            write(keys[node])
            write(children[2 * node])
            write(children[2 * node + 1])
        node = node + 1
    write(0)


def _case(requests):
    active = set()
    descriptions = {}
    answers = []
    next_id = 1
    for opcode, key, priority in requests:
        if opcode == 0:
            fresh = key not in active
            answers.append(int(fresh))
            if fresh:
                active.add(key)
                descriptions[key] = (priority, next_id)
                next_id += 1
        else:
            present = key in active
            answers.append(int(present))
            if opcode == 1 and present:
                active.remove(key)

    # A treap is uniquely determined by the minimum (priority, ID) root
    # and recursively by the sets of smaller and larger keys.
    snapshot = {}

    def cartesian(sorted_keys):
        if not sorted_keys:
            return 0
        pivot = min(range(len(sorted_keys)), key=lambda i: descriptions[sorted_keys[i]])
        key = sorted_keys[pivot]
        node = descriptions[key][1]
        left = cartesian(sorted_keys[:pivot])
        right = cartesian(sorted_keys[pivot + 1:])
        snapshot[node] = [node, key, left, right]
        return node

    answers.append(cartesian(sorted(active)))
    for node in sorted(snapshot):
        answers.extend(snapshot[node])
    answers.append(0)
    return [len(requests), *(word for request in requests for word in request)], answers


def cases():
    def mixed(size, seed, priorities):
        rng = random.Random(seed)
        key_limit = max(2, size // 2)
        return [
            (rng.choices((0, 1, 2), weights=(5, 2, 3))[0],
             rng.randrange(key_limit), rng.randrange(priorities))
            for _ in range(size)
        ]

    batches = [mixed(size, 710 + size, 2**32) for size in (8, 16, 32, 64)]
    batches.extend([
        [],
        [(1, 0, 0), (2, 0, 0)],
        [(0, 0, 0), (1, 0, 0), (2, 0, 0)],
        [(0, 0, 2**64 - 1), (0, 2**64 - 1, 0), (2, 2**64 - 1, 0)],
        [(0, 1, 3), (0, 1, 0), (1, 1, 0), (0, 1, 5), (2, 1, 0)],
        # Delete a root with two same-priority children whose IDs run
        # opposite to their key ordering, then empty the resulting tree.
        [(0, 5, 0), (0, 8, 1), (0, 2, 1), (1, 5, 0)],
        [(0, 5, 0), (0, 8, 1), (0, 2, 1), (1, 5, 0), (1, 8, 0), (1, 2, 0)],
        [(0, key, 0) for key in range(12)],
        [(0, key, 12 - key) for key in range(12)],
        [(0, key, key) for key in reversed(range(12))],
        *(mixed(40, seed, 3) for seed in range(4)),
    ])
    return [_case(requests) for requests in batches]
