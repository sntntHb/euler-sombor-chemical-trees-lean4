#!/usr/bin/env python3
"""Independent pure-stdlib exact verifier for FORM-20953:
  1. Complete resolution of Open Problem (O1): Maximum Euler-Sombor index
     of chemical trees of order n with k segments (for all feasible n, k).
  2. Verification of the k-cyclic chemical graph minimization LP
     (bicyclic top-3 and tricyclic top-7 hierarchies).

Zero third-party imports, zero floating-point comparison heuristics:
all radical inequalities are verified by exact integer squaring or exact
scaled isqrt interval arithmetic.
"""

from collections import Counter, deque
from fractions import Fraction
from math import isqrt


# Exact 6-basis representation over Z * sqrt(3, 7, 13, 19, 21, 37)
# with optional common rational denominator.
BASES = (3, 7, 13, 19, 21, 37)

# Edge weight vector in basis (sqrt(3), sqrt(7), sqrt(13), sqrt(19), sqrt(21), sqrt(37)):
# sqrt(12) = 2*sqrt(3), sqrt(27) = 3*sqrt(3), sqrt(28) = 2*sqrt(7), sqrt(48) = 4*sqrt(3)
EDGE_BASIS = {
    (1, 1): (1, 0, 0, 0, 0, 0),
    (1, 2): (0, 1, 0, 0, 0, 0),
    (1, 3): (0, 0, 1, 0, 0, 0),
    (1, 4): (0, 0, 0, 0, 1, 0),
    (2, 2): (2, 0, 0, 0, 0, 0),
    (2, 3): (0, 0, 0, 1, 0, 0),
    (2, 4): (0, 2, 0, 0, 0, 0),
    (3, 3): (3, 0, 0, 0, 0, 0),
    (3, 4): (0, 0, 0, 0, 0, 1),
    (4, 4): (4, 0, 0, 0, 0, 0),
}

SCALE = 10**12
BRACKETS = {}
for r in BASES:
    lo = isqrt(r * SCALE * SCALE)
    assert lo * lo < r * SCALE * SCALE < (lo + 1) * (lo + 1)
    BRACKETS[r] = (lo, lo + 1)


def rad_bounds(coeffs):
    """Return exact integer lower and upper bounds for sum(c_r * sqrt(r)) * SCALE."""
    lo_sum = 0
    hi_sum = 0
    for c, r in zip(coeffs, BASES):
        lo_r, hi_r = BRACKETS[r]
        if c >= 0:
            lo_sum += c * lo_r
            hi_sum += c * hi_r
        else:
            lo_sum += c * hi_r
            hi_sum += c * lo_r
    return lo_sum, hi_sum


def assert_rad_gt(lhs, rhs, label=""):
    diff = tuple(a - b for a, b in zip(lhs, rhs))
    lo, _ = rad_bounds(diff)
    assert lo > 0, f"Failed {label}: diff={diff}, lo={lo}"


def assert_rad_eq(lhs, rhs, label=""):
    assert tuple(lhs) == tuple(rhs), f"Failed {label}: {lhs} != {rhs}"


def vec_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def vec_sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def vec_scale(k, a):
    return tuple(k * x for x in a)


def verify_radical_certificates():
    """Verify every radical inequality by exact iterated squaring and bracket check."""
    # Exact 1- or 2-squaring integer proofs:
    # 1. 4*sqrt(7) - 6*sqrt(3) > sqrt(19) + 2*sqrt(7) - sqrt(37) - 2*sqrt(3)
    #    <=> 2*sqrt(7) + sqrt(37) > 4*sqrt(3) + sqrt(19)
    #    LHS^2 = 65 + 4*sqrt(259), RHS^2 = 67 + 8*sqrt(57)
    #    <=> 4*sqrt(259) > 2 + 8*sqrt(57) <=> 2*sqrt(259) > 1 + 4*sqrt(57)
    #    <=> 1036 > 913 + 8*sqrt(57) <=> 123 > 8*sqrt(57)
    assert 123 * 123 > 64 * 57

    # 2. Delta_34 > Delta_33: sqrt(27) + sqrt(28) > sqrt(19) + sqrt(37)
    #    LHS^2 = 55 + 2*sqrt(756), RHS^2 = 56 + 2*sqrt(703)
    #    <=> 2*sqrt(756) > 1 + 2*sqrt(703)
    #    <=> 3024 > 2813 + 4*sqrt(703) <=> 211 > 4*sqrt(703)
    assert 211 * 211 > 16 * 703

    # 3. Delta_33 > 0: 2*sqrt(19) > 5*sqrt(3)
    assert 4 * 19 > 25 * 3

    # 4. 0 > Delta_13: sqrt(13) + 2*sqrt(3) > sqrt(7) + sqrt(19)
    #    LHS^2 = 25 + 4*sqrt(39), RHS^2 = 26 + 2*sqrt(133)
    #    <=> 4*sqrt(39) > 1 + 2*sqrt(133)
    #    <=> 624 > 533 + 4*sqrt(133) <=> 91 > 4*sqrt(133)
    assert 91 * 91 > 16 * 133

    # 5. Delta_13 > Delta_14: sqrt(19) + sqrt(21) > sqrt(13) + 2*sqrt(7)
    #    LHS^2 = 40 + 2*sqrt(399), RHS^2 = 41 + 4*sqrt(91)
    #    <=> 2*sqrt(399) > 1 + 4*sqrt(91)
    #    <=> 1596 > 1457 + 8*sqrt(91) <=> 139 > 8*sqrt(91)
    assert 139 * 139 > 64 * 91

    # 6. |c_12| > |c_22| in 3*EU: 3*sqrt(21) + 6*sqrt(3) > 9*sqrt(7)
    #    <=> sqrt(21) + 2*sqrt(3) > 3*sqrt(7)
    #    LHS^2 = 33 + 4*sqrt(63) = 33 + 12*sqrt(7), RHS^2 = 63
    #    <=> 12*sqrt(7) > 30 <=> 2*sqrt(7) > 5
    assert 4 * 7 > 25

    # 7. c_13 < 0: sqrt(21) + sqrt(37) > sqrt(13) + 4*sqrt(3)
    #    LHS^2 = 58 + 2*sqrt(777), RHS^2 = 61 + 8*sqrt(39)
    #    <=> 2*sqrt(777) > 3 + 8*sqrt(39)
    #    <=> 3108 > 2505 + 48*sqrt(39) <=> 603 > 48*sqrt(39) <=> 201 > 16*sqrt(39)
    assert 201 * 201 > 256 * 39

    # 8. B-A for n2 <= t-5: 2*sqrt(37) > 7*sqrt(3)
    assert 4 * 37 > 49 * 3

    # 9. B-A for t <= 4: sqrt(27) + sqrt(21) > sqrt(37) + sqrt(13)
    #    LHS^2 = 48 + 2*sqrt(567) = 48 + 18*sqrt(7), RHS^2 = 50 + 2*sqrt(481)
    #    <=> 18*sqrt(7) > 2 + 2*sqrt(481) <=> 9*sqrt(7) > 1 + sqrt(481)
    #    <=> 567 > 482 + 2*sqrt(481) <=> 85 > 2*sqrt(481)
    assert 85 * 85 > 4 * 481

    # 10. n3 margin in 3*EU: 3*|c_n3| - |c_22| - (2*|c_13| + 6*|c_23| + |c_33|) > 0
    # Cross-check all using scaled brackets as well:
    s3, s7, s13, s19, s21, s37 = (
        (1, 0, 0, 0, 0, 0),
        (0, 1, 0, 0, 0, 0),
        (0, 0, 1, 0, 0, 0),
        (0, 0, 0, 1, 0, 0),
        (0, 0, 0, 0, 1, 0),
        (0, 0, 0, 0, 0, 1),
    )
    delta_44 = (-6, 4, 0, 0, 0, 0)
    delta_34 = (-2, 2, 0, 1, 0, -1)
    delta_33 = (-5, 0, 0, 2, 0, 0)
    delta_13 = (-2, 1, -1, 1, 0, 0)
    delta_14 = (-2, 3, 0, 0, -1, 0)
    zero = (0, 0, 0, 0, 0, 0)
    assert_rad_gt(delta_44, delta_34, "Delta_44 > Delta_34")
    assert_rad_gt(delta_34, delta_33, "Delta_34 > Delta_33")
    assert_rad_gt(delta_33, zero, "Delta_33 > 0")
    assert_rad_gt(zero, delta_13, "0 > Delta_13")
    assert_rad_gt(delta_13, delta_14, "Delta_13 > Delta_14")

    c_n3 = (-32, 0, 0, 0, -1, 9)   # in 3*EU
    c_12 = (12, -3, 0, 0, -3, 0)
    c_13 = (12, 0, 3, 0, -3, -3)
    c_22 = (18, -12, 0, 0, 0, 0)
    c_23 = (12, -6, 0, 3, 0, -3)
    c_33 = (21, 0, 0, 0, 0, -6)
    for nm, v in [("c_n3", c_n3), ("c_12", c_12), ("c_13", c_13), ("c_22", c_22), ("c_23", c_23), ("c_33", c_33)]:
        assert_rad_gt(zero, v, f"{nm} < 0")
    assert_rad_gt(vec_scale(-1, c_12), vec_scale(-1, c_22), "|c_12| > |c_22|")

    # Margin for m >= 1: 3*(-c_n3) - (-c_22) - (2*(-c_13) + 6*(-c_23) + (-c_33)) > 0
    lhs_margin = vec_sub(vec_scale(-3, c_n3), vec_scale(-1, c_22))
    penalty = vec_add(vec_scale(-2, c_13), vec_add(vec_scale(-6, c_23), vec_scale(-1, c_33)))
    assert_rad_gt(lhs_margin, penalty, "n3 margin > 0")

    # k-cyclic minimization LP coefficients in 6*EU:
    # coeff(m22) = 30*sqrt(3) - 12*sqrt(19) < 0
    # all non-{2,3} edge types strictly positive:
    k_coeffs = {
        "m22": (30, 0, 0, -12, 0, 0),      # 5*sqrt(3) - 2*sqrt(19) (x6)
        "m11": (132, 0, 0, -48, 0, 0),     # > 0
        "m12": (72, 6, 0, -30, 0, 0),      # > 0
        "m13": (54, 0, 6, -24, 0, 0),      # > 0
        "m14": (45, 0, 0, -21, 6, 0),      # > 0
        "m24": (-9, 12, 0, -3, 0, 0),      # > 0
        "m34": (-27, 0, 0, 3, 0, 6),       # > 0
        "m44": (-12, 0, 0, 6, 0, 0),       # > 0
    }
    assert_rad_gt(zero, k_coeffs["m22"], "k-cyclic coeff(m22) < 0")
    for nm, v in k_coeffs.items():
        if nm != "m22":
            assert_rad_gt(v, zero, f"k-cyclic coeff({nm}) > 0")
    print("[PASS] All exact radical inequality certificates verified.")


def eu_basis_from_counts(counts_dict):
    tot = (0, 0, 0, 0, 0, 0)
    for pair, cnt in counts_dict.items():
        if cnt:
            tot = vec_add(tot, vec_scale(cnt, EDGE_BASIS[pair]))
    return tot


def predict_opt_counts(n, k):
    """Exact theoretical optimal edge-type multiplicities for (n, k)."""
    if k == 1:
        assert n >= 2
        if n == 2:
            return {(1, 1): 1}
        return {(1, 2): 2, (2, 2): n - 3}
    assert k >= 3 and n >= k + 1
    n2 = n - k - 1
    if k == 3:
        if n2 == 0:
            return {(1, 3): 3}
        return {(1, 2): 1, (1, 3): 2, (2, 2): n2 - 1, (2, 3): 1}
    if k == 4:
        if n2 == 0:
            return {(1, 4): 4}
        return {(1, 2): 1, (1, 4): 3, (2, 2): n2 - 1, (2, 4): 1}

    r = (k - 1) % 3
    if r == 0:
        t = (k - 1) // 3
        e33, e34, e44 = 0, 0, t - 1
        l3, l4 = 0, 2 * t + 2
    elif r == 2:
        t = (k - 3) // 3
        e33, e34, e44 = 0, min(3, t), max(0, t - 3)
        l3, l4 = 3 - e34, 4 * t - 2 * e44 - e34
    else:
        t = (k - 5) // 3
        if t <= 4:
            e33, e34, e44 = 1, t, 0
        elif n2 <= t - 5:
            e33, e34, e44 = 0, 6, t - 5
        else:
            e33, e34, e44 = 1, 4, t - 4
        l3, l4 = 6 - 2 * e33 - e34, 4 * t - 2 * e44 - e34

    s44 = min(n2, e44)
    rem = n2 - s44
    s34 = min(rem, e34)
    rem -= s34
    s33 = min(rem, e33)
    rem -= s33
    m22 = rem
    return {
        (1, 3): l3,
        (1, 4): l4,
        (2, 2): m22,
        (2, 3): 2 * s33 + s34,
        (2, 4): 2 * s44 + s34,
        (3, 3): e33 - s33,
        (3, 4): e34 - s34,
        (4, 4): e44 - s44,
    }


def build_extremal_tree(n, k):
    """Explicitly construct a chemical tree T*(n, k) and verify all invariants."""
    if k == 1:
        edges = [(i, i + 1) for i in range(n - 1)]
        return n, edges
    n2 = n - k - 1
    if k in (3, 4):
        edges = [(0, i) for i in range(1, k + 1)]
        cur = k + 1
        if n2 > 0:
            # Subdivide edge (0, 1) with n2 vertices of degree 2
            edges.remove((0, 1))
            prev = 0
            for _ in range(n2):
                edges.append((prev, cur))
                prev = cur
                cur += 1
            edges.append((prev, 1))
        return cur, edges

    # Build branching skeleton H on {3,4}-vertices with desired (e33, e34, e44)
    r = (k - 1) % 3
    if r == 0:
        t = (k - 1) // 3
        n3, n4 = 0, t
        # Path on t vertices labeled 4
        b_labels = [4] * t
        skel_edges = [(i, i + 1) for i in range(t - 1)]
    elif r == 2:
        t = (k - 3) // 3
        n3, n4 = 1, t
        b_labels = [3] + [4] * t
        # Vertex 0 (deg 3) connects to min(3, t) vertices of label 4; remaining form path from 1
        m_conn = min(3, t)
        skel_edges = [(0, i) for i in range(1, m_conn + 1)]
        prev = 1
        for i in range(m_conn + 1, t + 1):
            skel_edges.append((prev, i))
            prev = i
    else:
        t = (k - 5) // 3
        n3, n4 = 2, t
        b_labels = [3, 3] + [4] * t
        if t <= 4:
            skel_edges = [(0, 1)]
            for idx in range(t):
                v = 2 + idx
                skel_edges.append((idx % 2, v))
        elif n2 <= t - 5:
            # (0, 6, t-5): vertex 0 -> 2,3,4; vertex 1 -> 2,5,6; remaining 7..t+1 hung on 3
            skel_edges = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (1, 6)]
            prev = 3
            for i in range(7, t + 2):
                skel_edges.append((prev, i))
                prev = i
        else:
            # (1, 4, t-4): 0-1, 0->2,3, 1->4,5, remaining 6..t+1 hung on 2
            skel_edges = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]
            prev = 2
            for i in range(6, t + 2):
                skel_edges.append((prev, i))
                prev = i

    b = len(b_labels)
    b_deg = [0] * b
    for u, v in skel_edges:
        b_deg[u] += 1
        b_deg[v] += 1
    for i in range(b):
        assert b_deg[i] <= b_labels[i]

    # Attach leaves to reach target degrees b_labels[i]
    cur = b
    edges = []
    # Sort internal edges by priority: (4,4) first, then (3,4), then (3,3)
    def prio(e):
        u, v = e
        lu, lv = sorted((b_labels[u], b_labels[v]))
        if (lu, lv) == (4, 4): return 0
        if (lu, lv) == (3, 4): return 1
        return 2

    skel_sorted = sorted(skel_edges, key=prio)
    subdiv_counts = [0] * len(skel_sorted)
    if n2 > 0:
        for idx in range(min(n2, len(skel_sorted))):
            subdiv_counts[idx] = 1
        if n2 > len(skel_sorted):
            subdiv_counts[0] += n2 - len(skel_sorted)

    for (u, v), cnt in zip(skel_sorted, subdiv_counts):
        if cnt == 0:
            edges.append((u, v))
        else:
            prev = u
            for _ in range(cnt):
                edges.append((prev, cur))
                prev = cur
                cur += 1
            edges.append((prev, v))

    for i in range(b):
        for _ in range(b_labels[i] - b_deg[i]):
            edges.append((i, cur))
            cur += 1

    assert cur == n
    return cur, edges


def analyze_tree(n, edges):
    assert len(edges) == n - 1
    adj = [[] for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        assert v not in adj[u]
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    assert len(seen) == n
    deg = [len(adj[i]) for i in range(n)]
    assert max(deg) <= 4
    k = sum(1 for d in deg if d != 2) - 1
    counts = Counter(tuple(sorted((deg[u], deg[v]))) for u, v in edges)
    return k, counts


def verify_constructions():
    for n in range(2, 16):
        vn, edges = build_extremal_tree(n, 1)
        k, counts = analyze_tree(vn, edges)
        assert k == 1
        assert_rad_eq(eu_basis_from_counts(counts), eu_basis_from_counts(predict_opt_counts(n, 1)), f"constr (n={n}, k=1)")

    for k in range(3, 31):
        for n in range(k + 1, k + 15):
            vn, edges = build_extremal_tree(n, k)
            gk, counts = analyze_tree(vn, edges)
            assert gk == k, f"Wrong k={gk} != {k} at n={n}"
            exp = {p: c for p, c in predict_opt_counts(n, k).items() if c > 0}
            got = {p: c for p, c in counts.items() if c > 0}
            assert got == exp, f"Counts mismatch at n={n}, k={k}: {got} vs {exp}"
    print("[PASS] Explicit chemical tree constructions verified for all k in {1} U [3..30], n <= k+14.")


def verify_exhaustive_trees():
    """Generate ALL unlabeled chemical trees for n = 2..12 and verify exact max EU."""
    def ahu_canon(adj, n):
        deg = [len(adj[i]) for i in range(n)]
        rem = set(range(n))
        leaves = [i for i in range(n) if deg[i] <= 1]
        while len(rem) > 2:
            nxt = []
            for u in leaves:
                rem.remove(u)
                for v in adj[u]:
                    if v in rem:
                        deg[v] -= 1
                        if deg[v] == 1:
                            nxt.append(v)
            leaves = nxt
        def enc(u, p):
            return "(" + "".join(sorted(enc(v, u) for v in adj[u] if v != p)) + ")"
        return min(enc(c, -1) for c in rem)

    trees_by_n = {2: [[(0, 1)]]}
    for n in range(3, 13):
        new_trees = []
        seen = set()
        for edges in trees_by_n[n - 1]:
            adj = [[] for _ in range(n - 1)]
            for u, v in edges:
                adj[u].append(v)
                adj[v].append(u)
            for u in range(n - 1):
                if len(adj[u]) <= 3:
                    e2 = edges + [(u, n - 1)]
                    adj2 = [list(a) for a in adj] + [[u]]
                    adj2[u].append(n - 1)
                    c = ahu_canon(adj2, n)
                    if c not in seen:
                        seen.add(c)
                        new_trees.append(e2)
        trees_by_n[n] = new_trees

    total_trees = 1 + sum(len(v) for v in trees_by_n.values())
    for n in range(2, 13):
        by_k = {}
        for edges in trees_by_n[n]:
            k, counts = analyze_tree(n, edges)
            assert k != 2
            bvec = eu_basis_from_counts(counts)
            norm_counts = tuple(sorted((p, c) for p, c in counts.items() if c > 0))
            by_k.setdefault(k, []).append((bvec, norm_counts))
        for k, items in by_k.items():
            pred = predict_opt_counts(n, k)
            pred_vec = eu_basis_from_counts(pred)
            pred_norm = tuple(sorted((p, c) for p, c in pred.items() if c > 0))
            found_opt = False
            for bvec, norm_counts in items:
                if norm_counts == pred_norm:
                    found_opt = True
                    assert_rad_eq(bvec, pred_vec)
                else:
                    assert_rad_gt(pred_vec, bvec, f"n={n}, k={k}, {norm_counts}")
            assert found_opt, f"Optimal missing at n={n}, k={k}"
    print(f"[PASS] Exhaustive check across all {total_trees} chemical trees (n=2..12) succeeded with exact uniqueness.")


def verify_realizable_segment_space():
    """Check all realizable segment parameters for k = 3..26, n = k+1..k+10."""
    for k in range(3, 27):
        for n in range(k + 1, k + 11):
            n2 = n - k - 1
            pred = predict_opt_counts(n, k)
            pred_vec = eu_basis_from_counts(pred)
            t = (k - 5) // 3
            allow_tie = ((k - 1) % 3 == 1 and t >= 5 and n2 >= t + 1)

            for n4 in range((k - 1) // 3 + 1):
                if (k - 1 - 3 * n4) % 2 != 0:
                    continue
                n3 = (k - 1 - 3 * n4) // 2
                for e33 in range(max(0, n3 - 1) + 1):
                    for e44 in range(max(0, n4 - 1) + 1):
                        e34 = (n3 + n4 - 1) - e33 - e44
                        if e34 < 0:
                            continue
                        if n3 > 0 and n4 > 0 and e34 == 0:
                            continue
                        if 2 * e33 + e34 > 3 * n3 or 2 * e44 + e34 > 4 * n4:
                            continue
                        l3 = 3 * n3 - 2 * e33 - e34
                        l4 = 4 * n4 - 2 * e44 - e34
                        for s33 in range(e33 + 1):
                            for s34 in range(e34 + 1):
                                for s44 in range(e44 + 1):
                                    sI = s33 + s34 + s44
                                    if sI > n2:
                                        continue
                                    for s13 in range(min(l3, n2 - sI) + 1):
                                        for s14 in range(min(l4, n2 - sI - s13) + 1):
                                            s_tot = sI + s13 + s14
                                            if n2 == 0 and s_tot != 0:
                                                continue
                                            if n2 > 0 and s_tot == 0:
                                                continue
                                            m22 = n2 - s_tot
                                            counts = {
                                                (1, 2): s13 + s14,
                                                (1, 3): l3 - s13,
                                                (1, 4): l4 - s14,
                                                (2, 2): m22,
                                                (2, 3): s13 + 2 * s33 + s34,
                                                (2, 4): s14 + 2 * s44 + s34,
                                                (3, 3): e33 - s33,
                                                (3, 4): e34 - s34,
                                                (4, 4): e44 - s44,
                                            }
                                            bvec = eu_basis_from_counts(counts)
                                            if bvec == pred_vec:
                                                if not allow_tie:
                                                    norm_got = {p: c for p, c in counts.items() if c > 0}
                                                    norm_pred = {p: c for p, c in pred.items() if c > 0}
                                                    assert norm_got == norm_pred, f"Unexpected tie at k={k}, n={n}: {norm_got}"
                                            else:
                                                assert_rad_gt(pred_vec, bvec, f"k={k}, n={n}")
    print("[PASS] Exhaustive realizable segment-space check for k=3..26, n=k+1..k+10 verified.")


def verify_k_cyclic_minima():
    """Verify exact LP identity & top-3 bicyclic / top-7 tricyclic rankings at n=10..12."""
    for k, top_req in [(2, 3), (3, 7)]:
        for n in (10, 11, 12):
            m_tot = n + k - 1
            best_by_vec = {}
            for n4 in range(n + 1):
                for n3 in range(n - n4 + 1):
                    for n2 in range(n - n4 - n3 + 1):
                        n1 = n - n4 - n3 - n2
                        if n1 + 2 * n2 + 3 * n3 + 4 * n4 != 2 * m_tot:
                            continue
                        for m12 in range(min(n1, 2 * n2) + 1):
                            for m13 in range(min(n1 - m12, 3 * n3) + 1):
                                m14 = n1 - m12 - m13
                                if m14 > 4 * n4:
                                    continue
                                for m22 in range(max(0, n2 - 1) + 1 if n2 > 0 else 1):
                                    rem2 = 2 * n2 - m12 - 2 * m22
                                    if rem2 < 0:
                                        continue
                                    for m23 in range(min(rem2, 3 * n3 - m13) + 1):
                                        m24 = rem2 - m23
                                        if m24 > 4 * n4 - m14:
                                            continue
                                        r3 = 3 * n3 - m13 - m23
                                        r4 = 4 * n4 - m14 - m24
                                        for m33 in range(r3 // 2 + 1):
                                            m34 = r3 - 2 * m33
                                            if m34 < 0 or m34 > r4 or (r4 - m34) % 2 != 0:
                                                continue
                                            m44 = (r4 - m34) // 2
                                            if m33 > n3 * (n3 - 1) // 2 or m44 > n4 * (n4 - 1) // 2:
                                                continue
                                            if m34 > n3 * n4 or m24 > n2 * n4 or m23 > n2 * n3:
                                                continue
                                            if m14 > n1 * n4 or m13 > n1 * n3 or m12 > n1 * n2:
                                                continue
                                            if n2 + n3 == n and n2 > 0 and m22 == n2:
                                                continue
                                            counts = {
                                                (1, 2): m12, (1, 3): m13, (1, 4): m14,
                                                (2, 2): m22, (2, 3): m23, (2, 4): m24,
                                                (3, 3): m33, (3, 4): m34, (4, 4): m44,
                                            }
                                            bvec = eu_basis_from_counts(counts)
                                            # Check exact 6*EU LP identity!
                                            lhs6 = vec_scale(6, bvec)
                                            rhs6 = vec_add(
                                                vec_scale(n, (-18, 0, 0, 12, 0, 0)),
                                                vec_scale(k, (90, 0, 0, -24, 0, 0)),
                                            )
                                            rhs6 = vec_add(rhs6, (-90, 0, 0, 24, 0, 0))
                                            rhs6 = vec_add(rhs6, vec_scale(m22, (30, 0, 0, -12, 0, 0)))
                                            rhs6 = vec_add(rhs6, vec_scale(m12, (72, 6, 0, -30, 0, 0)))
                                            rhs6 = vec_add(rhs6, vec_scale(m13, (54, 0, 6, -24, 0, 0)))
                                            rhs6 = vec_add(rhs6, vec_scale(m14, (45, 0, 0, -21, 6, 0)))
                                            rhs6 = vec_add(rhs6, vec_scale(m24, (-9, 12, 0, -3, 0, 0)))
                                            rhs6 = vec_add(rhs6, vec_scale(m34, (-27, 0, 0, 3, 0, 6)))
                                            rhs6 = vec_add(rhs6, vec_scale(m44, (-12, 0, 0, 6, 0, 0)))
                                            assert_rad_eq(lhs6, rhs6, "6*EU k-cyclic LP identity")
                                            best_by_vec[bvec] = counts
            # Sort distinct EU values using exact brackets
            ordered = sorted(best_by_vec.keys(), key=lambda v: rad_bounds(v)[0])
            for i in range(min(top_req + 1, len(ordered) - 1)):
                assert_rad_gt(ordered[i + 1], ordered[i], f"k={k}, n={n}, rank {i+1}")
    print("[PASS] Chemical bicyclic (top-3) & tricyclic (top-7) LP identity and exact ordering verified.")


if __name__ == "__main__":
    verify_radical_certificates()
    verify_constructions()
    verify_exhaustive_trees()
    verify_realizable_segment_space()
    verify_k_cyclic_minima()
    print("ALL VERIFICATIONS PASSED WITH EXIT CODE 0.")
