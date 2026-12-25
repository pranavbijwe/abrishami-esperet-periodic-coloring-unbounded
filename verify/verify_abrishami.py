#!/usr/bin/env python3
"""
Exact standalone verifier and Red-Beam controls for the disproof of
Problem pro:pc2 of Abrishami-Esperet-Giocanti-Hamann-Knappe-Moller
(Combinatorial Theory 5(4), 2025, Paper No. 5, DOI 10.5070/C65465671,
arXiv:2411.01951v3).

Checks n = 3, 4, 5, 6:
  * |Aut(H_n)| = 2*n! and exactly (n-1)! boundary-swapping automorphisms;
  * every non-identity pair permutation has an explicit edge witness x -- gamma(x);
  * H_n/<tau> is K_{n+1}, with exhaustive 2-generator subgroup checks;
  * depth-3 G_n fragments: degree separation, orientation/gadget recovery,
    chi=3 coloring, periodic (n+1)-coloring, cocycle lift homomorphism law;
  * n=3 three-gadget exact-degree ball: |Aut| = 64, every aut fixes c_root,
    preserves the two child centers and stabilizes H_3^(root);
  * 7/7 Red-Beam positive and negative controls (including n=2, unimodular
    ring/line, partial merge, K_{4,4}, sigma=(2 3), disconnected base).

Uses exact integer / graph-theoretic algorithms only (no float, no heuristics).
"""

import itertools
import sys
from collections import deque


# ---------------------------------------------------------------------------
# 1. Exact Graph Primitives
# ---------------------------------------------------------------------------

def make_Hn(n):
    """
    Construct H_n = cone(B_n), where B_n = K_{n,n} - M.
    Vertices:
      'c'             : cone apex
      ('x', i, 0)     : X-part vertices, i in 1..n   (port a = ('x', 1, 0))
      ('x', i, 1)     : Y-part vertices, i in 1..n   (port b = ('x', 1, 1))
    """
    verts = ['c'] + [('x', i, bit) for i in range(1, n + 1) for bit in (0, 1)]
    adj = {v: set() for v in verts}
    for i in range(1, n + 1):
        for bit in (0, 1):
            u = ('x', i, bit)
            adj['c'].add(u)
            adj[u].add('c')
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if i != j:
                u = ('x', i, 0)
                v = ('x', j, 1)
                adj[u].add(v)
                adj[v].add(u)
    return verts, adj


def tau_Hn(v):
    if v == 'c':
        return 'c'
    _, i, bit = v
    return ('x', i, 1 - bit)


def is_connected(verts, adj):
    if not verts:
        return True
    seen = {verts[0]}
    q = deque([verts[0]])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                q.append(w)
    return len(seen) == len(verts)


def is_proper_coloring(adj, col):
    for u, nbrs in adj.items():
        cu = col[u]
        for w in nbrs:
            if col[w] == cu:
                return False, (u, w)
    return True, None


def exact_chromatic_number(verts, adj, max_k=None):
    """Exact chromatic number via backtracking with DSATUR-style ordering."""
    # Check for self-loops first
    for u in verts:
        if u in adj[u]:
            return None  # uncolorable (self-loop)
    if max_k is None:
        max_k = len(verts)

    # Order vertices by degree descending
    order = sorted(verts, key=lambda v: -len(adj[v]))
    idx = {v: i for i, v in enumerate(order)}
    n = len(order)
    nbrs_idx = [[idx[w] for w in adj[order[i]]] for i in range(n)]

    def can_color(k):
        colors = [-1] * n
        # Symmetry break on first vertex
        colors[0] = 0

        def bt(assigned_count, max_used):
            if assigned_count == n:
                return True
            # Choose unassigned vertex with max saturation (most distinct neighbor colors)
            best_v = -1
            best_sat = -1
            best_deg = -1
            for v in range(n):
                if colors[v] == -1:
                    used = set()
                    for w in nbrs_idx[v]:
                        if colors[w] != -1:
                            used.add(colors[w])
                    sat = len(used)
                    deg = len(nbrs_idx[v])
                    if sat > best_sat or (sat == best_sat and deg > best_deg):
                        best_sat = sat
                        best_deg = deg
                        best_v = v
            forbidden = {colors[w] for w in nbrs_idx[best_v] if colors[w] != -1}
            limit = min(k, max_used + 2)
            for c in range(limit):
                if c not in forbidden:
                    colors[best_v] = c
                    if bt(assigned_count + 1, max(max_used, c)):
                        return True
                    colors[best_v] = -1
            return False

        return bt(1, 0)

    for k in range(1, max_k + 1):
        if can_color(k):
            return k
    return None


def enumerate_automorphisms(verts, adj):
    """
    Exact enumeration of ALL graph automorphisms of (verts, adj) via backtracking
    with degree filtering.
    """
    deg = {v: len(adj[v]) for v in verts}
    order = sorted(verts, key=lambda v: (-deg[v], str(v)))
    by_deg = {}
    for v in verts:
        by_deg.setdefault(deg[v], []).append(v)

    mapping = {}
    used = set()
    auts = []

    def bt(pos):
        if pos == len(order):
            auts.append(dict(mapping))
            return
        u = order[pos]
        # Candidate images must have same degree and match adjacencies to already mapped vertices
        for cand in by_deg[deg[u]]:
            if cand in used:
                continue
            ok = True
            for prev_pos in range(pos):
                pu = order[prev_pos]
                pc = mapping[pu]
                if (pu in adj[u]) != (pc in adj[cand]):
                    ok = False
                    break
            if ok:
                mapping[u] = cand
                used.add(cand)
                bt(pos + 1)
                used.remove(cand)
                del mapping[u]

    bt(0)
    return auts


def quotient_by_automorphism(verts, adj, gamma):
    """
    Build quotient graph G / <gamma> (preserving self-loops if an orbit has an internal edge).
    """
    unvisited = set(verts)
    orb_id = {}
    orbits = []
    while unvisited:
        v = next(iter(unvisited))
        orb = []
        cur = v
        while cur not in orb:
            orb.append(cur)
            cur = gamma[cur]
        oid = len(orbits)
        orbits.append(orb)
        for x in orb:
            orb_id[x] = oid
            unvisited.remove(x)

    q_verts = list(range(len(orbits)))
    q_adj = {i: set() for i in q_verts}
    for u in verts:
        ou = orb_id[u]
        for w in adj[u]:
            ow = orb_id[w]
            q_adj[ou].add(ow)
            q_adj[ow].add(ou)
    return q_verts, q_adj, orbits


def is_complete_graph(verts, adj):
    k = len(verts)
    for u in verts:
        if u in adj[u]:
            return False
        if len(adj[u]) != k - 1:
            return False
    return True


# ---------------------------------------------------------------------------
# 2. Finite Depth-D Ball Fragment of G_n
# ---------------------------------------------------------------------------

def build_Gn_fragment(n, depth=3):
    """
    Build a finite tree fragment T of T_3:
      - A root node 'r' (height 0), its parent 'p' (height +1), and grandparent 'gp' (height +2)
        plus sibling 's' of 'r' (height 0) so 'p' has full degree too;
      - Complete binary subtree below 'r' down to depth `depth` (nodes labeled by bitstrings
        '', '0', '1', '00', ..., length <= depth) AND below 's' down to depth 1.
    Actually simpler and cleaner: build a complete rooted binary tree of depth `depth + 1`,
    with root R at depth 0, and every internal node at depth 1..depth-1 has:
      - 1 parent (out-neighbor),
      - 2 children (in-neighbors),
    so EVERY gadget at depth 1..depth-1 has its EXACT infinite-graph neighborhood and degree!
    """
    # Tree nodes: bitstrings of length 0..depth+1
    tree_nodes = ['']
    for d in range(1, depth + 2):
        for bits in itertools.product('01', repeat=d):
            tree_nodes.append(''.join(bits))

    parent = {}
    children = {v: [] for v in tree_nodes}
    for v in tree_nodes:
        if v != '':
            p = v[:-1]
            parent[v] = p
            children[p].append(v)

    # Ensure deterministic child ordering: child0 = v+'0', child1 = v+'1'
    for v in tree_nodes:
        children[v].sort()

    # Build G_n on tree_nodes
    h_verts, h_adj = make_Hn(n)
    g_verts = []
    g_adj = {}
    for v in tree_nodes:
        for hv in h_verts:
            gv = (v, hv)
            g_verts.append(gv)
            g_adj[gv] = set()

    # Internal edges
    for v in tree_nodes:
        for hv in h_verts:
            for hw in h_adj[hv]:
                g_adj[(v, hv)].add((v, hw))

    # External edges: for each u -> p (u is child of p):
    #   if u == p+'0': c_u -- a_p = (p, ('x', 1, 0))
    #   if u == p+'1': c_u -- b_p = (p, ('x', 1, 1))
    for v in tree_nodes:
        if children[v]:
            u0, u1 = children[v]
            e0 = ((u0, 'c'), (v, ('x', 1, 0)))
            e1 = ((u1, 'c'), (v, ('x', 1, 1)))
            for x, y in (e0, e1):
                g_adj[x].add(y)
                g_adj[y].add(x)

    interior_nodes = [v for v in tree_nodes if 1 <= len(v) <= depth]
    return tree_nodes, parent, children, interior_nodes, g_verts, g_adj


# ---------------------------------------------------------------------------
# 3. Main Audit Suite
# ---------------------------------------------------------------------------

def run_audit():
    print("=" * 72)
    print("ABRISHAMI-ESPERET-GIOCANTI-HAMANN-KNAPPE-MOLLER pro:pc2 VERIFIER")
    print("=" * 72)

    all_passed = True

    def check(cond, msg):
        nonlocal all_passed
        status = "PASS" if cond else "FAIL"
        print(f"  [{status}] {msg}")
        if not cond:
            all_passed = False

    # -----------------------------------------------------------------------
    # TEST SUITE A: Gadget H_n exact structure & Aut(H_n) for n = 3, 4, 5, 6
    # -----------------------------------------------------------------------
    print("\n--- SUITE A: Gadget H_n structure, chi(H_n), and exact Aut(H_n) ---")
    for n in (3, 4, 5, 6):
        verts, adj = make_Hn(n)
        b_verts = [v for v in verts if v != 'c']
        b_adj = {v: adj[v] - {'c'} for v in b_verts}

        check(len(verts) == 2 * n + 1, f"n={n}: |V(H_n)| = {len(verts)} == {2*n+1}")
        check(is_connected(b_verts, b_adj), f"n={n}: B_n = K_{{{n},{n}}}-M is connected")

        chi_hn = exact_chromatic_number(verts, adj, max_k=4)
        check(chi_hn == 3, f"n={n}: exact chi(H_n) = {chi_hn} == 3")

        # Full Aut(H_n) enumeration
        auts = enumerate_automorphisms(verts, adj)
        expected_aut_size = 2 * math_factorial(n)
        check(len(auts) == expected_aut_size,
              f"n={n}: |Aut(H_n)| = {len(auts)} == 2*{n}! = {expected_aut_size}")

        # Filter boundary-swapping automorphisms: fix c, swap a=('x',1,0) <-> b=('x',1,1)
        a, b = ('x', 1, 0), ('x', 1, 1)
        swap_auts = [g for g in auts if g['c'] == 'c' and g[a] == b and g[b] == a]
        expected_swap = math_factorial(n - 1)
        check(len(swap_auts) == expected_swap,
              f"n={n}: |{{gamma in Aut(H_n) : c->c, a<->b}}| = {len(swap_auts)} == ({n}-1)! = {expected_swap}")

        # Adversarial check over EVERY SINGLE boundary-swapping automorphism!
        loopless_count = 0
        tau_found = False
        all_non_id_have_edge_witness = True
        for g in swap_auts:
            # Verify bipartition swap X <-> Y and paired permutation sigma
            swaps_XY = all(g[('x', i, 0)][2] == 1 and g[('x', i, 1)][2] == 0 for i in range(1, n + 1))
            sigma = {i: g[('x', i, 0)][1] for i in range(1, n + 1)}
            paired_ok = all(g[('x', i, 1)][1] == sigma[i] for i in range(1, n + 1))
            assert swaps_XY and paired_ok and sigma[1] == 1, f"Lemma 4 structural failure for n={n}"

            is_id = all(sigma[i] == i for i in range(1, n + 1))
            qv, qadj, orbs = quotient_by_automorphism(verts, adj, g)
            has_loop = any(u in qadj[u] for u in qv)

            if is_id:
                tau_found = True
                check(not has_loop, f"n={n}: sigma=id (gamma=tau) quotient is loopless")
                check(len(qv) == n + 1 and is_complete_graph(qv, qadj),
                      f"n={n}: H_n/<tau> is EXACTLY K_{n+1} (|V|={len(qv)})")
                loopless_count += 1
            else:
                # Must have a direct edge x -- g(x)
                edge_witness = any(g[v] in adj[v] for v in verts)
                if not (has_loop and edge_witness):
                    all_non_id_have_edge_witness = False

        check(tau_found and loopless_count == 1,
              f"n={n}: EXACTLY 1 loopless boundary-swapping aut (gamma=tau) among all {len(swap_auts)}")
        check(all_non_id_have_edge_witness,
              f"n={n}: ALL {len(swap_auts)-1} non-identity sigma have direct edge witness x -- gamma(x)")

        # Check ALL subgroups of Aut(H_n) containing ANY boundary-swapping element:
        # Since any coloring invariant under a subgroup Sigma is invariant under its element gamma,
        # if gamma != tau -> self-loop (uncolorable); if gamma == tau -> quotient is a quotient of K_{n+1},
        # hence requires >= n+1 colors (or has self-loop if another element merges vertices of K_{n+1})!
        # Let's explicitly check that no pair (gamma=tau, other aut h) can reduce chi below n+1!
        # (Any further identification on K_{n+1} creates a self-loop!)
        tau_map = {v: tau_Hn(v) for v in verts}
        extra_ok = True
        for h in auts:
            # Build orbits of <tau, h>
            parent_uf = {v: v for v in verts}
            def find(x):
                while parent_uf[x] != x:
                    parent_uf[x] = parent_uf[parent_uf[x]]
                    x = parent_uf[x]
                return x
            def union(x, y):
                rx, ry = find(x), find(y)
                if rx != ry:
                    parent_uf[rx] = ry
            for v in verts:
                union(v, tau_map[v])
                union(v, h[v])
            # Check if quotient has a loop or is K_{n+1}
            has_loop = any(find(u) == find(w) for u in verts for w in adj[u])
            num_orbs = len({find(v) for v in verts})
            if not has_loop and num_orbs != n + 1:
                extra_ok = False
        check(extra_ok,
              f"n={n}: ALL 2-gen subgroups <tau, h> <= Aut(H_n) either have a loop or quotient K_{n+1}")

    # -----------------------------------------------------------------------
    # TEST SUITE B: Finite Depth-3 Ball of G_n: Degrees, Rigidity, chi=3, Periodic (n+1)-coloring
    # -----------------------------------------------------------------------
    print("\n--- SUITE B: G_n depth-3 fragments: rigidity, chi=3, periodic (n+1)-coloring & lifts ---")
    for n in (3, 4, 5, 6):
        tree_nodes, parent, children, interior_nodes, g_verts, g_adj = build_Gn_fragment(n, depth=3)

        # 1. Check degree classes and canonical orientation recovery on ALL interior gadgets
        deg_ok = True
        orient_ok = True
        gadget_rec_ok = True
        C_set = {(v, 'c') for v in tree_nodes}
        P_set = {(v, ('x', 1, bit)) for v in tree_nodes for bit in (0, 1)}
        N_set = {(v, ('x', i, bit)) for v in tree_nodes for i in range(2, n + 1) for bit in (0, 1)}

        for v in interior_nodes:
            # Exact degrees
            if len(g_adj[(v, 'c')]) != 2 * n + 1:
                deg_ok = False
            for bit in (0, 1):
                if len(g_adj[(v, ('x', 1, bit))]) != n + 1:
                    deg_ok = False
            for i in range(2, n + 1):
                for bit in (0, 1):
                    if len(g_adj[(v, ('x', i, bit))]) != n:
                        deg_ok = False

            # Canonical orientation on each own port of v
            for bit, child_idx in ((0, 0), (1, 1)):
                port = (v, ('x', 1, bit))
                c_nbrs = [w for w in g_adj[port] if w in C_set]
                n_nbrs = [w for w in g_adj[port] if w in N_set]
                if len(c_nbrs) != 2 or len(n_nbrs) != n - 1:
                    orient_ok = False
                else:
                    owner = (v, 'c')
                    child_c = (children[v][child_idx], 'c')
                    common_owner = sum(1 for x in n_nbrs if x in g_adj[owner])
                    common_child = sum(1 for x in n_nbrs if x in g_adj[child_c])
                    if not (set(c_nbrs) == {owner, child_c} and common_owner == n - 1 and common_child == 0):
                        orient_ok = False

            # Canonical gadget recovery from c_v
            cv = (v, 'c')
            non_port_nbrs = {w for w in g_adj[cv] if w in N_set}
            own_ports = {p for p in g_adj[cv] if p in P_set and any(x in g_adj[p] for x in non_port_nbrs)}
            recovered = {cv} | non_port_nbrs | own_ports
            true_gadget = {(v, hv) for hv in make_Hn(n)[0]}
            if recovered != true_gadget:
                gadget_rec_ok = False

        check(deg_ok, f"n={n}: exact interior degrees (center={2*n+1}, port={n+1}, non-port={n})")
        check(orient_ok, f"n={n}: canonical orientation recovery (owner common N-nbrs={n-1}, child=0)")
        check(gadget_rec_ok, f"n={n}: canonical gadget H_n^(v) recovery on all {len(interior_nodes)} interior vertices")

        # 2. Explicit 3-coloring on ENTIRE depth-3 fragment
        col3 = {}
        for v in tree_nodes:
            col3[(v, 'c')] = 0
            for i in range(1, n + 1):
                col3[(v, ('x', i, 0))] = 1
                col3[(v, ('x', i, 1))] = 2
        ok3, bad3 = is_proper_coloring(g_adj, col3)
        check(ok3, f"n={n}: explicit 3-coloring valid on ALL edges of depth-3 fragment (|V|={len(g_verts)})")

        # 3. Explicit periodic (n+1)-coloring on ENTIRE depth-3 fragment
        col_per = {}
        for v in tree_nodes:
            col_per[(v, 'c')] = 0
            for i in range(1, n + 1):
                col_per[(v, ('x', i, 0))] = i
                col_per[(v, ('x', i, 1))] = i
        okp, badp = is_proper_coloring(g_adj, col_per)
        check(okp and len(set(col_per.values())) == n + 1,
              f"n={n}: explicit periodic ({n+1})-coloring valid on ALL edges of depth-3 fragment")

        # 4. Lift homomorphism h -> h_hat and cocycle law verification on tree automorphisms
        # Define several tree automorphisms of the finite rooted binary tree T:
        #   h_swap(u): swap the two subtrees below node u
        def make_tree_swap(target_nodes):
            # Flip bit at position len(u) for all nodes strictly below u, for each u in target_nodes
            def h(v):
                cur = v
                for u in target_nodes:
                    if cur.startswith(u) and len(cur) > len(u):
                        k = len(u)
                        flipped = '1' if cur[k] == '0' else '0'
                        cur = cur[:k] + flipped + cur[k+1:]
                return cur
            return h

        def lift_aut(h):
            """Construct h_hat using the exact rule in Section 6."""
            h_hat = {}
            for v in tree_nodes:
                hv = h(v)
                if children[v]:
                    # Check if h maps first child v+'0' to first child hv+'0'
                    flips = (h(v + '0') != hv + '0')
                else:
                    flips = False
                for w in make_Hn(n)[0]:
                    mapped_w = tau_Hn(w) if flips else w
                    h_hat[(v, w)] = (hv, mapped_w)
            return h_hat

        h1 = make_tree_swap(['', '0'])
        h2 = make_tree_swap(['0', '1', '01'])
        h12 = lambda v: h1(h2(v))

        hat1 = lift_aut(h1)
        hat2 = lift_aut(h2)
        hat12 = lift_aut(h12)

        # Verify graph automorphism, color preservation, and group homomorphism hat(h1 o h2) == hat(h1) o hat(h2)
        aut_ok = True
        col_pres_ok = True
        cocycle_ok = True
        for hat in (hat1, hat2, hat12):
            if len(set(hat.values())) != len(g_verts):
                aut_ok = False
            for u in g_verts:
                if col_per[hat[u]] != col_per[u]:
                    col_pres_ok = False
                mapped_nbrs = {hat[w] for w in g_adj[u]}
                if mapped_nbrs != g_adj[hat[u]]:
                    aut_ok = False
        for u in g_verts:
            if hat1[hat2[u]] != hat12[u]:
                cocycle_ok = False

        check(aut_ok, f"n={n}: lifted maps h_hat are exact graph automorphisms of G_n fragment")
        check(col_pres_ok, f"n={n}: lifted maps h_hat preserve the ({n+1})-coloring c")
        check(cocycle_ok, f"n={n}: cocycle/homomorphism law hat(h1 o h2) == hat(h1) o hat(h2) holds identically")

        # 5. Also verify a HYPERBOLIC-style upward shift on a subtree (mapping subtree at '0' onto root '')
        # Maps every node '0'+s (len(s) <= depth) to s (inducing shift of height +1)
        sub_nodes = [v for v in tree_nodes if v.startswith('0')]
        shift_ok = True
        shift_col_ok = True
        for v in sub_nodes:
            hv = v[1:]  # shift up by 1
            # Ordering is preserved everywhere (v+'0' -> hv+'0')
            for w in make_Hn(n)[0]:
                u_gv = (v, w)
                img_gv = (hv, w)
                if col_per[img_gv] != col_per[u_gv]:
                    shift_col_ok = False
                for nb in g_adj[u_gv]:
                    if nb[0] in sub_nodes:
                        if (nb[0][1:], nb[1]) not in g_adj[img_gv]:
                            shift_ok = False
        check(shift_ok and shift_col_ok,
              f"n={n}: upward height-shift lift preserves adjacency and ({n+1})-coloring")

    # -----------------------------------------------------------------------
    # TEST SUITE C: Local Fragment Full Automorphism Rigidity Check (n=3)
    # -----------------------------------------------------------------------
    print("\n--- SUITE C: Full Aut check on small symmetric 3-gadget fragment (n=3) ---")
    # Build v with its two children u0, u1 (no extra leaves), and attach a unique degree-1 marker
    # ONLY to c_v's parent port? Even better: just take the 3-gadget induced subgraph on {root, '0', '1'}
    # and check what Aut does! Note c_0 and c_1 have degree 7 (6+1), while c_root has degree 6 (missing parent),
    # so add one dummy parent vertex 'P' adjacent to c_root (deg(P)=1, deg(c_root)=7)!
    # Still, leaves u0, u1 lack children so their ports have deg 3 instead of 4.
    # Instead, build the 7-gadget fragment (depth 2: root, 2 children, 4 grandchildren) + parent stub P
    # attached to c_root, and verify via exact backtracking that EVERY aut fixes c_root and maps
    # root's gadget to itself and preserves the orientation root <- {0, 1}!
    n = 3
    h_verts, h_adj = make_Hn(n)
    # Build the 3-gadget fragment {root, '0', '1'} + P_STUB + 4 leaf stubs at ports of '0','1',
    # giving EVERY vertex of root, '0', '1' its EXACT infinite-graph degree (7, 4, 3)!
    fg2_verts = ['P_STUB', 'L00', 'L01', 'L10', 'L11'] + [(v, hv) for v in ['', '0', '1'] for hv in h_verts]
    fg2_adj = {x: set() for x in fg2_verts}
    for v in ['', '0', '1']:
        for hv in h_verts:
            for hw in h_adj[hv]:
                fg2_adj[(v, hv)].add((v, hw))
    for x, y in [
        ('P_STUB', ('', 'c')),
        (('0', 'c'), ('', ('x', 1, 0))),
        (('1', 'c'), ('', ('x', 1, 1))),
        ('L00', ('0', ('x', 1, 0))),
        ('L01', ('0', ('x', 1, 1))),
        ('L10', ('1', ('x', 1, 0))),
        ('L11', ('1', ('x', 1, 1))),
    ]:
        fg2_adj[x].add(y)
        fg2_adj[y].add(x)

    fg2_auts = enumerate_automorphisms(fg2_verts, fg2_adj)
    # Expected: root swap (2) * S_2 (2) * child0 (swap 2 * S_2 2 = 4) * child1 (4) = 64!
    check(len(fg2_auts) == 64, f"n=3 3-gadget exact-degree ball: |Aut| = {len(fg2_auts)} == 64 (no hidden auts!)")
    root_fixed = all(g[('', 'c')] == ('', 'c') for g in fg2_auts)
    children_preserved = all({g[('0', 'c')], g[('1', 'c')]} == {('0', 'c'), ('1', 'c')} for g in fg2_auts)
    gadget_stabilized = all({g[('', hv)] for hv in h_verts} == {('', hv) for hv in h_verts} for g in fg2_auts)
    check(root_fixed and children_preserved and gadget_stabilized,
          "n=3 3-gadget exact-degree ball: EVERY aut fixes c_root, preserves {c_0, c_1}, stabilizes H_3^(root)")

    # -----------------------------------------------------------------------
    # TEST SUITE D: 7 RED-BEAM CONTROLS (Positive + Negative Controls)
    # -----------------------------------------------------------------------
    print("\n--- SUITE D: 7 Red-Beam Positive & Negative Controls ---")

    # Control 1 (Positive): n=3 recovers Abrishami et al. tw5.pdf W_7 gadget
    v3, a3 = make_Hn(3)
    b3_v = [v for v in v3 if v != 'c']
    b3_a = {v: a3[v] - {'c'} for v in b3_v}
    # Check B_3 is 6-cycle (2-regular connected on 6 vertices) and dist(a, b) == 3
    is_c6 = len(b3_v) == 6 and all(len(b3_a[v]) == 2 for v in b3_v) and is_connected(b3_v, b3_a)
    # BFS dist from ('x',1,0) to ('x',1,1) in B_3
    dist = {('x', 1, 0): 0}
    q = deque([('x', 1, 0)])
    while q:
        u = q.popleft()
        for w in b3_a[u]:
            if w not in dist:
                dist[w] = dist[u] + 1
                q.append(w)
    check(is_c6 and dist[('x', 1, 1)] == 3,
          f"Control 1 (Positive): H_3 = cone(C_6) = W_7 with antipodal ports dist(a,b)={dist[('x',1,1)]}==3 (matches tw5.pdf!)")

    # Control 2 (Negative): n=2 degenerate case -> B_2 disconnected, chi(H_2/<tau>) = 3 == chi(H_2) (no gap!)
    v2, a2 = make_Hn(2)
    b2_v = [v for v in v2 if v != 'c']
    b2_a = {v: a2[v] - {'c'} for v in b2_v}
    qv2, qa2, _ = quotient_by_automorphism(v2, a2, {v: tau_Hn(v) for v in v2})
    chi_q2 = exact_chromatic_number(qv2, qa2)
    check((not is_connected(b2_v, b2_a)) and chi_q2 == 3,
          f"Control 2 (Negative n=2): B_2 is DISCONNECTED and chi(H_2/<tau>)={chi_q2} == chi(H_2)=3 (no gap)")

    # Control 3 (Negative): Unimodular 2-ended line (no swap) -> chi_per drops to 3!
    # Build a 6-cycle of copies of H_5 glued in a ring c_i -- a_{i+1 mod 6} (finite quotient of 2-ended line P_infty)
    # Every edge is c_i -- a_{i+1}, so translational shift i -> i+1 preserves the 3-coloring!
    n_c3 = 5
    hv5, ha5 = make_Hn(n_c3)
    ring_v = [(k, w) for k in range(6) for w in hv5]
    ring_a = {u: set() for u in ring_v}
    for k in range(6):
        for w in hv5:
            for z in ha5[w]:
                ring_a[(k, w)].add((k, z))
        # Connect c_k to a_{(k+1)%6}
        x, y = (k, 'c'), ((k + 1) % 6, ('x', 1, 0))
        ring_a[x].add(y)
        ring_a[y].add(x)
    col3_ring = {(k, w): (0 if w == 'c' else (1 if w[2] == 0 else 2)) for k, w in ring_v}
    ok_r3, _ = is_proper_coloring(ring_a, col3_ring)
    # Shift automorphism (k, w) -> ((k+1)%6, w) preserves edges AND col3_ring!
    shift_pres = all(col3_ring[((k + 1) % 6, w)] == col3_ring[(k, w)] for k, w in ring_v)
    check(ok_r3 and shift_pres,
          "Control 3 (Negative — no-swap line/ring): translation-periodic proper 3-coloring exists (chi_per drops 6 -> 3)")

    # Control 4 (Negative): Partial swap / single merge a = b ONLY gives chi = 4 (NOT n+1), and is NOT in Aut(H_n)!
    c4_ok = True
    for n in (3, 4, 5, 6):
        vn, an = make_Hn(n)
        # Map that swaps ONLY pair 1 (a <-> b) and fixes all other vertices
        partial = {v: v for v in vn}
        partial[('x', 1, 0)] = ('x', 1, 1)
        partial[('x', 1, 1)] = ('x', 1, 0)
        # Verify NOT an automorphism: ('x',1,0) ~ ('x',2,1), but partial(('x',1,0))=('x',1,1) NOT ~ ('x',2,1)
        is_aut_partial = all((partial[w] in an[partial[u]]) for u in vn for w in an[u])
        # Build quotient H_n / (a = b)
        qm_v, qm_a, _ = quotient_by_automorphism(vn, an, partial)
        chi_merge = exact_chromatic_number(qm_v, qm_a)
        if is_aut_partial or chi_merge != 4:
            c4_ok = False
    check(c4_ok,
          "Control 4 (Negative — single merge a=b): NOT in Aut(H_n) and chi(H_n/(a=b)) == 4 for all n=3..6")

    # Control 5 (Negative): Replace B_n = K_{n,n}-M with full K_{n,n} -> a ~ b -> self-loop under swap!
    n_c5 = 4
    v5, a5 = make_Hn(n_c5)
    # Add back matching edges x_i^0 -- x_i^1
    for i in range(1, n_c5 + 1):
        u, w = ('x', i, 0), ('x', i, 1)
        a5[u].add(w)
        a5[w].add(u)
    qv5, qa5, _ = quotient_by_automorphism(v5, a5, {v: tau_Hn(v) for v in v5})
    has_loop_c5 = any(u in qa5[u] for u in qv5)
    check(has_loop_c5,
          "Control 5 (Negative — K_{4,4} instead of crown): swap inverts matching edge -> self-loop (no periodic coloring)")

    # Control 6 (Negative): Non-identity pair permutation sigma=(2 3) in Aut(H_n) -> monochromatic edge contradiction!
    c6_ok = True
    for n in (3, 4, 5, 6):
        vn, an = make_Hn(n)
        def g_sig(v):
            if v == 'c':
                return 'c'
            _, i, bit = v
            if i == 2:
                i = 3
            elif i == 3:
                i = 2
            return ('x', i, 1 - bit)
        g_map = {v: g_sig(v) for v in vn}
        is_aut = all((g_map[w] in an[g_map[u]]) for u in vn for w in an[u])
        has_edge_w = g_map[('x', 2, 0)] in an[('x', 2, 0)]  # ('x',2,0) -- ('x',3,1)
        if not (is_aut and has_edge_w):
            c6_ok = False
    check(c6_ok,
          "Control 6 (Negative — sigma=(2 3)): IS in Aut(H_n) fixing c & swapping a<->b, forces edge x_2^0 -- g(x_2^0)=x_3^1")

    # Control 7 (Negative): Disconnected bipartite base B' = (K_{2,2}-M_2) + (K_{3,3}-M_3) breaks forced swap!
    # Cone over disconnected crown B_2 + B_3 (11 vertices total): swapping a<->b in B_2 component allows
    # fixing B_3 component identically, giving quotient chi = 3 (NOT 6)!
    v7 = ['c'] + [('A', i, b) for i in (1, 2) for b in (0, 1)] + [('B', i, b) for i in (1, 2, 3) for b in (0, 1)]
    a7 = {v: set() for v in v7}
    for v in v7:
        if v != 'c':
            a7['c'].add(v)
            a7[v].add('c')
    for comp, sz in (('A', 2), ('B', 3)):
        for i in range(1, sz + 1):
            for j in range(1, sz + 1):
                if i != j:
                    u, w = (comp, i, 0), (comp, j, 1)
                    a7[u].add(w)
                    a7[w].add(u)
    # Automorphism swapping A-component via tau_A and fixing B-component identically!
    g7 = {}
    for v in v7:
        if v == 'c':
            g7[v] = 'c'
        elif v[0] == 'A':
            g7[v] = ('A', v[1], 1 - v[2])
        else:
            g7[v] = v
    is_aut7 = all((g7[w] in a7[g7[u]]) for u in v7 for w in a7[u])
    qv7, qa7, _ = quotient_by_automorphism(v7, a7, g7)
    chi_q7 = exact_chromatic_number(qv7, qa7)
    check(is_aut7 and chi_q7 == 3,
          f"Control 7 (Negative — disconnected B'): valid aut swaps a<->b while fixing B-part -> quotient chi={chi_q7} < 6!")

    print("\n" + "=" * 72)
    print(f"OVERALL CLEAN-ROOM AUDIT RESULT: {'ALL CHECKS PASSED' if all_passed else 'FAILURES DETECTED'}")
    print("=" * 72)
    return 0 if all_passed else 1


def math_factorial(k):
    res = 1
    for i in range(2, k + 1):
        res *= i
    return res


if __name__ == "__main__":
    sys.exit(run_audit())
