# Disproof of Problem `pro:pc2`: Unbounded Periodic Chromatic Number at χ = 3

**Target:** Problem `pro:pc2`, Section 4.1, in Tara Abrishami, Louis Esperet, Ugo Giocanti, Matthias Hamann, Paul Knappe, and Rögnvaldur G. Möller, *Periodic colorings and orientations in infinite graphs*, *Combinatorial Theory* **5**(4) (2025), Paper No. 5, DOI `10.5070/C65465671`, `arXiv:2411.01951v3`.

**Verbatim problem statement (Section 4.1):**

> Is there a function $`f`$ such that every locally finite graph $`G`$ with a periodic proper vertex-coloring has a periodic proper vertex-coloring with $`f(\chi(G))`$ colors?

**Answer: NO.** For every integer $`n \ge 3`$ there is a connected, locally finite, quasi-transitive graph $`G_n`$ satisfying

```math
\chi(G_n) = 3, \qquad \chi_{\mathrm{per}}(G_n) = n + 1.
```

Consequently, for any proposed function $`f : \mathbb{N} \to \mathbb{N}`$, choose $`n \ge \max\{3, f(3)\}`$ (or take any $`n \ge f(3)`$ with $`n \ge 3`$). Then $`G_n`$ admits a periodic proper coloring (using $`n + 1`$ colors), yet has no periodic proper coloring with $`f(3)`$ colors, since $`\chi_{\mathrm{per}}(G_n) = n + 1 > f(3)`$. Hence Problem `pro:pc2` is **disproved**.

The family sharpens and generalizes exactly the paper's $`\chi = 3`$, $`\chi_{\mathrm{per}} = 4`$ gadget (the wheel $`W_7 = \mathrm{cone}(C_6)`$): the member $`G_3`$ is vertex-for-vertex, edge-for-edge, and color-for-color identical to the Section 4.1 gadget of the paper.

---

## 1. The finite gadget $`H_n`$

Fix $`n \ge 3`$. Let $`K_n`$ have vertex set $`\{1, \dots, n\}`$, and let $`B_n`$ be the bipartite double cover of $`K_n`$:

```math
V(B_n) = \{x_i^0, x_i^1 : 1 \le i \le n\}, \qquad
x_i^a x_j^b \in E(B_n) \iff a \ne b \text{ and } i \ne j.
```

Equivalently, $`B_n = K_{n,n} - M`$, the crown graph, with bipartition $`X = \{x_i^0\}`$ and $`Y = \{x_i^1\}`$ and missing perfect matching $`x_i^0 x_i^1`$. For $`n \ge 3`$, $`B_n`$ is connected bipartite with unique bipartition $`\{X, Y\}`$.

Let $`H_n`$ be the cone over $`B_n`$: add a vertex $`c`$ adjacent to every vertex of $`B_n`$. Then $`H_n`$ has $`2n + 1`$ vertices. Mark the **ports**

```math
a := x_1^0, \qquad b := x_1^1, \qquad c := c.
```

Define the deck involution $`\tau`$ of $`H_n`$ by

```math
\tau(c) = c, \qquad \tau(x_i^0) = x_i^1, \qquad \tau(x_i^1) = x_i^0 \quad (1 \le i \le n).
```

Then $`\tau`$ is an automorphism of $`H_n`$ swapping $`a`$ and $`b`$ and fixing $`c`$.

**Lemma 1.** $`\chi(H_n) = 3`$.

*Proof.* The triangle $`c, x_1^0, x_2^1`$ exists (since $`1 \ne 2`$), so $`\chi(H_n) \ge 3`$. The map $`c \mapsto 0`$, $`x_i^0 \mapsto 1`$, $`x_i^1 \mapsto 2`$ is proper, so $`\chi(H_n) \le 3`$. $`\square`$

---

## 2. The infinite quasi-transitive graph $`G_n`$

Let $`\vec{T} = \vec{T}_3`$ be the unique orientation of the infinite $`3`$-regular tree in which every vertex has out-degree $`1`$ and in-degree $`2`$. Its edges are directed towards the unique end $`\omega`$: every vertex has one out-neighbor (its parent) and two in-neighbors (its children). The automorphism group $`\mathrm{Aut}(\vec{T})`$ fixes $`\omega`$ and acts transitively on $`V(\vec{T})`$.

For each $`v \in V(\vec{T})`$, take a copy $`H_n^{(v)}`$ of $`H_n`$, with ports $`a_v = x_{1,v}^0`$, $`b_v = x_{1,v}^1`$, $`c_v`$. Fix arbitrarily, for every $`v`$, an ordering $`(u_1(v), u_2(v))`$ of its two in-neighbors (children) in $`\vec{T}`$. Define $`G_n`$ by replacing each $`v`$ by $`H_n^{(v)}`$ and, for every $`v \in V(\vec{T})`$, adding the two external edges

```math
c_{u_1(v)}\, a_v, \qquad c_{u_2(v)}\, b_v,
```

where $`u_1(v), u_2(v)`$ are the two in-neighbors of $`v`$. The resulting graph $`G_n`$ is countable, connected, and locally finite.

**Lemma 2.** $`\chi(G_n) = 3`$.

*Proof.* For every $`v`$, color $`H_n^{(v)}`$ by $`c_v \mapsto 0`$, $`x_{i,v}^0 \mapsto 1`$, $`x_{i,v}^1 \mapsto 2`$ (Lemma 1). Every external edge joins $`c_{u}`$ (color $`0`$) to a port $`a_v`$ or $`b_v`$ (color $`1`$ or $`2`$), so it is properly colored. Thus $`G_n`$ is $`3`$-colorable. It contains a triangle inside $`H_n^{(v)}`$, hence $`\chi(G_n) = 3`$. $`\square`$

---

## 3. Quotient recovery of the directed tree $`\vec{T}`$

Let $`C = \{c_v : v \in V(\vec{T})\}`$. The degrees in $`G_n`$ are:

- $`\deg(c_v) = 2n + 1`$ (the $`2n`$ vertices of its own gadget plus one port of its parent);
- every port $`a_v, b_v`$ has degree $`n + 1`$ ($`c_v`$, the $`n - 1`$ non-port vertices of its own gadget, and the center $`c_u`$ of one child);
- every non-port $`x_{i,v}^a`$ ($`i \ge 2`$) has degree $`n`$ ($`c_v`$ and $`n - 1`$ opposite-part vertices of $`B_n^{(v)}`$).

For $`n \ge 3`$ these three numbers are strictly ordered:

```math
n < n + 1 < 2n + 1.
```

Hence every automorphism of $`G_n`$ preserves the three degree classes $`C`$ (centers), $`P`$ (ports), and $`N`$ (non-ports).

Every port $`p \in P`$ is adjacent to exactly two centers: its own center and the center of its unique child. Call two centers **adjacent in $`T_C`$** if they share a port. Each center has exactly three port neighbors (its two own ports plus one port of its parent), so $`T_C`$ is a $`3`$-regular tree on $`C`$, isomorphic to the underlying tree of $`\vec{T}`$.

Moreover the orientation of $`T_C`$ is canonical: in an edge of $`T_C`$ represented by a port $`p`$ and two centers, one center (the **owner**) is adjacent to all $`n - 1`$ non-port neighbors of $`p`$, while the other center is adjacent to none of them. Thus every automorphism of $`G_n`$ induces an orientation-preserving automorphism of $`T_C \cong \vec{T}`$, giving a canonical homomorphism

```math
\rho : \mathrm{Aut}(G_n) \longrightarrow \mathrm{Aut}(\vec{T}).
```

Furthermore, the gadget of a center $`c_v`$ is canonical:

```math
H_n^{(v)} = \{c_v\} \cup \{\text{non-port neighbors of } c_v\} \cup
\{\text{the two port neighbors of } c_v \text{ adjacent to a non-port neighbor of } c_v\}.
```

Here the word **adjacent to** (rather than "owning") records that each port neighbor $`a_v`$ or $`b_v`$ shares $`n - 1 \ge 2`$ non-port neighbors with $`c_v`$, while the parent port of $`c_v`$ shares none. Hence an automorphism fixing $`c_v`$ setwise stabilizes $`H_n^{(v)}`$.

**Lemma 3 (swap lemma).** Let $`\Gamma \le \mathrm{Aut}(\vec{T})`$ act quasi-transitively on $`\vec{T}`$. Then $`\Gamma`$ contains an element $`g`$ that fixes some vertex $`v`$ of $`\vec{T}`$ and swaps the two in-neighbors of $`v`$.

*Proof.* The unique end $`\omega`$ gives an integer-valued Busemann height $`h`$ on $`V(\vec{T})`$, well defined up to an additive constant, such that the out-neighbor of every vertex has height $`h + 1`$ and its two in-neighbors have height $`h - 1`$. For two vertices $`u, w`$, let $`m(u,w)`$ be their first common ancestor on the rays to $`\omega`$; then $`d(u, m(u,w)) = h(m(u,w)) - h(u)`$ and similarly for $`w`$. Hence

```math
d(u, m(u,w)) = d(w, m(u,w)) \iff h(u) = h(w).
```

Thus the equivalence relation $`\sim`$ of the paper ($`u \sim w`$ iff $`u, w`$ are equidistant from their minimum common ancestor) is simply equality of height. Each height class is infinite.

Since $`\Gamma`$ is quasi-transitive, there are finitely many $`\Gamma`$-orbits and they cover the infinitely many vertices of a fixed height class. Hence there are distinct $`u \ne w`$ with $`u \sim w`$ in the same $`\Gamma`$-orbit. Choose $`g \in \Gamma`$ with $`g(u) = w`$. Put $`d = d(u, m(u,w)) = d(w, m(u,w)) \ge 1`$. Because $`g`$ preserves height and ancestor distance, $`g(m(u,w))`$ is an ancestor of $`w`$ at distance $`d`$; an ancestor at distance $`d`$ is unique, so $`g(m(u,w)) = m(u,w) =: v`$. Therefore $`g`$ fixes $`v`$. The directed paths towards $`\omega`$ are $`u \to \cdots \to x_1 \to v`$ and $`w \to \cdots \to x_2 \to v`$, where $`x_1, x_2`$ are the two distinct in-neighbors of $`v`$ on the rays from $`u`$ and $`w`$. Since $`g`$ maps the directed path $`u \to \cdots \to x_1 \to v`$ onto $`w \to \cdots \to x_2 \to v`$, it maps $`x_1`$ to $`x_2`$; since $`v`$ has in-degree $`2`$ and $`x_1 \ne x_2`$, $`g`$ swaps $`x_1`$ and $`x_2`$. $`\square`$

---

## 4. Automorphisms of $`H_n`$ fixing $`c`$ and swapping $`a, b`$

**Lemma 4.** Let $`n \ge 3`$ and let $`\gamma \in \mathrm{Aut}(H_n)`$ satisfy $`\gamma(c) = c`$, $`\gamma(a) = b`$, $`\gamma(b) = a`$. Then there is a permutation $`\sigma \in S_n`$ with $`\sigma(1) = 1`$ such that

```math
\gamma(x_i^0) = x_{\sigma(i)}^1, \qquad \gamma(x_i^1) = x_{\sigma(i)}^0 \qquad (1 \le i \le n).
```

Moreover:

1. if $`\sigma \ne \mathrm{id}`$, then some vertex $`x`$ is adjacent to $`\gamma(x)`$;
2. if $`\sigma = \mathrm{id}`$, then $`\gamma = \tau`$ and $`H_n / \langle \tau \rangle \cong K_{n+1}`$.

*Proof.* The vertex $`c`$ is the unique vertex of degree $`2n`$ in $`H_n`$, so $`\gamma(c) = c`$ and $`\gamma`$ restricts to an automorphism of $`B_n`$. Since $`B_n`$ is connected bipartite ($`n \ge 3`$), $`\gamma`$ either preserves or swaps the bipartition classes $`X, Y`$. As $`\gamma(a) = \gamma(x_1^0) = x_1^1 \in Y`$, it swaps $`X, Y`$. The pairs $`\{x_i^0, x_i^1\}`$ are exactly the non-edges between $`X`$ and $`Y`$, so $`\gamma`$ maps each pair to another pair; hence there is $`\sigma \in S_n`$ with $`\gamma(x_i^0) = x_{\sigma(i)}^1`$ and $`\gamma(x_i^1) = x_{\sigma(i)}^0`$, and $`\gamma(a) = b`$ gives $`\sigma(1) = 1`$.

(1) If $`\sigma(i) \ne i`$, then $`x_i^0`$ is adjacent in $`B_n`$ to $`x_{\sigma(i)}^1`$, precisely because $`i \ne \sigma(i)`$; that is, $`x_i^0`$ is adjacent to $`\gamma(x_i^0)`$.

(2) If $`\sigma = \mathrm{id}`$, then $`\gamma = \tau`$. Its orbits are $`\{c\}`$ and the $`n`$ pairs $`\{x_i^0, x_i^1\}`$. No pair $`\{x_i^0, x_i^1\}`$ is an edge of $`B_n`$, and every two distinct pairs are completely joined (both $`x_i^0 x_j^1`$ and $`x_i^1 x_j^0`$ are edges for $`i \ne j`$). Hence $`B_n / \tau \cong K_n`$; adding the fixed universal vertex $`c`$ gives $`H_n / \langle \tau \rangle \cong K_{n+1}`$. $`\square`$

---

## 5. Lower bound $`\chi_{\mathrm{per}}(G_n) \ge n + 1`$

Assume that $`G_n`$ has a periodic proper coloring $`c : V(G_n) \to \{1, \dots, k\}`$. By definition

```math
\Gamma := \mathrm{Aut}(G_n, c) = \{\gamma \in \mathrm{Aut}(G_n) : c(\gamma(x)) = c(x) \ \forall x \in V(G_n)\}
```

acts quasi-transitively on $`V(G_n)`$.

The restriction of $`\Gamma`$ to the centers $`C`$ is a subgroup $`\bar{\Gamma} \le \mathrm{Aut}(\vec{T})`$. Since $`C`$ is $`\Gamma`$-invariant, and $`C \cong V(\vec{T})`$ via $`v \mapsto c_v`$, the number of $`\bar{\Gamma}`$-orbits on $`C`$ is finite; hence $`\bar{\Gamma}`$ acts quasi-transitively on $`\vec{T}`$. By Lemma 3 there is $`\gamma \in \Gamma`$ whose induced tree automorphism fixes some vertex $`v`$ of $`\vec{T}`$ and swaps its two in-neighbors. Then $`\gamma`$ fixes the center $`c_v`$ and swaps the two children centers of $`c_v`$. Consequently $`\gamma`$ stabilizes $`H_n^{(v)}`$, fixes its cone vertex $`c_v`$, and swaps its two child-adjacent ports $`a_v, b_v`$. Thus $`\gamma|_{H_n^{(v)}}`$ satisfies the hypotheses of Lemma 4.

If the associated $`\sigma \ne \mathrm{id}`$, Lemma 4(1) gives an edge $`xx' \in E(G_n)`$ with $`x' = \gamma(x)`$. Since $`\gamma`$ is color-preserving, $`c(x) = c(\gamma(x)) = c(x')`$, contradicting that $`c`$ is a proper coloring. Hence $`\sigma = \mathrm{id}`$ and $`\gamma|_{H_n^{(v)}} = \tau`$.

Since $`c`$ is $`\gamma`$-invariant, it is constant on every $`\gamma`$-orbit of $`H_n^{(v)}`$. Therefore it descends to a proper coloring of $`H_n^{(v)} / \langle \tau \rangle \cong K_{n+1}`$. Hence $`k \ge n + 1`$. Thus every periodic proper coloring of $`G_n`$ uses at least $`n + 1`$ colors:

```math
\chi_{\mathrm{per}}(G_n) \ge n + 1.
```

---

## 6. Periodic $`(n+1)`$-coloring: $`\chi_{\mathrm{per}}(G_n) \le n + 1`$

Every lift of an automorphism of $`\vec{T}`$ to $`G_n`$ is constructed below using either $`\mathrm{id}`$ or $`\tau`$ on each gadget; both fix $`c_v`$ and preserve the coloring.

Define $`c : V(G_n) \to \{0, 1, \dots, n\}`$ by, on each gadget $`H_n^{(v)}`$,

```math
c(c_v) = 0, \qquad c(x_{i,v}^0) = c(x_{i,v}^1) = i \quad (1 \le i \le n).
```

This is proper: inside $`H_n^{(v)}`$, the cone vertex has color $`0`$ and all $`B_n`$ vertices have colors in $`\{1, \dots, n\}`$, while $`x_i^a x_j^{1-a} \in E(B_n)`$ forces $`i \ne j`$; external edges join a center $`c_u`$ of color $`0`$ to a port $`x_{1,v}^0`$ or $`x_{1,v}^1`$ of color $`1`$. It uses exactly $`n + 1`$ colors.

It remains to exhibit a quasi-transitive color-preserving subgroup. For any $`h \in \mathrm{Aut}(\vec{T})`$, choose on each vertex $`v`$ the bijection $`\varphi_v : H_n^{(v)} \to H_n^{(h(v))}`$ given by $`\mathrm{id}`$ if $`h`$ maps the first child of $`v`$ to the first child of $`h(v)`$ (relative to the chosen child orderings used to define $`G_n`$), and by $`\tau`$ otherwise. Because $`\tau`$ swaps $`a, b`$, fixes $`c`$, preserves every internal edge of $`H_n`$, and the two children of $`v`$ use the two ports $`a_v, b_v`$, the map $`\{\varphi_v\}_v`$ is an automorphism $`\widehat{h}`$ of $`G_n`$ inducing $`h`$ on $`T_C`$. Both $`\mathrm{id}`$ and $`\tau`$ preserve the coloring ($`\tau`$ swaps $`x_{i,v}^0, x_{i,v}^1`$, which have the same color $`i`$), so $`\widehat{h}`$ is color-preserving.

To make closure explicit, let $`s(h, v) \in \mathbb{Z}/2\mathbb{Z}`$ be the child-order flip bit of $`h`$ at $`v`$ (so $`\varphi_v = \tau^{s(h,v)}`$), with $`s(h,v) \equiv 0 \pmod 2`$ when $`h`$ preserves the ordered child pair at $`v`$ and $`s(h,v) \equiv 1 \pmod 2`$ when it reverses it. The composition law holds identically:

```math
s(h_1 \circ h_2, v) \equiv s(h_1, h_2(v)) + s(h_2, v) \pmod 2
\quad \text{for all } h_1, h_2 \in \mathrm{Aut}(\vec{T}),\ v \in V(\vec{T}).
```

Indeed, $`\varphi_v`$ for the composition is $`\tau^{s(h_1, h_2(v))} \circ \tau^{s(h_2, v)}`$, and $`\tau^2 = \mathrm{id}`$. Consequently

```math
\widehat{h_1 \circ h_2} = \widehat{h_1} \circ \widehat{h_2},
```

so $`h \mapsto \widehat{h}`$ is an exact group homomorphism $`\mathrm{Aut}(\vec{T}) \hookrightarrow \mathrm{Aut}(G_n, c)`$; it is injective because the induced action on centers $`C`$ is $`h`$.

The subgroup $`\{\widehat{h} : h \in \mathrm{Aut}(\vec{T})\}`$ acts transitively on the centers $`C`$ (because $`\mathrm{Aut}(\vec{T})`$ is vertex-transitive). Since the stabilizer in $`\mathrm{Aut}(\vec{T})`$ of a vertex $`v`$ contains an automorphism fixing $`v`$ and swapping its two children, the lift acts as $`\tau`$ on $`H_n^{(v)}`$ and therefore puts $`x_{i,v}^0`$ and $`x_{i,v}^1`$ in the same orbit for every $`i`$. Consequently this color-preserving subgroup has exactly $`n + 1`$ orbits on $`V(G_n)`$: one orbit of centers and one orbit for each index $`i \in \{1, \dots, n\}`$ containing all $`x_{i,v}^0, x_{i,v}^1`$. Thus it acts quasi-transitively, so $`c`$ is periodic and

```math
\chi_{\mathrm{per}}(G_n) \le n + 1.
```

Combining with Section 5:

```math
\boxed{\ \chi(G_n) = 3, \qquad \chi_{\mathrm{per}}(G_n) = n + 1 \quad (n \ge 3).\ }
```

---

## 7. Conclusion

For any function $`f : \mathbb{N} \to \mathbb{N}`$, choose $`n \ge \max\{3, f(3)\}`$. Then $`G_n`$ is a connected, locally finite, quasi-transitive graph admitting a periodic proper coloring (with $`n + 1`$ colors), satisfies $`\chi(G_n) = 3`$, yet has no periodic proper coloring with $`f(3)`$ colors because $`\chi_{\mathrm{per}}(G_n) = n + 1 > f(3)`$. This contradicts the assertion of Problem `pro:pc2`. Hence Problem `pro:pc2` is **disproved**.

**Remark (why a single merge does not suffice).** In any graph $`H`$ with $`\chi(H) = 3`$, identifying two vertices raises the chromatic number by at most $`1`$ (color the identified vertex with a fresh color and the rest with $`3`$ colors), so $`\chi(H_n/(a=b)) \le 4`$; exact enumeration gives $`\chi(H_n/(a=b)) = 4`$ for $`n = 3, 4, 5, 6`$. The unbounded obstruction comes from the **whole deck involution** $`\tau`$, which simultaneously identifies all $`n`$ pairs $`\{x_i^0, x_i^1\}`$, producing $`K_{n+1}`$.

---

## 8. Machine-checked core and exact verification

### 8.1 Standalone zero-Mathlib Lean 4.37.1 formalization

`lean/AbrishamiPeriodicColoring.lean` is a self-contained Lean 4 file (no Mathlib, `set_option autoImplicit false`, `0` warnings, `0` sorrys, `0` custom axioms, `0` `native_decide`) that formalizes the entire combinatorial and algebraic core for **all** $`n \ge 3`$:

- `CrownVert n` (`center`, `side b i`) and exact symmetric irreflexive adjacency `adj n` (`adj_symm`, `adj_irrefl`), with `Decidable (adj n u v)`;
- `color3` proper for all $`n`$ (so $`\chi(H_n) \le 3`$);
- exact degree counts `degH_center : degH n center = 2*n` and `degH_side : degH n (side b i) = n`, then `degG_center = 2*n+1`, `degG_port = n+1`, `degG_nonport = n`, and `degree_separation : n < n+1 ∧ n+1 < 2*n+1 ∧ 2 ≤ n-1` for all $`n \ge 3`$;
- `tau`, orbit projection `orb` and quotient `qAdj` with `qAdj_iff_ne : qAdj n U V ↔ U ≠ V` (so $`H_n/\langle\tau\rangle \cong K_{n+1}`$);
- `colorN1` proper and `tau`-invariant on all of $`H_n`$ (so $`\chi_{\mathrm{per}}(G_n) \le n+1`$);
- `fin_pigeonhole` and the `SwapAut` structure with `SwapAut.id` and `SwapAut.map_adj_iff`; `rigid_swap` proves that any proper coloring invariant under a boundary-swapping automorphism forces $`\sigma = \mathrm{id}`$; `swap_forced_clique` yields the $`n+1`$ pairwise distinct colors; `no_swap_invariant_fin` and `no_tau_invariant_fin` conclude the lower bound;
- `CocycleData.lift_mul` proves the exact $`\mathbb{Z}/2\mathbb{Z}`$-cocycle lift homomorphism law, with the concrete nontrivial `z2Cocycle` and concrete lift checks;
- concrete kernel checks: $`n = 3`$ recovers $`W_7`$ (`(allVerts 3).length = 7`, center degree $`6`$, side degree $`3`$, `degG` values $`7, 4, 3`$, non-adjacency of opposite ports, `qAdj` complete on the $`4`$ quotient vertices), and $`n = 4`$ gives the $`K_5`$ quotient (`(allVerts 4).length = 9`, `colorN1 4` values, `tau` invariance).

The audit result is: `23` public theorems/lemmas checked, `0` warnings, `uninhabited_structures: []`, `verdict: PASS`.

### 8.2 Exact finite verification and Red-Beam controls

`verify/verify_abrishami.py` is an exact integer graph-theoretic verifier (backtracking automorphism enumeration, DSATUR-style exact chromatic numbers, exact quotient/graph checks; no floats) covering $`n = 3, 4, 5, 6`$:

| Check | $`n=3`$ | $`n=4`$ | $`n=5`$ | $`n=6`$ |
|---|---|---|---|---|
| $`\lvert V(H_n)\rvert = 2n+1`$ | 7 | 9 | 11 | 13 |
| exact $`\lvert \mathrm{Aut}(H_n)\rvert = 2 n!`$ | 12 | 48 | 240 | 1440 |
| boundary-swapping automorphisms $`(n-1)!`$ | 2 | 6 | 24 | 120 |
| unique loopless boundary swap ($`\gamma = \tau`$) | yes | yes | yes | yes |
| every non-identity $`\sigma`$ gives an edge joining $`x`$ to $`\gamma(x)`$ | yes | yes | yes | yes |
| $`H_n/\langle\tau\rangle \cong K_{n+1}`$ | $`K_4`$ | $`K_5`$ | $`K_6`$ | $`K_7`$ |
| depth-3 $`G_n`$ fragment: exact degrees, orientation, gadgets | pass | pass | pass | pass |
| explicit $`3`$-coloring and periodic $`(n+1)`$-coloring | pass | pass | pass | pass |
| cocycle lift homomorphism $`\widehat{h_1 \circ h_2} = \widehat{h_1} \circ \widehat{h_2}`$ | pass | pass | pass | pass |

It also verifies the exact-degree $`3`$-gadget ball for $`n=3`$ (`64` automorphisms, every one fixes $`c_{\mathrm{root}}`$, preserves the child centers, and stabilizes $`H_3^{(\mathrm{root})}`$), and passes **7/7 Red-Beam controls**:

1. **Positive ($`n=3`$):** $`H_3 = \mathrm{cone}(C_6) = W_7`$ with antipodal ports at distance $`3`$ in $`B_3`$, matching the paper's Section 4.1 gadget.
2. **Negative ($`n=2`$):** $`B_2`$ is disconnected and $`\chi(H_2/\langle\tau\rangle) = 3 = \chi(H_2)`$ (no gap).
3. **Negative (unimodular ring/line):** gluing $`H_5`$ along a directed ring eliminates the swap and gives a translation-periodic proper $`3`$-coloring ($`\chi_{\mathrm{per}}`$ drops $`6 \to 3`$).
4. **Negative (single merge $`a = b`$):** swapping only pair $`1`$ is not in $`\mathrm{Aut}(H_n)`$ and $`\chi(H_n/(a=b)) = 4`$ for $`n = 3, 4, 5, 6`$.
5. **Negative ($`K_{4,4}`$ instead of crown):** the swap inverts a matching edge, creating a self-loop (no periodic coloring at all).
6. **Negative (non-identity $`\sigma = (2\,3)`$):** a valid boundary-swapping automorphism produces the explicit adjacent pair $`x_2^0`$ and $`\gamma(x_2^0) = x_3^1`$.
7. **Negative (disconnected bipartite base):** a disconnected base admits a boundary swap fixing one component, dropping the quotient chromatic number to $`3 < 6`$ (connectedness of $`B_n`$ is load-bearing).

Run one-command replay:

```bash
bash verify/replay.sh
```

This executes the Python verifier, type-checks the standalone Lean 4 file, and runs the strict Lean audit (`--strict-warnings --require-autoimplicit-false`).
