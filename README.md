# Disproof of Problem `pro:pc2` — Unbounded Periodic Chromatic Number at χ = 3

**Sole human author:** Pranav Bijwe · **License:** MIT (`LICENSE`)  
**Primary source:** Tara Abrishami, Louis Esperet, Ugo Giocanti, Matthias Hamann, Paul Knappe, and Rögnvaldur G. Möller, *Periodic colorings and orientations in infinite graphs*, *Combinatorial Theory* **5**(4) (2025), Paper No. 5, `DOI: 10.5070/C65465671`, `arXiv:2411.01951v3`, Section 4.1, Problem `pro:pc2`.

---

## Main Result

The verbatim problem (Section 4.1 of the paper) asks:

> *Is there a function $`f`$ such that every locally finite graph $`G`$ with a periodic proper vertex-coloring has a periodic proper vertex-coloring with $`f(\chi(G))`$ colors?*

**Answer: NO.** For every integer $`n \ge 3`$ we construct a connected, locally finite, quasi-transitive graph $`G_n`$ with

```math
\chi(G_n) = 3, \qquad \chi_{\mathrm{per}}(G_n) = n + 1.
```

Given any proposed bound $`f : \mathbb{N} \to \mathbb{N}`$, choose $`n \ge \max\{3, f(3)\}`$. Then $`G_n`$ admits a periodic proper coloring (with $`n+1`$ colors) but no periodic proper coloring with $`f(3)`$ colors, since $`\chi_{\mathrm{per}}(G_n) = n+1 > f(3)`$. Thus **no such function $`f`$ exists** and Problem `pro:pc2` is disproved.

The construction generalizes exactly the paper's $`\chi = 3`$, $`\chi_{\mathrm{per}} = 4`$ gadget: the member $`n = 3`$ is the cone over $`C_6 = K_{3,3} - M`$, namely the wheel $`W_7`$, vertex-for-vertex and edge-for-edge identical to the Section 4.1 gadget.

---

## The Construction $`H_n = \mathrm{cone}(K_{n,n} - M)`$ and $`G_n`$

For $`n \ge 3`$, let $`B_n = K_{n,n} - M`$ be the crown graph on $`\{x_i^0, x_i^1 : 1 \le i \le n\}`$, where $`x_i^a`$ is adjacent to $`x_j^b`$ iff $`a \ne b`$ and $`i \ne j`$. Let $`H_n = \mathrm{cone}(B_n)`$ be obtained by adding a universal center $`c`$; it has $`2n+1`$ vertices and $`\chi(H_n) = 3`$ (colors $`c \mapsto 0`$, $`x_i^0 \mapsto 1`$, $`x_i^1 \mapsto 2`$). Mark the ports $`a = x_1^0`$, $`b = x_1^1`$, and let $`\tau`$ exchange $`x_i^0 \leftrightarrow x_i^1`$ for all $`i`$ and fix $`c`$.

To form $`G_n`$, replace each vertex $`v`$ of the unique orientation $`\vec{T}_3`$ of the infinite $`3`$-regular tree with out-degree $`1`$ and in-degree $`2`$ by a copy $`H_n^{(v)}`$, choosing an ordering $`(u_1(v), u_2(v))`$ of the two in-neighbors of $`v`$, and add external edges $`c_{u_1(v)} a_v`$ and $`c_{u_2(v)} b_v`$ for every $`v`$. Then $`G_n`$ is connected, locally finite, quasi-transitive, and $`\chi(G_n) = 3`$.

The exact degrees in $`G_n`$ are:

| Degree class | Representative | Exact degree | Role |
|---|---|---|---|
| Center | $`c_v`$ | $`2n+1`$ | unique top degree class, one per tree vertex |
| Port | $`a_v, b_v`$ | $`n+1`$ | adjacent to two centers and $`n-1`$ non-ports |
| Non-port | $`x_{i,v}^a`$, $`i \ge 2`$ | $`n`$ | adjacent to one center and $`n-1`$ opposite-side vertices |

For every $`n \ge 3`$:

```math
n < n + 1 < 2n + 1, \qquad 2 \le n - 1,
```

so every automorphism of $`G_n`$ preserves the three classes, canonically recovers the oriented tree $`\vec{T}_3`$, and canonically recovers each gadget $`H_n^{(v)}`$ from $`c_v`$.

### Crown-cone family table

| $`n`$ | $`H_n = \mathrm{cone}(K_{n,n} - M)`$ | Base $`B_n`$ | Boundary-swap quotient $`H_n/\langle\tau\rangle`$ | $`\chi(G_n)`$ | $`\chi_{\mathrm{per}}(G_n)`$ | Notes |
|---|---|---|---|---|---|---|
| 3 | $`\mathrm{cone}(C_6) = W_7`$ | $`C_6`$ vertices | $`K_4`$ | 3 | 4 | Recovers paper Section 4.1 gadget; $`\lvert \mathrm{Aut}(H_3)\rvert = 12 = 2\cdot 3!`$ |
| 4 | $`\mathrm{cone}(K_{4,4} - M)`$ | 8 vertices | $`K_5`$ | 3 | 5 | $`\lvert \mathrm{Aut}(H_4)\rvert = 48 = 2\cdot 4!`$ |
| 5 | $`\mathrm{cone}(K_{5,5} - M)`$ | 10 vertices | $`K_6`$ | 3 | 6 | $`\lvert \mathrm{Aut}(H_5)\rvert = 240 = 2\cdot 5!`$ |
| 6 | $`\mathrm{cone}(K_{6,6} - M)`$ | 12 vertices | $`K_7`$ | 3 | 7 | $`\lvert \mathrm{Aut}(H_6)\rvert = 1440 = 2\cdot 6!`$ |
| $`n \ge 7`$ | $`\mathrm{cone}(K_{n,n} - M)`$ | $`2n`$ vertices | $`K_{n+1}`$ | 3 | $`n+1`$ | $`\lvert \mathrm{Aut}(H_n)\rvert = 2n!`$ |

---

## Five-Step Proof Architecture

1. **Gadget $`3`$-coloring.** $`H_n`$ contains a triangle and has the explicit $`3`$-coloring $`c \mapsto 0, x_i^0 \mapsto 1, x_i^1 \mapsto 2`$; gluing along $`\vec{T}_3`$ preserves properness, so $`\chi(G_n) = 3`$.
2. **Degree rigidity and canonical recovery.** $`n < n+1 < 2n+1`$ separates centers, ports, and non-ports; a port has two center neighbors and $`n-1`$ common non-port neighbors with its owner center and none with its child center, so $`G_n`$ canonically determines the oriented tree $`\vec{T}_3`$ and every gadget $`H_n^{(v)}`$.
3. **Swap lemma on $`\vec{T}_3`$.** Busemann height makes the paper's relation $`u \sim w`$ equal to equal height. Quasi-transitivity on an infinite height class yields distinct same-height $`u, w`$ in one orbit; any $`g`$ with $`g(u) = w`$ fixes their common ancestor $`v`$ and swaps the two in-neighbors of $`v`$ (the directed paths $`u \to \cdots \to x_1 \to v`$ and $`w \to \cdots \to x_2 \to v`$).
4. **Rigid swap and lower bound.** Any boundary-swapping $`\gamma \in \mathrm{Aut}(H_n)`$ has the form $`x_i^0 \mapsto x_{\sigma(i)}^1`$, $`x_i^1 \mapsto x_{\sigma(i)}^0`$ with $`\sigma(1) = 1`$. If $`\sigma(i) \ne i`$, then $`x_i^0`$ is adjacent to $`\gamma(x_i^0) = x_{\sigma(i)}^1`$, contradicting color preservation and properness. Hence $`\sigma = \mathrm{id}`$ and $`\gamma = \tau`$, which identifies all $`n`$ pairs and forces a proper coloring of $`H_n/\langle\tau\rangle \cong K_{n+1}`$; therefore $`\chi_{\mathrm{per}}(G_n) \ge n+1`$.
5. **Periodic $`(n+1)`$-coloring and $`\mathbb{Z}/2\mathbb{Z}`$-cocycle lift.** Color $`c(c_v) = 0`$ and $`c(x_{i,v}^0) = c(x_{i,v}^1) = i`$; this is proper. Lifting every $`h \in \mathrm{Aut}(\vec{T}_3)`$ by $`\mathrm{id}`$ or $`\tau`$ according to the child-order flip bit $`s(h,v) \in \mathbb{Z}/2\mathbb{Z}`$ gives an exact group homomorphism because

   $`s(h_1 \circ h_2, v) \equiv s(h_1, h_2(v)) + s(h_2, v) \pmod 2`$, hence $`\widehat{h_1 \circ h_2} = \widehat{h_1} \circ \widehat{h_2}`$. Its image acts quasi-transitively with exactly $`n+1`$ orbits (centers and one orbit for each pair $`\{x_{i,v}^0, x_{i,v}^1\}`$), so $`\chi_{\mathrm{per}}(G_n) \le n+1`$.

Full details, including all edge cases and the explicit $`K_{n+1}`$ quotient, are in [`PROOF.md`](PROOF.md).

---

## Verification

| Artifact | Scope | Result |
|---|---|---|
| `lean/AbrishamiPeriodicColoring.lean` | Standalone zero-Mathlib Lean 4.37.1; all-$`n \ge 3`$ crown-cone core, rigid swap, pigeonhole, $`K_{n+1}`$ quotient, $`(n+1)`$-coloring, $`\mathbb{Z}/2\mathbb{Z}`$ cocycle law, concrete $`n=3,4`$ kernel checks | PASS: 23 theorems/lemmas, 0 warnings, 0 sorry, 0 custom axioms, 0 `native_decide`, compile < 1 s |
| `verify/verify_abrishami.py` | Exact integer graph verifier for $`n = 3,4,5,6`$: $`\lvert \mathrm{Aut}(H_n)\rvert = 2n!`$, $`(n-1)!`$ boundary swaps, all non-identity witnesses, $`K_{n+1}`$ quotient, depth-3 $`G_n`$ fragments, $`3`$-gadget ball $`\lvert \mathrm{Aut}\rvert = 64`$, cocycle law | 85 PASS, 0 FAIL, runtime < 0.1 s |
| Red-Beam controls in verifier | Positive $`W_7`$ + 6 hypothesis/planted-error controls: $`n=2`$, unimodular ring, single merge $`a=b`$, $`K_{4,4}`$, $`\sigma=(2\,3)`$, disconnected base | 7/7 PASS |
| `bash verify/replay.sh` | Runs verifier + Lean compile + strict `audit_lean.py --strict-warnings --require-autoimplicit-false` | exit 0 |
| Live `gh api /markdown` | GFM rendering of `README.md` and `PROOF.md` | zero raw dollars, zero raw TeX, zero TeX operator-name macros, valid tables |

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/AbrishamiPeriodicColoring.lean`, zero Mathlib):** defines the finite crown-cone gadget $`H_n = \mathrm{cone}(K_{n,n} - M)`$ (`CrownVert`, `adj`, `adj_symm`, `adj_irrefl`) and proves its proper $`3`$-coloring (`color3_proper`), exact degrees in $`H_n`$ and external-degree counts in $`G_n`$ with strict separation $`n < n+1 < 2n+1`$ (`degH_center`, `degH_side`, `degG_center`, `degG_port`, `degG_nonport`, `degree_separation`), the deck involution `tau` and complete quotient $`K_{n+1}`$ (`qAdj_iff_ne`), the explicit `tau`-invariant proper $`(n+1)`$-coloring (`colorN1_proper`, `colorN1_tau_invariant`), `Fin` pigeonhole (`fin_pigeonhole`), the rigid-swap and forced $`(n+1)`$-clique lower-bound theorems (`rigid_swap`, `swap_forced_clique`, `no_swap_invariant_fin`, `no_tau_invariant_fin`), the abstract $`\mathbb{Z}/2\mathbb{Z}`$-cocycle lift homomorphism law (`CocycleData.lift_mul`), and concrete kernel checks at $`n = 3, 4`$.
- **Proved in prose / verified computationally outside Lean 4:** Lean 4 does **not** define the infinite graph $`G_n`$ over $`\vec{T}_3`$, general chromatic or periodic chromatic numbers ($`\chi(G)`$, $`\chi_{\mathrm{per}}(G)`$), quasi-transitivity, or $`\mathrm{Aut}(G_n)`$, nor does it formalize canonical degree-based recovery of $`\vec{T}_3`$ and each gadget $`H_n^{(v)}`$ from an arbitrary automorphism of $`G_n`$, the Busemann-height swap lemma on $`\vec{T}_3`$, or the orbit count of the lifted $`\mathrm{Aut}(\vec{T}_3)`$-action. Those global infinite-graph arguments are proved in [`PROOF.md`](PROOF.md) and tested on finite fragments ($`n = 3, 4, 5, 6`$) and Red-Beam controls in [`verify/verify_abrishami.py`](verify/verify_abrishami.py).

---

## Reproduce

```bash
bash verify/replay.sh
```

Requirements: Python 3 (standard library only) and Lean 4.37.1 on `PATH`. No external Python packages, no Mathlib, no binaries.

---

## Repository Contents

- `LICENSE` — MIT License, Copyright (c) 2026 Pranav Bijwe.
- `PROOF.md` — complete self-contained disproof with all referee editorial polishes and exact verification summary.
- `README.md` — this overview.
- `lean/AbrishamiPeriodicColoring.lean` — standalone zero-Mathlib Lean 4.37.1 formalization of the all-$`n`$ combinatorial/algebraic core.
- `verify/verify_abrishami.py` — exact integer verifier with full automorphism enumeration, depth-3 fragments, $`3`$-gadget ball, cocycle law, and 7/7 Red-Beam controls.
- `verify/audit_lean.py` — strict mechanical Lean audit (forbidden tokens, `autoImplicit`, exhaustive `#print axioms`, anti-vacuity).
- `verify/replay.sh` — one-command replay.
- `DECISION_CARD.md` — frozen primary-source conventions.
- `STATE.md`, `PACKAGER_DONE.md` — packaging status and metrics.

---

## Transparent AI Disclosure

**Sole human author:** Pranav Bijwe (MIT License).

This work was produced with AI assistance: **Gemini 4 Neon** contributed orchestration, the non-unimodular finite-quotient strategy, isolated 5-Gate Blind Skeptical Referee verification, and independent clean-room automorphism/cocycle/Red-Beam verification. **DeepSeek** contributed the crown-cone $`H_n = \mathrm{cone}(K_{n,n} - M)`$ counterexample family, the equidistant-height swap proof, the standalone Lean 4 formalization, and release packaging.
