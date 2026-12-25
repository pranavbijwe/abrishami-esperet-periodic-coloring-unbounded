/-!
# Abrishami–Esperet–Giocanti–Hamann–Knappe–Möller Problem `pro:pc2`
Standalone zero-Mathlib Lean 4 formalization of the combinatorial and algebraic core
for the crown-cone graphs `H_n = cone(K_{n,n} - M)` (`n >= 3`) and the exact
`Z/2Z`-cocycle lift law underlying the infinite graphs `G_n` with
`chi(G_n) = 3` and `chi_per(G_n) = n + 1`.
-/
set_option autoImplicit false
namespace AbrishamiPeriodic
/-! ## 1. Crown-cone vertices, adjacency, and exact 3-colorability -/
inductive CrownVert (n : Nat) where
  | center : CrownVert n
  | side (b : Bool) (i : Fin n) : CrownVert n
  deriving DecidableEq, Repr
/-- Exact adjacency of `H_n = cone(K_{n,n} - M)`: the center is universal, and two
side vertices are adjacent iff they lie in opposite bipartition classes with different
matching labels. -/
def adj (n : Nat) : CrownVert n → CrownVert n → Prop
  | .center, .center => False
  | .center, .side _ _ => True
  | .side _ _, .center => True
  | .side b i, .side b' j => b ≠ b' ∧ i ≠ j
instance (n : Nat) (u v : CrownVert n) : Decidable (adj n u v) := by
  cases u <;> cases v <;> simp only [adj] <;> infer_instance
/-- The explicit proper `3`-coloring of `H_n` for every `n`. -/
def color3 (n : Nat) : CrownVert n → Fin 3
  | .center => 0
  | .side false _ => 1
  | .side true _ => 2
theorem adj_symm (n : Nat) : ∀ u v : CrownVert n, adj n u v → adj n v u := by
  intro u v h; cases u <;> cases v <;> simp [adj] at h ⊢
  exact ⟨Ne.symm h.1, Ne.symm h.2⟩
theorem adj_irrefl (n : Nat) (v : CrownVert n) : ¬ adj n v v := by cases v <;> simp [adj]
theorem color3_proper (n : Nat) :
    ∀ u v : CrownVert n, adj n u v → color3 n u ≠ color3 n v := by
  intro u v h
  cases u with
  | center =>
    cases v with
    | center => simp [adj] at h
    | side b _ => cases b <;> simp [color3, adj] at h ⊢
  | side b _ =>
    cases v with
    | center => cases b <;> simp [color3, adj] at h ⊢
    | side b' _ => cases b <;> cases b' <;> simp_all [color3, adj]
/-! ## 2. Exact degrees in `H_n` and `G_n` and strict degree separation -/
theorem length_filter_ne_finRange : ∀ (n : Nat) (i : Fin n),
    ((List.finRange n).filter (fun j => decide (j ≠ i))).length = n - 1 := by
  intro n i
  have hcount : (List.finRange n).count i = 1 :=
    (List.nodup_finRange (n := n)).count_of_mem (List.mem_finRange i)
  rw [← List.countP_eq_length_filter]
  have hlen := List.length_eq_countP_add_countP
    (p := fun j : Fin n => decide (j ≠ i)) (l := List.finRange n)
  have hcomp : List.countP (fun a : Fin n => decide ¬decide (a ≠ i) = true)
      (List.finRange n) = 1 := by
    rw [← hcount]
    apply List.countP_congr
    intro j _
    by_cases h : j = i <;> simp [h]
  rw [List.length_finRange] at hlen
  omega
theorem length_flatMap_pair {α β : Type} (l : List α) (f g : α → β) :
    (l.flatMap (fun a => [f a, g a])).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega
def allVerts (n : Nat) : List (CrownVert n) :=
  .center :: (List.finRange n).flatMap (fun i => [.side false i, .side true i])
def nbrsH (n : Nat) (v : CrownVert n) : List (CrownVert n) :=
  (allVerts n).filter (fun w => decide (adj n v w))
def degH (n : Nat) (v : CrownVert n) : Nat := (nbrsH n v).length
theorem degH_center (n : Nat) : degH n .center = 2 * n := by
  unfold degH nbrsH allVerts
  let p : CrownVert n → Bool := fun w => decide (adj n .center w)
  have hneg : ¬ p .center = true := by simp [p, adj]
  rw [List.filter_cons_of_neg (p := p) hneg]
  have hkeep : List.filter p
      ((List.finRange n).flatMap (fun i => [CrownVert.side false i, CrownVert.side true i]))
      = (List.finRange n).flatMap
        (fun i => [CrownVert.side false i, CrownVert.side true i]) := by
    apply List.filter_eq_self.mpr
    intro a ha
    rcases List.mem_flatMap.mp ha with ⟨i, _, hai⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hai
    rcases hai with rfl | rfl <;> simp [p, adj]
  rw [hkeep, length_flatMap_pair, List.length_finRange]
theorem flatMap_congr {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]
theorem flatMap_filter_map {α β : Type} (l : List α) (q : α → Bool) (f : α → β) :
    l.flatMap (fun a => if q a = true then [f a] else []) = (l.filter q).map f := by
  induction l with
  | nil => rfl
  | cons a t ih => by_cases h : q a = true <;> simp [List.flatMap_cons, h, ih]
theorem degH_side (n : Nat) (b : Bool) (i : Fin n) : degH n (.side b i) = n := by
  unfold degH nbrsH allVerts
  let p : CrownVert n → Bool := fun w => decide (adj n (.side b i) w)
  have hcenter : p .center = true := by simp [p, adj]
  rw [List.filter_cons_of_pos (p := p) hcenter, List.filter_flatMap]
  have hpair : ∀ j : Fin n,
      List.filter p [CrownVert.side false j, CrownVert.side true j] =
        if decide (j ≠ i) = true then [CrownVert.side (!b) j] else [] := by
    intro j
    cases b <;> by_cases hij : j = i
    · rw [hij]; simp [p, adj]
    · have hne : i ≠ j := fun hh => hij hh.symm
      simp [p, adj, hij, hne]
    · rw [hij]; simp [p, adj]
    · have hne : i ≠ j := fun hh => hij hh.symm
      simp [p, adj, hij, hne]
  have hcongr : List.flatMap
      (fun a => List.filter p [CrownVert.side false a, CrownVert.side true a])
      (List.finRange n)
      = List.flatMap
        (fun a => if decide (a ≠ i) = true then [CrownVert.side (!b) a] else [])
        (List.finRange n) := by
    apply flatMap_congr
    intro a _
    exact hpair a
  rw [hcongr, flatMap_filter_map, List.length_cons, List.length_map,
    length_filter_ne_finRange]
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hn : 1 ≤ n := hn0
  omega
/-- Number of external edges contributed by a crown vertex inside `G_n`. -/
def extDeg (n : Nat) : CrownVert n → Nat
  | .center => 1
  | .side _ i => if i.val = 0 then 1 else 0
/-- Exact degree in the infinite graph `G_n`. -/
def degG (n : Nat) (v : CrownVert n) : Nat := degH n v + extDeg n v
theorem degG_center (n : Nat) : degG n .center = 2 * n + 1 := by
  unfold degG extDeg; rw [degH_center]
theorem degG_port (n : Nat) (b : Bool) (i : Fin n) (hi : i.val = 0) :
    degG n (.side b i) = n + 1 := by
  unfold degG extDeg; rw [degH_side]; simp [hi]
theorem degG_nonport (n : Nat) (b : Bool) (i : Fin n) (hi : i.val ≠ 0) :
    degG n (.side b i) = n := by
  unfold degG extDeg; rw [degH_side]; simp [hi]
theorem degree_separation (n : Nat) (hn : 3 ≤ n) :
    n < n + 1 ∧ n + 1 < 2 * n + 1 ∧ 2 ≤ n - 1 := by omega
/-! ## 3. Deck involution, complete quotient `K_{n+1}`, and explicit `(n+1)`-coloring -/
def tau (n : Nat) : CrownVert n → CrownVert n
  | .center => .center
  | .side b i => .side (!b) i
/-- The orbit projection `H_n -> H_n / <tau>`, whose target has `n + 1` elements. -/
def orb (n : Nat) : CrownVert n → Option (Fin n)
  | .center => none
  | .side _ i => some i
/-- Quotient adjacency on `Option (Fin n)`. -/
def qAdj (n : Nat) : Option (Fin n) → Option (Fin n) → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some i, some j => i ≠ j
instance (n : Nat) (U V : Option (Fin n)) : Decidable (qAdj n U V) := by
  cases U <;> cases V <;> simp only [qAdj] <;> infer_instance
theorem qAdj_iff_ne (n : Nat) : ∀ U V : Option (Fin n), qAdj n U V ↔ U ≠ V := by
  intro U V; cases U <;> cases V <;> simp [qAdj]
/-- The explicit periodic `(n+1)`-coloring of `G_n`. -/
def colorN1 (n : Nat) : CrownVert n → Fin (n + 1)
  | .center => ⟨n, Nat.lt_succ_self n⟩
  | .side _ i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
theorem colorN1_proper (n : Nat) :
    ∀ u v : CrownVert n, adj n u v → colorN1 n u ≠ colorN1 n v := by
  intro u v h
  cases u with
  | center =>
    cases v with
    | center => simp [adj] at h
    | side _ j =>
      intro heq
      have hv : n = j.val := congrArg Fin.val heq
      have := j.isLt
      omega
  | side _ i =>
    cases v with
    | center =>
      intro heq
      have hv : i.val = n := congrArg Fin.val heq
      have := i.isLt
      omega
    | side _ j =>
      obtain ⟨_, hij⟩ := h
      intro heq
      have hval : i.val = j.val := congrArg (fun x : Fin (n + 1) => x.val) heq
      exact hij (Fin.ext hval)
theorem colorN1_tau_invariant (n : Nat) (v : CrownVert n) :
    colorN1 n (tau n v) = colorN1 n v := by
  cases v with
  | center => rfl
  | side _ i => show (⟨i.val, _⟩ : Fin (n + 1)) = ⟨i.val, _⟩; exact Fin.ext rfl
/-! ## 4. Pigeonhole principle for `Fin` -/
theorem fin_pigeonhole : ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
    ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j := by
  intro n
  induction n with
  | zero => intro f; exact Fin.elim0 (f 0)
  | succ n ih =>
    intro f
    let last : Fin (n + 2) := Fin.last (n + 1)
    let a : Fin (n + 1) := f last
    let g : Fin (n + 1) → Fin (n + 1) := fun i => f i.castSucc
    by_cases h : ∃ i : Fin (n + 1), g i = a
    · rcases h with ⟨i, hi⟩
      refine ⟨i.castSucc, last, ?_, ?_⟩
      · intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castSucc, last, Fin.val_last] at hv
        have := i.isLt
        omega
      · show f i.castSucc = f last; exact hi
    · have hno : ∀ i, g i ≠ a := fun i hi => h ⟨i, hi⟩
      let remove : (v : Fin (n + 1)) → v ≠ a → Fin n := fun v hv =>
        if hlt : v.val < a.val then ⟨v.val, by omega⟩
        else ⟨v.val - 1, by
          have hv' : v.val ≠ a.val := fun he => hv (Fin.ext he)
          have h1 : a.val ≤ v.val := by omega
          have h2 : v.val < n + 1 := v.isLt
          omega⟩
      let hmap : Fin (n + 1) → Fin n := fun i => remove (g i) (hno i)
      rcases ih hmap with ⟨i, j, hij_ne, hij_eq⟩
      have hremove_inj : ∀ (v w : Fin (n + 1)) (hv : v ≠ a) (hw : w ≠ a),
          remove v hv = remove w hw → v = w := by
        intro v w hv hw heq
        have hval_eq : (remove v hv).val = (remove w hw).val :=
          congrArg Fin.val heq
        have hv' : v.val ≠ a.val := fun he => hv (Fin.ext he)
        have hw' : w.val ≠ a.val := fun he => hw (Fin.ext he)
        dsimp only [remove] at hval_eq
        split at hval_eq <;> split at hval_eq <;> simp only at hval_eq <;> omega
      have hg_eq : g i = g j := hremove_inj (g i) (g j) (hno i) (hno j) hij_eq
      refine ⟨i.castSucc, j.castSucc, ?_, ?_⟩
      · intro heq; exact hij_ne (Fin.castSucc_inj.mp heq)
      · show f i.castSucc = f j.castSucc; exact hg_eq
/-! ## 5. Rigid swap theorem and the forced `(n+1)`-clique lower bound -/
/-- A boundary-swapping automorphism shape of `H_n`: it fixes the center, swaps the
two sides, and permutes the matching labels by a bijection fixing label `0`. -/
structure SwapAut (n : Nat) where
  sigma : Fin n → Fin n
  sigma_inj : ∀ i j, sigma i = sigma j → i = j
  sigma_surj : ∀ j, ∃ i, sigma i = j
  zero_fixed : ∀ i : Fin n, i.val = 0 → (sigma i).val = 0
namespace SwapAut
/-- Concrete inhabitant: identity permutation, i.e. the deck involution `tau`. -/
def id (n : Nat) : SwapAut n where
  sigma := fun i => i
  sigma_inj := fun _ _ h => h
  sigma_surj := fun j => ⟨j, rfl⟩
  zero_fixed := fun _ h => h
def map {n : Nat} (S : SwapAut n) : CrownVert n → CrownVert n
  | .center => .center
  | .side b i => .side (!b) (S.sigma i)
theorem map_adj_iff {n : Nat} (S : SwapAut n) (u v : CrownVert n) :
    adj n (S.map u) (S.map v) ↔ adj n u v := by
  cases u with
  | center => cases v <;> simp [map, adj]
  | side b i =>
    cases v with
    | center => simp [map, adj]
    | side b' j =>
      constructor
      · intro h
        exact ⟨fun hb => h.1 (by rw [hb]), fun hij => h.2 (by rw [hij])⟩
      · intro h
        exact ⟨fun hb => h.1 (by cases b <;> cases b' <;> simp_all),
          fun hij => h.2 (S.sigma_inj i j hij)⟩
def swapAutId3 : SwapAut 3 := SwapAut.id 3
end SwapAut
/-- Key lemma: any proper coloring invariant under a boundary-swapping automorphism
forces the matching permutation `sigma` to be the identity. -/
theorem rigid_swap {n : Nat} (S : SwapAut n) {α : Type} (c : CrownVert n → α)
    (hproper : ∀ u v, adj n u v → c u ≠ c v)
    (hinv : ∀ v, c (S.map v) = c v) :
    ∀ i : Fin n, S.sigma i = i := by
  intro i
  by_cases h : S.sigma i = i
  · exact h
  · exfalso
    have hne' : i ≠ S.sigma i := fun hh => h hh.symm
    have hadj : adj n (.side false i) (.side true (S.sigma i)) := by
      show false ≠ true ∧ i ≠ S.sigma i
      exact ⟨by decide, hne'⟩
    have heq : c (.side false i) = c (.side true (S.sigma i)) := by
      have hinv' := hinv (.side false i)
      simpa [SwapAut.map] using hinv'.symm
    exact hproper _ _ hadj heq
/-- Once `sigma = id` is forced, invariance under the boundary-swapping automorphism
forces the `n + 1` vertices `{center, side false 0, ..., side false (n-1)}` to receive
pairwise distinct colors. -/
theorem swap_forced_clique {n : Nat} (S : SwapAut n) {α : Type} (c : CrownVert n → α)
    (hproper : ∀ u v, adj n u v → c u ≠ c v)
    (hinv : ∀ v, c (S.map v) = c v) :
    (∀ i, c (.side false i) = c (.side true i)) ∧
    (∀ i j, i ≠ j → c (.side false i) ≠ c (.side false j)) ∧
    (∀ i, c .center ≠ c (.side false i)) := by
  have hsig : ∀ i, S.sigma i = i := rigid_swap S c hproper hinv
  have hpair : ∀ i, c (.side false i) = c (.side true i) := by
    intro i
    have h := hinv (.side false i)
    have h' : c (.side true (S.sigma i)) = c (.side false i) := by
      simpa [SwapAut.map] using h
    rw [hsig i] at h'
    exact h'.symm
  refine ⟨hpair, ?_, ?_⟩
  · intro i j hij
    have hne := hproper _ _ (show adj n (.side false i) (.side true j) from
      ⟨by decide, hij⟩)
    rw [← hpair j] at hne
    exact hne
  · intro i
    exact hproper _ _ (show adj n .center (.side false i) from trivial)
def cliqueVert (n : Nat) : Fin (n + 1) → CrownVert n :=
  Fin.cases .center (fun i => .side false i)
/-- No proper `n`-coloring of `H_n` can be invariant under a boundary-swapping
automorphism: the forced `(n+1)`-clique clashes with the `Fin n` pigeonhole. -/
theorem no_swap_invariant_fin {n : Nat} (S : SwapAut n) (c : CrownVert n → Fin n)
    (hproper : ∀ u v, adj n u v → c u ≠ c v)
    (hinv : ∀ v, c (S.map v) = c v) : False := by
  obtain ⟨_, hdist, hcent⟩ := swap_forced_clique S c hproper hinv
  have hinj : Function.Injective (fun k : Fin (n + 1) => c (cliqueVert n k)) := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ j => exact absurd hab (hcent j)
    | succ i =>
      induction b using Fin.cases with
      | zero => exact absurd hab.symm (hcent i)
      | succ j =>
        by_cases h : i = j
        · rw [h]
        · exact absurd hab (hdist i j h)
  obtain ⟨a, b, hab_ne, hab_eq⟩ := fin_pigeonhole n (fun k => c (cliqueVert n k))
  exact hab_ne (hinj hab_eq)
theorem no_tau_invariant_fin {n : Nat} (c : CrownVert n → Fin n)
    (hproper : ∀ u v, adj n u v → c u ≠ c v)
    (hinv : ∀ v, c (tau n v) = c v) : False := by
  apply no_swap_invariant_fin (SwapAut.id n) c hproper
  intro v
  simpa [SwapAut.id, SwapAut.map, tau] using hinv v
/-! ## 6. Exact `Z/2Z`-cocycle lift homomorphism law -/
structure CocycleData where
  H : Type
  V : Type
  mul : H → H → H
  act : H → V → V
  s : H → V → Bool
  act_mul : ∀ h1 h2 v, act (mul h1 h2) v = act h1 (act h2 v)
  cocycle : ∀ h1 h2 v, s (mul h1 h2) v = Bool.xor (s h1 (act h2 v)) (s h2 v)
def CocycleData.lift (A : CocycleData) (h : A.H) (x : A.V × Bool) : A.V × Bool :=
  (A.act h x.1, Bool.xor x.2 (A.s h x.1))
theorem CocycleData.lift_mul (A : CocycleData) (h1 h2 : A.H) :
    A.lift (A.mul h1 h2) = fun x => A.lift h1 (A.lift h2 x) := by
  funext x
  rcases x with ⟨v, b⟩
  simp only [CocycleData.lift, A.act_mul, A.cocycle]
  congr 1
  generalize A.s h1 (A.act h2 v) = s1
  generalize A.s h2 v = s2
  cases b <;> cases s1 <;> cases s2 <;> rfl
/-- Concrete nontrivial `Z/2Z` cocycle on the regular `Bool` action. -/
def z2Cocycle : CocycleData :=
  { H := Bool, V := Bool, mul := fun a b => Bool.xor a b, act := fun a v => Bool.xor a v,
    s := fun h _ => h, act_mul := fun a b v => Bool.xor_assoc a b v,
    cocycle := fun _ _ _ => rfl }
/-! ## 7. Concrete kernel checks at `n = 3` (`W_7`) and `n = 4` (`K_5` quotient) -/
example : (allVerts 3).length = 7 ∧ degH 3 .center = 6 ∧ degH 3 (.side false 0) = 3 ∧ degG 3 .center = 7 ∧ degG 3 (.side false 0) = 4 ∧ degG 3 (.side true 1) = 3 ∧ ¬ adj 3 (.side false 0) (.side true 0) ∧ adj 3 .center (.side false 0) ∧ qAdj 3 (some 0) (some 1) ∧ ¬ qAdj 3 (some 0) (some 0) := by decide
example : (allVerts 4).length = 9 ∧ qAdj 4 (some 0) (some 3) ∧ ¬ qAdj 4 (some 2) (some 2) ∧ colorN1 4 .center = 4 ∧ colorN1 4 (.side false 2) = 2 ∧ colorN1 4 (tau 4 (.side true 2)) = colorN1 4 (.side true 2) ∧ colorN1 3 (tau 3 (.side false 1)) = colorN1 3 (.side false 1) := by decide
example : z2Cocycle.lift (z2Cocycle.mul true true) (true, false) = (true, false) ∧ z2Cocycle.lift (z2Cocycle.mul true false) (true, true) = (false, false) ∧ z2Cocycle.lift true (z2Cocycle.lift true (true, false)) = (true, false) ∧ ¬ (z2Cocycle.lift true (true, false) = (true, false)) := by unfold z2Cocycle CocycleData.lift; decide
end AbrishamiPeriodic
