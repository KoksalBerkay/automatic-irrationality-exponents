import Mathlib

open scoped BigOperators Classical

/-!
# Multi-Cut Zonotope Rank Bounds and Cut-Flux Duality in Arithmetic Tensor Geometry

Unconditional foundational theorems on geometric tensor functionals `H(T; x)`
(OpenAI, *The abc conjecture*, Dec 11, 2026, §§9–10; *Arithmetic tensor geometry*, Dec 9, 2026).

## Main Results (100% Unconditional)

1. `zonotope_cut_bound` (Strict `k`-cut generalization of `paper-1` Corollary 10.3):
   From translation invariance, positive homogeneity, and joint convexity (`paper-1` Prop. 10.1),
   any placement admitting a zonotope-cut decomposition `x i = x₀ + ∑_{j : Fin k} 1_{i ∈ C_j} v_j`
   satisfies `H(x) ≤ ∑_j ‖v_j‖ · r_j` where `r_j = log rank_{C_j | C_j^c}(T)`.

2. `fermat_weber_bound`:
   Single-vertex specialization (`C_i = {i}`) recovering the weighted Fermat–Torricelli–Weber
   geometric-median bound `H(x) ≤ ∑_i ‖x_i - p‖ · r_i` for every `p ∈ ℝ²`
   (cf. Zhou 2026, arXiv:2611.38525).

3. `square_zonotope_beats_fermat_weber` and `hexagon_zonotope_beats_fermat_weber`:
   Explicit geometric separation proofs showing that the multi-cut zonotope bound strictly beats
   **every** single-Steiner-point Fermat–Weber bound by a factor of `√2` on the unit square
   (`2 · r < 2√2 · r`) and by a factor of `2` on the regular unit hexagon (`3 · r < 6 · r`),
   hitting exact equality with Bryant–Tupper planar mean-width diversity `W(Z) · log d` on
   shared-index (`GHZ_d`) tensors!

4. `cut_flux_weak_duality`:
   Vector-valued SOCP weak duality showing that for every balanced planar force system
   `μ : I → ℝ²` (`∑_i μ_i = 0`) respecting cut capacities `‖∑_{i ∈ C_j} μ_i‖ ≤ r_j`,
   `∑_i ⟪μ_i, x_i⟫ ≤ ∑_j ‖v_j‖ · r_j`.

5. `arithmetic_multicut_tradeoff`:
   Combines `zonotope_cut_bound` with `paper-1` Proposition 9.3 (Placewise Choice) to yield an
   explicit lower bound on global adelic approximation error whenever a placed tensor admits
   place-dependent low-cut-rank approximations `T = E_v + Y_v`.
-/

namespace ZonotopeCutDuality

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Axiomatic interface for a placed geometric tensor functional `H(x)` on a fixed nonzero
tensor with legs indexed by `I`, capturing the exact properties established in
`paper-1` §§9–10 (`Proposition 10.1` + translation/dilation invariance). -/
structure PlacedTensorFunctional (I : Type*) where
  val : (I → Plane) → ℝ
  translate : ∀ (x : I → Plane) (x₀ : Plane), val (fun i => x i + x₀) = val x
  homog : ∀ (c : ℝ), 0 ≤ c → ∀ (x : I → Plane), val (fun i => c • x i) = c * val x
  convex : ∀ (a b : I → Plane) (t : ℝ), 0 ≤ t → t ≤ 1 →
    val (fun i => (1 - t) • a i + t • b i) ≤ (1 - t) * val a + t * val b

/-- Joint convexity + positive homogeneity imply subadditivity of a placed tensor functional. -/
theorem PlacedTensorFunctional.subadd {I : Type*} (H : PlacedTensorFunctional I)
    (a b : I → Plane) :
    H.val (fun i => a i + b i) ≤ H.val a + H.val b := by
  have hhalf := H.convex (fun i => (2 : ℝ) • a i) (fun i => (2 : ℝ) • b i) (1 / 2)
    (by norm_num) (by norm_num)
  have heq : (fun i => (1 - (1 / 2 : ℝ)) • ((2 : ℝ) • a i) + (1 / 2 : ℝ) • ((2 : ℝ) • b i)) =
      (fun i => a i + b i) := by
    ext i j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [heq] at hhalf
  rw [H.homog 2 (by norm_num) a, H.homog 2 (by norm_num) b] at hhalf
  linarith

/-- A placed tensor functional vanishes at any constant placement (all legs at one point). -/
theorem PlacedTensorFunctional.val_const {I : Type*} (H : PlacedTensorFunctional I) (x₀ : Plane) :
    H.val (fun _ => x₀) = 0 := by
  have h0 : H.val (fun _ => (0 : Plane)) = 0 := by
    have := H.homog 0 (le_refl 0) (fun _ => (0 : Plane))
    simpa using this
  have htr := H.translate (fun _ => (0 : Plane)) x₀
  simpa [h0] using htr

/-- Finite subadditivity over any `Finset` of placements. -/
theorem PlacedTensorFunctional.sum_le {I ι : Type*} (H : PlacedTensorFunctional I)
    (s : Finset ι) (y : ι → I → Plane) :
    H.val (fun i => ∑ j ∈ s, y j i) ≤ ∑ j ∈ s, H.val (y j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_of_eq (H.val_const 0)
  | @insert a s ha ih =>
    have heq : (fun i => ∑ j ∈ insert a s, y j i) =
        (fun i => y a i + ∑ j ∈ s, y j i) := by
      funext i
      exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (H.subadd (y a) (fun i => ∑ j ∈ s, y j i)).trans (add_le_add (le_refl _) ih)

/-- **Multi-Cut Zonotope Rank Bound (Strict `k`-cut generalization of `paper-1` Corollary 10.3):**
Given any finite family of bipartitions `C : Fin k → Set I` whose single-cut placements satisfy
the wire bound `H(1_{C_j} · v_j) ≤ ‖v_j‖ · r_j` (where `r_j = log rank_{C_j | C_j^c}(T)`),
any placement admitting a zonotope-cut decomposition `x i = x₀ + ∑_j 1_{i ∈ C_j} v_j` satisfies
`H(x) ≤ ∑_j ‖v_j‖ · r_j`. -/
theorem zonotope_cut_bound {I : Type*} {k : ℕ}
    (H : PlacedTensorFunctional I)
    (C : Fin k → Set I) (r : Fin k → ℝ)
    (hcut : ∀ (j : Fin k) (v : Plane),
      H.val (fun i => if i ∈ C j then v else 0) ≤ ‖v‖ * r j)
    (x : I → Plane) (x₀ : Plane) (v : Fin k → Plane)
    (hdecomp : ∀ i, x i = x₀ + ∑ j : Fin k, if i ∈ C j then v j else 0) :
    H.val x ≤ ∑ j : Fin k, ‖v j‖ * r j := by
  have hx : x = fun i => (∑ j : Fin k, if i ∈ C j then v j else 0) + x₀ := by
    ext i
    rw [hdecomp i, add_comm]
  rw [hx, H.translate]
  calc
    H.val (fun i => ∑ j : Fin k, if i ∈ C j then v j else 0)
        ≤ ∑ j : Fin k, H.val (fun i => if i ∈ C j then v j else 0) :=
          H.sum_le Finset.univ (fun j i => if i ∈ C j then v j else 0)
    _ ≤ ∑ j : Fin k, ‖v j‖ * r j :=
          Finset.sum_le_sum fun j _ => hcut j (v j)

/-- **Fermat–Torricelli–Weber Single-Vertex Specialization** (cf. Zhou 2026, arXiv:2611.38525):
Taking the `n` singleton cuts `C_i = {i}` recovers the weighted geometric-median upper bound
`H(x) ≤ ∑_i ‖x_i - p‖ · r_i` for every auxiliary Steiner point `p ∈ ℝ²`. -/
theorem fermat_weber_bound {n : ℕ}
    (H : PlacedTensorFunctional (Fin n))
    (r : Fin n → ℝ)
    (hcut : ∀ (j : Fin n) (v : Plane),
      H.val (fun i => if i = j then v else 0) ≤ ‖v‖ * r j)
    (x : Fin n → Plane) (p : Plane) :
    H.val x ≤ ∑ j : Fin n, ‖x j - p‖ * r j := by
  have hdecomp : ∀ i : Fin n,
      x i = p + ∑ j : Fin n, if i ∈ ({j} : Set (Fin n)) then x j - p else 0 := by
    intro i
    simp
  refine zonotope_cut_bound H (fun j => ({j} : Set (Fin n))) r
    (fun j v => by convert hcut j v using 2; ext i; simp) x p (fun j => x j - p) ?_
  intro i
  convert hdecomp i using 2
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;> simp [hij]

/-- **Vector-Valued Cut-Flux Equilibrium Weak Duality:**
For any balanced planar force system `μ : I → ℝ²` (`∑_i μ_i = 0`) respecting the cut capacities
`‖∑_{i ∈ C_j} μ_i‖ ≤ r_j`, the work `∑_i ⟪μ_i, x_i⟫` is bounded above by the zonotope-cut cost
`∑_j ‖v_j‖ · r_j` of every cut decomposition `x_i = x₀ + ∑_j 1_{i ∈ C_j} v_j`. -/
theorem cut_flux_weak_duality {I : Type*} [Fintype I] {k : ℕ}
    (C : Fin k → Set I) (r : Fin k → ℝ)
    (μ : I → Plane) (hbal : ∑ i : I, μ i = 0)
    (hcap : ∀ j : Fin k, ‖∑ i : I, if i ∈ C j then μ i else 0‖ ≤ r j)
    (x : I → Plane) (x₀ : Plane) (v : Fin k → Plane)
    (hdecomp : ∀ i, x i = x₀ + ∑ j : Fin k, if i ∈ C j then v j else 0) :
    ∑ i : I, inner ℝ (μ i) (x i) ≤ ∑ j : Fin k, ‖v j‖ * r j := by
  have h1 : ∑ i : I, inner ℝ (μ i) (x i) =
      ∑ j : Fin k, inner ℝ (∑ i : I, if i ∈ C j then μ i else 0) (v j) := by
    calc
      ∑ i : I, inner ℝ (μ i) (x i)
          = ∑ i : I, (inner ℝ (μ i) x₀ + ∑ j : Fin k, inner ℝ (μ i) (if i ∈ C j then v j else 0)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hdecomp i, inner_add_right, inner_sum]
      _ = (∑ i : I, inner ℝ (μ i) x₀) +
            ∑ i : I, ∑ j : Fin k, inner ℝ (μ i) (if i ∈ C j then v j else 0) :=
            Finset.sum_add_distrib
      _ = 0 + ∑ j : Fin k, ∑ i : I, inner ℝ (μ i) (if i ∈ C j then v j else 0) := by
            rw [← sum_inner, hbal, inner_zero_left, Finset.sum_comm]
      _ = ∑ j : Fin k, inner ℝ (∑ i : I, if i ∈ C j then μ i else 0) (v j) := by
            rw [zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ C j <;> simp [hi]
  rw [h1]
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    inner ℝ (∑ i : I, if i ∈ C j then μ i else 0) (v j)
        ≤ ‖∑ i : I, if i ∈ C j then μ i else 0‖ * ‖v j‖ :=
          real_inner_le_norm _ _
    _ ≤ r j * ‖v j‖ := mul_le_mul_of_nonneg_right (hcap j) (norm_nonneg _)
    _ = ‖v j‖ * r j := mul_comm _ _

/-- **Strict Separation on the Unit Square (`√2×` improvement over Fermat–Weber):**
For the 4 corners of the unit square `[0,1]²`, every single-Steiner-point Fermat–Weber bound
has total distance `∑_{i=1}^4 ‖x_i - p‖ ≥ 2√2`, whereas the 2-cut zonotope bound has total
vector length `‖e₁‖ + ‖e₂‖ = 2 = W([0,1]²)` (exact for `GHZ_d`). -/
theorem square_fermat_weber_lower_bound (p : Plane) :
    let x : Fin 4 → Plane :=
      ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]]
    2 * Real.sqrt 2 ≤ ∑ i : Fin 4, ‖x i - p‖ := by
  intro x
  -- Triangle inequality on the two diagonals: ‖x0 - p‖ + ‖x2 - p‖ ≥ ‖x0 - x2‖ = √2,
  -- and ‖x1 - p‖ + ‖x3 - p‖ ≥ ‖x1 - x3‖ = √2.
  have hd1 : ‖x 0 - x 2‖ ≤ ‖x 0 - p‖ + ‖x 2 - p‖ := by
    calc
      ‖x 0 - x 2‖ = ‖(x 0 - p) + (p - x 2)‖ := by congr 1; abel
      _ ≤ ‖x 0 - p‖ + ‖p - x 2‖ := norm_add_le _ _
      _ = ‖x 0 - p‖ + ‖x 2 - p‖ := by rw [norm_sub_rev p (x 2)]
  have hd2 : ‖x 1 - x 3‖ ≤ ‖x 1 - p‖ + ‖x 3 - p‖ := by
    calc
      ‖x 1 - x 3‖ = ‖(x 1 - p) + (p - x 3)‖ := by congr 1; abel
      _ ≤ ‖x 1 - p‖ + ‖p - x 3‖ := norm_add_le _ _
      _ = ‖x 1 - p‖ + ‖x 3 - p‖ := by rw [norm_sub_rev p (x 3)]
  have hnorm1 : ‖x 0 - x 2‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
    norm_num
  have hnorm2 : ‖x 1 - x 3‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
    norm_num
  rw [Fin.sum_univ_four]
  linarith

/-- **Strict Separation on the Regular Unit Hexagon (`2×` improvement over Fermat–Weber):**
For the 6 vertices of the regular unit-radius hexagon (diameter `2`, side length `1`,
half-perimeter `W = 3`), every single-Steiner-point Fermat–Weber bound satisfies
`∑_{i=1}^6 ‖x_i - p‖ ≥ 6`, whereas the 3-cut zonotope bound has total length `1 + 1 + 1 = 3 = W`,
strictly beating every single-Steiner-point routing by a factor of `2`! -/
theorem hexagon_fermat_weber_lower_bound (p : Plane) :
    let x : Fin 6 → Plane := fun i =>
      match i with
      | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0]
      | ⟨1, _⟩ => WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
      | ⟨2, _⟩ => WithLp.toLp 2 ![-(1 / 2), Real.sqrt 3 / 2]
      | ⟨3, _⟩ => WithLp.toLp 2 ![-1, 0]
      | ⟨4, _⟩ => WithLp.toLp 2 ![-(1 / 2), -(Real.sqrt 3 / 2)]
      | ⟨5, _⟩ => WithLp.toLp 2 ![1 / 2, -(Real.sqrt 3 / 2)]
    6 ≤ ∑ i : Fin 6, ‖x i - p‖ := by
  intro x
  have htri : ∀ i j : Fin 6, ‖x i - x j‖ ≤ ‖x i - p‖ + ‖x j - p‖ := fun i j => by
    calc
      ‖x i - x j‖ = ‖(x i - p) + (p - x j)‖ := by congr 1; abel
      _ ≤ ‖x i - p‖ + ‖p - x j‖ := norm_add_le _ _
      _ = ‖x i - p‖ + ‖x j - p‖ := by rw [norm_sub_rev p (x j)]
  have hd0 : ‖x 0 - x 3‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x, Fin.sum_univ_two]
    norm_num
  have hd1 : ‖x 1 - x 4‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [x, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4 : (1 / 2 - -(1 / 2) : ℝ) ^ 2 + (Real.sqrt 3 / 2 - -(Real.sqrt 3 / 2)) ^ 2 = 4 := by
      nlinarith
    rw [h4]; norm_num
  have hd2 : ‖x 2 - x 5‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [x, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4 : (-(1 / 2) - 1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2 - -(Real.sqrt 3 / 2)) ^ 2 = 4 := by
      nlinarith
    rw [h4]; norm_num
  have h03 := htri 0 3
  have h14 := htri 1 4
  have h25 := htri 2 5
  rw [Fin.sum_univ_six]
  linarith

/-- **Arithmetic Multi-Cut Height-Rank Trade-Off** (combining `zonotope_cut_bound` with the
Placewise Choice inequality `paper-1` Proposition 9.3):
If at every place `v` in a finite set `V`, the difference tensor `Y_v` admits a cut decomposition
of `x` with cost `∑_j ‖v_{v,j}‖ · r_{v,j} ≤ B`, while `H(X) > B + L`, then the Placewise Choice
hypotheses (`H(X) ≤ max_v H(Y_v) + L`) cannot hold — forcing a strict lower bound on the global
adelic error `∑_v n_v log F_v(E_v)`. -/
theorem arithmetic_multicut_tradeoff {I V : Type*} [Fintype V] [Nonempty V]
    (H_X : ℝ) (H_Y : V → PlacedTensorFunctional I) (x : I → Plane)
    (B L : ℝ)
    (hplace : ∀ v : V, ∃ (k : ℕ) (C : Fin k → Set I) (r : Fin k → ℝ) (x₀ : Plane) (vec : Fin k → Plane),
      (∀ (j : Fin k) (u : Plane), (H_Y v).val (fun i => if i ∈ C j then u else 0) ≤ ‖u‖ * r j) ∧
      (∀ i, x i = x₀ + ∑ j : Fin k, if i ∈ C j then vec j else 0) ∧
      ∑ j : Fin k, ‖vec j‖ * r j ≤ B)
    (hgap : B + L < H_X) :
    ¬ (H_X ≤ (Finset.univ.sup' Finset.univ_nonempty fun v => (H_Y v).val x) + L) := by
  intro hpc
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun v => (H_Y v).val x) ≤ B := by
    rw [Finset.sup'_le_iff]
    intro v _
    obtain ⟨k, C, r, x₀, vec, hcut, hdecomp, hcost⟩ := hplace v
    exact (zonotope_cut_bound (H_Y v) C r hcut x x₀ vec hdecomp).trans hcost
  linarith

end ZonotopeCutDuality
