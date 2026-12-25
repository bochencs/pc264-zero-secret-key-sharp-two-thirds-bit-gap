import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace PC000264

/-- A complex operator on a space with the indicated basis. -/
abbrev Operator (ι : Type*) := Matrix ι ι ℂ

/-- A positive semidefinite operator of trace one. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Operator ι) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The outer product of a possibly unnormalized product vector with itself. -/
def productOuter {A B : Type*} (x : A → ℂ) (y : B → ℂ) : Operator (A × B) :=
  Matrix.of fun p q => (x p.1 * y p.2) * star (x q.1 * y q.2)

/-- On density operators this is finite-dimensional separability. -/
def IsSeparable {A B : Type*} (ρ : Operator (A × B)) : Prop :=
  ∃ (r : ℕ) (x : Fin r → A → ℂ) (y : Fin r → B → ℂ),
    ρ = ∑ k, productOuter (x k) (y k)

/-- The basis after grouping a party's registers across all `n` copies. -/
abbrev CopyBasis (n : ℕ) (ι : Type*) := Fin n → ι

/-- Tensor power with all of Alice's registers grouped before all of Bob's. -/
def groupedTensorPower {A B : Type*} (ρ : Operator (A × B)) (n : ℕ) :
    Operator (CopyBasis n A × CopyBasis n B) :=
  Matrix.of fun p q => ∏ k : Fin n, ρ (p.1 k, p.2 k) (q.1 k, q.2 k)

/-- The unhalved trace norm, given by the sum of the singular values. -/
noncomputable def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i)

/-- Eve's unnormalized block when the purification has coefficient matrix `W` and
the two local effects are `X` and `Y`. -/
def eveBlock {A B : Type*} [Fintype A] [Fintype B] (W : Operator (A × B))
    (X : Operator A) (Y : Operator B) : Operator (A × B) :=
  (Wᴴ * (X ⊗ₖ Y) * W)ᵀ

/-- Uniform comparison with ideal bits for every normalized family of finite public-transcript
blocks with positive local effects shared across the two bit values of the other party. -/
noncomputable def FiniteTranscriptBitGap {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (W : Operator (A × B)) (gap : ℝ) : Prop :=
  ∀ (m : ℕ) (X : Fin m → Fin 2 → Operator A) (Y : Fin m → Fin 2 → Operator B)
      (σ : Fin m → Operator (A × B)),
    (∀ t i, (X t i).PosSemidef) →
    (∀ t j, (Y t j).PosSemidef) →
    (∀ t, (σ t).PosSemidef) →
    let τ := fun t i j => eveBlock W (X t i) (Y t j)
    (∑ t, ∑ i, ∑ j, (τ t i j).trace) = 1 →
    (∑ t, (σ t).trace) = 1 →
    gap ≤ ∑ t, ∑ i, ∑ j, traceNorm (τ t i j - (if i = j then (1 / 2 : ℂ) • σ t else 0))

end PC000264

open PC000264

namespace PC000264Proof

open scoped MatrixOrder
open Matrix Unitary

/-! ## Section 1: Explicit Entangled State `rhoStar` on `Fin 10 × Fin 10` -/

/-- Partial transposition on Bob's register `B`. -/
def partialTransposeB {A B : Type*} (M : Operator (A × B)) : Operator (A × B) :=
  Matrix.of fun p q => M (p.1, q.2) (q.1, p.2)

lemma partialTransposeB_sum {A B κ : Type*} (s : Finset κ) (f : κ → Operator (A × B)) :
    partialTransposeB (∑ k ∈ s, f k) = ∑ k ∈ s, partialTransposeB (f k) := by
  ext p q
  simp [partialTransposeB, Matrix.sum_apply]

lemma partialTransposeB_productOuter {A B : Type*} (x : A → ℂ) (y : B → ℂ) :
    partialTransposeB (productOuter x y) = productOuter x (fun b => star (y b)) := by
  ext p q
  simp only [partialTransposeB, productOuter, Matrix.of_apply, star_mul, star_star]
  ring

lemma quadForm_productOuter_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (x : A → ℂ) (y : B → ℂ) (v : A × B → ℂ) :
    0 ≤ (star v ⬝ᵥ (productOuter x y).mulVec v).re := by
  let z : ℂ := ∑ p : A × B, star (v p) * (x p.1 * y p.2)
  let z' : ℂ := ∑ q : A × B, (star (x q.1) * star (y q.2)) * v q
  have hstar : z' = star z := by
    change (∑ q : A × B, (star (x q.1) * star (y q.2)) * v q) =
      star (∑ q : A × B, star (v q) * (x q.1 * y q.2))
    rw [star_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_mul, star_mul, star_star]
    ring
  have hEq : (star v ⬝ᵥ (productOuter x y).mulVec v) = z * z' := by
    change (∑ p : A × B, star (v p) *
        ∑ q : A × B, (x p.1 * y p.2) * (star (x q.1 * y q.2)) * v q) =
      (∑ p : A × B, star (v p) * (x p.1 * y p.2)) *
        (∑ q : A × B, (star (x q.1) * star (y q.2)) * v q)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_mul]
    ring
  rw [hEq, hstar]
  have hre : (z * star z).re = z.re * z.re + z.im * z.im := by
    simp [Complex.mul_re]
  rw [hre]
  exact add_nonneg (mul_self_nonneg z.re) (mul_self_nonneg z.im)

theorem separable_partialTransposeB_quadForm_nonneg {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Operator (A × B)} (hsep : IsSeparable ρ) (v : A × B → ℂ) :
    0 ≤ (star v ⬝ᵥ (partialTransposeB ρ).mulVec v).re := by
  rcases hsep with ⟨r, x, y, rfl⟩
  rw [partialTransposeB_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [partialTransposeB_productOuter]
  exact quadForm_productOuter_nonneg (x k) (fun b => star (y k b)) v

/-- Indicator of the active `8 × 8` subspace inside `Fin 10 × Fin 10`. -/
def inSub8 (p : Fin 10 × Fin 10) : Prop :=
  p.1.val < 8 ∧ p.2.val < 8

instance : DecidablePred inSub8 := fun p => inferInstanceAs (Decidable (p.1.val < 8 ∧ p.2.val < 8))

/-- Unnormalized `d = 8` NPT Werner operator `47 I₈ - 6 SWAP₈` (Faisal, `arXiv:2611.34921v2`,
Theorem 2(b) and Section VI) embedded in `Fin 10 × Fin 10`. -/
def rawWerner8in10 : Operator (Fin 10 × Fin 10) :=
  Matrix.of fun p q =>
    if inSub8 p ∧ inSub8 q then
      (if p = q then (47 : ℂ) else 0) - (if p.1 = q.2 ∧ p.2 = q.1 then (6 : ℂ) else 0)
    else 0

/-- Normalized density operator `ρ_* = (47 I₈ - 6 SWAP₈) / 2960` (Faisal, `arXiv:2611.34921v2`,
Theorem 2(b), Proposition 6, and Section VI; with earlier one-bit unhalved trace-norm floor
`2 - √2 ≈ 0.586` following from Gao, `doi:10.5281/zenodo.24663540`, and Blakaj et al.,
`arXiv:2611.37775v2`, Eq. (79)) embedded on `ℂ¹⁰ ⊗ ℂ¹⁰`. -/
noncomputable def rhoStar : Operator (Fin 10 × Fin 10) :=
  ((1 : ℂ) / 2960) • rawWerner8in10

/-- Diagonal indicator projection onto `inSub8`. -/
def projSub8 : Operator (Fin 10 × Fin 10) :=
  Matrix.diagonal fun p => if inSub8 p then (1 : ℂ) else 0

/-- Antisymmetric operator `I₈ - SWAP₈` on `inSub8` (satisfies `Aᴴ * A = 2 A`). -/
def antisymSub8 : Operator (Fin 10 × Fin 10) :=
  Matrix.of fun p q =>
    if inSub8 p ∧ inSub8 q then
      (if p = q then (1 : ℂ) else 0) - (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0)
    else 0

lemma projSub8_conjTranspose : projSub8ᴴ = projSub8 := by
  ext p q
  by_cases hpq : p = q <;> simp [projSub8, Matrix.diagonal, hpq, eq_comm]

lemma projSub8_posSemidef : projSub8.PosSemidef := by
  have hsq : projSub8ᴴ * projSub8 = projSub8 := by
    rw [projSub8_conjTranspose]
    simp only [projSub8, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    by_cases h8 : inSub8 p <;> simp [h8]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self projSub8

lemma antisymSub8_conjTranspose : antisymSub8ᴴ = antisymSub8 := by
  ext p q
  simp only [Matrix.conjTranspose_apply, antisymSub8, Matrix.of_apply]
  by_cases hp : inSub8 p <;> by_cases hq : inSub8 q
  · have heq : (q = p) ↔ (p = q) := eq_comm
    have hsw : (q.1 = p.2 ∧ q.2 = p.1) ↔ (p.1 = q.2 ∧ p.2 = q.1) :=
      ⟨fun ⟨ha, hb⟩ => ⟨hb.symm, ha.symm⟩, fun ⟨ha, hb⟩ => ⟨hb.symm, ha.symm⟩⟩
    simp only [hp, hq, and_self, ↓reduceIte, heq, hsw]
    split_ifs <;> simp
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]

lemma antisymSub8_mul_self : antisymSub8ᴴ * antisymSub8 = (2 : ℂ) • antisymSub8 := by
  rw [antisymSub8_conjTranspose]
  ext p q
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hpq8 : inSub8 p ∧ inSub8 q
  · rcases hpq8 with ⟨hp8, hq8⟩
    have hps8 : inSub8 (p.2, p.1) := ⟨hp8.2, hp8.1⟩
    have hsum :
        (∑ r : Fin 10 × Fin 10, antisymSub8 p r * antisymSub8 r q) =
          (if p = q then (1 : ℂ) else 0) -
          (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0) -
          (if (p.2, p.1) = q then (1 : ℂ) else 0) +
          (if p.2 = q.2 ∧ p.1 = q.1 then (1 : ℂ) else 0) := by
      have hsplit : ∀ r : Fin 10 × Fin 10,
          antisymSub8 p r * antisymSub8 r q =
            (if r = p then antisymSub8 r q else 0) -
            (if r = (p.2, p.1) then antisymSub8 r q else 0) := by
        intro r
        by_cases hr8 : inSub8 r
        · have heqsw : (p.1 = r.2 ∧ p.2 = r.1) ↔ r = (p.2, p.1) := by
            rcases p with ⟨p1, p2⟩; rcases r with ⟨r1, r2⟩
            simp [Prod.ext_iff, and_comm, eq_comm]
          have heqp : (p = r) ↔ (r = p) := eq_comm
          simp only [antisymSub8, Matrix.of_apply, hp8, hr8, hq8, and_self, ↓reduceIte, heqsw, heqp]
          split_ifs <;> ring
        · have hne1 : r ≠ p := fun h => hr8 (h ▸ hp8)
          have hne2 : r ≠ (p.2, p.1) := fun h => hr8 (h ▸ hps8)
          simp [antisymSub8, hr8, hne1, hne2]
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [antisymSub8, Matrix.of_apply, hp8, hq8, hps8, and_self, ↓reduceIte]
      ring
    rw [hsum]
    have h1 : ((p.2, p.1) = q) ↔ (p.1 = q.2 ∧ p.2 = q.1) := by
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      simp [Prod.ext_iff, and_comm]
    have h2 : (p.2 = q.2 ∧ p.1 = q.1) ↔ (p = q) := by
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      simp [Prod.ext_iff, and_comm]
    simp only [antisymSub8, Matrix.of_apply, hp8, hq8, and_self, ↓reduceIte, h1, h2]
    ring
  · have hzero : ∀ r : Fin 10 × Fin 10, antisymSub8 p r * antisymSub8 r q = 0 := by
      intro r
      by_cases hp8 : inSub8 p
      · have hq8 : ¬ inSub8 q := fun h => hpq8 ⟨hp8, h⟩
        simp [antisymSub8, hq8]
      · simp [antisymSub8, hp8]
    simp_rw [hzero, Finset.sum_const_zero]
    simp [antisymSub8, hpq8]

lemma rawWerner8in10_eq_linComb :
    rawWerner8in10 = (41 : ℝ) • projSub8 + (3 : ℝ) • (antisymSub8ᴴ * antisymSub8) := by
  rw [antisymSub8_mul_self]
  ext p q
  by_cases hpq8 : inSub8 p ∧ inSub8 q
  · rcases hpq8 with ⟨hp8, hq8⟩
    by_cases hpq : p = q
    · subst hpq
      simp only [rawWerner8in10, projSub8, antisymSub8, Matrix.of_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.diagonal_apply_eq, hp8, and_self, ↓reduceIte,
        Complex.real_smul, smul_eq_mul]
      split_ifs <;> norm_num
    · simp only [rawWerner8in10, projSub8, antisymSub8, Matrix.of_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.diagonal_apply_ne _ hpq, hp8, hq8, and_self, hpq, ↓reduceIte,
        Complex.real_smul, smul_eq_mul]
      split_ifs <;> norm_num
  · by_cases hpq : p = q
    · subst hpq
      have hp8 : ¬ inSub8 p := fun h => hpq8 ⟨h, h⟩
      simp [rawWerner8in10, projSub8, antisymSub8, hp8]
    · simp [rawWerner8in10, projSub8, antisymSub8, hpq8, Matrix.diagonal_apply_ne _ hpq]

lemma rawWerner8in10_posSemidef : rawWerner8in10.PosSemidef := by
  rw [rawWerner8in10_eq_linComb]
  exact (projSub8_posSemidef.smul (by norm_num : (0 : ℝ) ≤ 41)).add
    ((Matrix.posSemidef_conjTranspose_mul_self antisymSub8).smul (by norm_num : (0 : ℝ) ≤ 3))

private lemma sum_fin10_prod_diag :
    (∑ i : Fin 10, ∑ j : Fin 10,
      if i.val < 8 ∧ j.val < 8 then (47 : ℤ) - (if i = j then 6 else 0) else 0) = 2960 := by
  decide

lemma rawWerner8in10_trace : rawWerner8in10.trace = (2960 : ℂ) := by
  have h : rawWerner8in10.trace =
      ↑(∑ i : Fin 10, ∑ j : Fin 10,
        if i.val < 8 ∧ j.val < 8 then (47 : ℤ) - (if i = j then 6 else 0) else 0) := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag, rawWerner8in10, Matrix.of_apply, inSub8, and_self]
    by_cases hij : i.val < 8 ∧ j.val < 8
    · have hswap : (i = j ∧ j = i) ↔ i = j := ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
      simp [hij, hswap]
    · simp [hij]
  rw [h, sum_fin10_prod_diag]
  norm_num

theorem rhoStar_isDensity : IsDensity rhoStar := by
  refine ⟨?_, ?_⟩
  · have hEq : rhoStar = ((1 / 2960 : ℝ)) • rawWerner8in10 := by
      ext p q
      simp [rhoStar, Complex.real_smul]
    rw [hEq]
    exact rawWerner8in10_posSemidef.smul (by norm_num)
  · simp [rhoStar, Matrix.trace_smul, rawWerner8in10_trace]

/-- Maximally entangled witness vector `u₈ = ∑_{i < 8} |i, i⟩` on `ℂ¹⁰ ⊗ ℂ¹⁰`. -/
def witnessU8 : Fin 10 × Fin 10 → ℂ :=
  fun p => if p.1 = p.2 ∧ p.1.val < 8 then 1 else 0

private lemma sum_fin10_pt_witness_int :
    (∑ i : Fin 10, ∑ j : Fin 10,
      if i.val < 8 ∧ j.val < 8 then (if i = j then (47 : ℤ) else 0) - 6 else 0) = -8 := by
  decide

lemma rawWerner8in10_pt_witness :
    (star witnessU8 ⬝ᵥ (partialTransposeB rawWerner8in10).mulVec witnessU8) = (-8 : ℂ) := by
  have hrow : ∀ p : Fin 10 × Fin 10,
      p.1 = p.2 → p.1.val < 8 →
      (partialTransposeB rawWerner8in10).mulVec witnessU8 p =
        ∑ j : Fin 10, if j.val < 8 then ((if p.1 = j then (47 : ℂ) else 0) - 6) else 0 := by
    intro p hp12 hp8
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · by_cases hj8 : j.val < 8
      · have hsub2 : inSub8 (p.2, j) := ⟨hp12 ▸ hp8, hj8⟩
        have hsub3 : inSub8 (j, p.2) := ⟨hj8, hp12 ▸ hp8⟩
        have hswap : (p.2 = j ∧ j = p.2) ↔ p.2 = j := ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
        simp [partialTransposeB, rawWerner8in10, witnessU8, hj8, hsub2, hsub3, hswap, hp12]
      · simp [witnessU8, hj8]
    · intro k _ hkj
      have hne : ¬ (j = k ∧ j.val < 8) := fun h => hkj h.1.symm
      simp [witnessU8, hne]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have htot : (star witnessU8 ⬝ᵥ (partialTransposeB rawWerner8in10).mulVec witnessU8) =
      ∑ i : Fin 10, ∑ j : Fin 10,
        if i.val < 8 ∧ j.val < 8 then ((if i = j then (47 : ℂ) else 0) - 6) else 0 := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · by_cases hi8 : i.val < 8
      · simp only [Pi.star_apply, witnessU8, true_and, hi8, ↓reduceIte, star_one, one_mul]
        rw [hrow (i, i) rfl hi8]
      · simp [Pi.star_apply, witnessU8, hi8]
    · intro k _ hki
      have hne : ¬ (i = k ∧ i.val < 8) := fun h => hki h.1.symm
      simp [Pi.star_apply, witnessU8, hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [htot]
  have hcast :
      (∑ i : Fin 10, ∑ j : Fin 10,
        if i.val < 8 ∧ j.val < 8 then ((if i = j then (47 : ℂ) else 0) - 6) else 0) =
      ↑(∑ i : Fin 10, ∑ j : Fin 10,
        if i.val < 8 ∧ j.val < 8 then ((if i = j then (47 : ℤ) else 0) - 6) else 0) := by
    push_cast
    rfl
  rw [hcast, sum_fin10_pt_witness_int]
  norm_num

theorem rhoStar_not_separable : ¬ IsSeparable rhoStar := by
  intro hsep
  have hnonneg := separable_partialTransposeB_quadForm_nonneg hsep witnessU8
  have hscale :
      (star witnessU8 ⬝ᵥ (partialTransposeB rhoStar).mulVec witnessU8) =
        ((1 : ℂ) / 2960) *
          (star witnessU8 ⬝ᵥ (partialTransposeB rawWerner8in10).mulVec witnessU8) := by
    simp only [rhoStar, partialTransposeB, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hscale, rawWerner8in10_pt_witness] at hnonneg
  norm_num at hnonneg

/-! ## Section 2: Polar Factorization, Variational Duality, and Core `traceNorm` Bounds -/

lemma cfc_abs_eq_hermitian_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) :
    CFC.abs M = (Matrix.isHermitian_conjTranspose_mul_self M).cfc Real.sqrt := by
  have hpos : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  change CFC.sqrt (Mᴴ * M) = (Matrix.isHermitian_conjTranspose_mul_self M).cfc Real.sqrt
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ (Mᴴ * M) hpos.nonneg, hpos.1.cfc_eq]
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  ext i
  have hnn : 0 ≤ (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i :=
    hpos.eigenvalues_nonneg i
  simp only [Function.comp_apply, Real.coe_sqrt, Real.coe_toNNReal', max_eq_left hnn]

lemma trace_cfc_abs_eq_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) :
    (CFC.abs M).trace = (traceNorm M : ℂ) := by
  rw [cfc_abs_eq_hermitian_cfc_sqrt]
  simp only [Matrix.IsHermitian.cfc, conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal, Function.comp_apply,
    traceNorm, Complex.ofReal_sum]
  rfl

lemma re_trace_cfc_abs_eq_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) :
    ((CFC.abs M).trace).re = traceNorm M := by
  rw [trace_cfc_abs_eq_traceNorm, Complex.ofReal_re]

/-- Finite-dimensional square polar factorization `M = U * CFC.abs M` with unitary `U`. -/
lemma exists_unitary_mul_abs {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) :
    ∃ U : Matrix.unitaryGroup ι ℂ, M = (U : Operator ι) * CFC.abs M := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self M
  let hpos : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  let e := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  let s : Set ι := {i : ι | 0 < lam i}
  let w : ι → EuclideanSpace ℂ ι := fun i =>
    WithLp.toLp 2 (((Real.sqrt (lam i))⁻¹ : ℂ) • (M *ᵥ ⇑(e i)))
  have h_inner_Me : ∀ i j : ι,
      dotProduct (M *ᵥ ⇑(e j)) (star (M *ᵥ ⇑(e i))) =
        if i = j then (lam i : ℂ) else 0 := by
    intro i j
    rw [star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    change star ⇑(e i) ⬝ᵥ ((Mᴴ * M) *ᵥ ⇑(e j)) = _
    rw [hH.mulVec_eigenvectorBasis j, dotProduct_smul, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct]
    have horth := e.orthonormal
    rw [orthonormal_iff_ite] at horth
    rw [horth i j]
    by_cases hij : i = j
    · subst hij; simp [lam]
    · simp [hij]
  have hw_orth : Orthonormal ℂ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi_pos : 0 < lam i := hi
    have hsi_ne : (Real.sqrt (lam i) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hi_pos).ne'
    simp only [Set.domRestrict_apply, w, EuclideanSpace.inner_toLp_toLp]
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, h_inner_Me i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, star_inv₀]
      have hstar_re : star ((Real.sqrt (lam i) : ℂ)) = (Real.sqrt (lam i) : ℂ) := by simp
      rw [hstar_re]
      have hsq : (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ) = (lam i : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hi_pos.le
      rw [← hsq]
      field_simp [hsi_ne]
    · have hsub_ne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h => hij (Subtype.mk.inj h)
      simp [hij, hsub_ne]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hw_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let Wmat : Operator ι := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis
  have hW_mem : Wmat ∈ Matrix.unitaryGroup ι ℂ :=
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b
  let W : Matrix.unitaryGroup ι ℂ := ⟨Wmat, hW_mem⟩
  let V : Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary
  refine ⟨W * star V, ?_⟩
  have hW_col : ∀ j : ι, (W : Operator ι) *ᵥ Pi.single j 1 = ⇑(b j) := by
    intro j
    rw [Matrix.mulVec_single_one]
    rfl
  apply Matrix.toEuclideanLin.injective
  apply e.toBasis.ext
  intro j
  simp only [Matrix.toLpLin_apply, OrthonormalBasis.coe_toBasis]
  apply congrArg (WithLp.toLp 2)
  rw [cfc_abs_eq_hermitian_cfc_sqrt]
  change M *ᵥ ⇑(e j) =
    (((W * star V : Matrix.unitaryGroup ι ℂ) : Operator ι) *
      ((V : Operator ι) * Matrix.diagonal (Complex.ofReal ∘ Real.sqrt ∘ lam) *
        (star V : Operator ι))) *ᵥ ⇑(e j)
  have hVsV : (star V : Operator ι) * (V : Operator ι) = 1 := Unitary.coe_star_mul_self V
  have hprod :
      ((W * star V : Matrix.unitaryGroup ι ℂ) : Operator ι) *
        ((V : Operator ι) * Matrix.diagonal (Complex.ofReal ∘ Real.sqrt ∘ lam) *
          (star V : Operator ι)) =
      (W : Operator ι) * Matrix.diagonal (Complex.ofReal ∘ Real.sqrt ∘ lam) *
        (star V : Operator ι) := by
    have h1 :
        ((W * star V : Matrix.unitaryGroup ι ℂ) : Operator ι) *
          ((V : Operator ι) * Matrix.diagonal (Complex.ofReal ∘ Real.sqrt ∘ lam) *
            (star V : Operator ι)) =
        (W : Operator ι) * (((star V : Operator ι) * (V : Operator ι)) *
          (Matrix.diagonal (Complex.ofReal ∘ Real.sqrt ∘ lam) * (star V : Operator ι))) := by
      simp only [Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc]
    rw [h1, hVsV, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [hprod, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hVstar : (star V : Operator ι) *ᵥ ⇑(e j) = Pi.single j 1 :=
    hH.star_eigenvectorUnitary_mulVec j
  rw [hVstar, Matrix.diagonal_mulVec_single, Function.comp_apply, Function.comp_apply, mul_one]
  have hsingle_smul :
      Pi.single j ((Real.sqrt (lam j) : ℂ)) = ((Real.sqrt (lam j) : ℂ)) • Pi.single j (1 : ℂ) := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [hsingle_smul, Matrix.mulVec_smul, hW_col j]
  by_cases hj : 0 < lam j
  · have hbj : b j = w j := hb j hj
    rw [hbj]
    have hsj_ne : (Real.sqrt (lam j) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hj).ne'
    ext k
    change (M *ᵥ ⇑(e j)) k = (Real.sqrt (lam j) : ℂ) * (((Real.sqrt (lam j) : ℂ))⁻¹ * (M *ᵥ ⇑(e j)) k)
    rw [← mul_assoc, mul_inv_cancel₀ hsj_ne, one_mul]
  · have hnn : 0 ≤ lam j := hpos.eigenvalues_nonneg j
    have hlam0 : lam j = 0 := le_antisymm (not_lt.mp hj) hnn
    have hMe0 : M *ᵥ ⇑(e j) = 0 := by
      have hnorm0 : dotProduct (M *ᵥ ⇑(e j)) (star (M *ᵥ ⇑(e j))) = 0 := by
        simp [h_inner_Me j j, hlam0]
      exact dotProduct_star_self_eq_zero.mp (by simpa [dotProduct_comm] using hnorm0)
    simp [hlam0, hMe0]

lemma re_trace_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {A : Operator ι}
    (hA : A.PosSemidef) : 0 ≤ (A.trace).re :=
  (RCLike.nonneg_iff.mp hA.trace_nonneg).1

lemma im_trace_eq_zero_of_isHermitian {ι : Type*} [Fintype ι] {A : Operator ι}
    (hA : A.IsHermitian) : (A.trace).im = 0 := by
  have htr : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  exact Complex.conj_eq_iff_im.mp htr

lemma re_trace_le_of_le {ι : Type*} [Fintype ι] {A B : Operator ι}
    (hAB : A ≤ B) : (A.trace).re ≤ (B.trace).re := by
  have h := re_trace_nonneg_of_posSemidef (Matrix.le_iff.mp hAB)
  rw [Matrix.trace_sub, Complex.sub_re] at h
  linarith


/-- Every contraction `K` (`Kᴴ * K ≤ 1`) pairs with `M` below `traceNorm M`. -/
lemma re_trace_mul_le_traceNorm_of_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M K : Operator ι) (hK : Kᴴ * K ≤ 1) :
    ((K * M).trace).re ≤ traceNorm M := by
  obtain ⟨U, hM⟩ := exists_unitary_mul_abs M
  let C : Operator ι := K * (U : Operator ι)
  have hC : Cᴴ * C ≤ 1 := by
    have hpos : (1 - Kᴴ * K).PosSemidef := (Matrix.le_iff.mp hK)
    have hconj : ((U : Operator ι)ᴴ * (1 - Kᴴ * K) * (U : Operator ι)).PosSemidef :=
      hpos.conjTranspose_mul_mul_same (U : Operator ι)
    have hU : (U : Operator ι)ᴴ * (U : Operator ι) = 1 := Unitary.coe_star_mul_self U
    have hEq : (U : Operator ι)ᴴ * (1 - Kᴴ * K) * (U : Operator ι) = 1 - Cᴴ * C := by
      simp [C, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hU]
    rw [Matrix.le_iff, ← hEq]
    exact hconj
  have h2C : ((1 : Operator ι) + 1 - (C + Cᴴ)).PosSemidef := by
    have h1 : ((1 - C)ᴴ * (1 - C)).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (1 - C)
    have h2 : (1 - Cᴴ * C).PosSemidef := Matrix.le_iff.mp hC
    have hsum := h1.add h2
    have halg : (1 - C)ᴴ * (1 - C) + (1 - Cᴴ * C) = (1 : Operator ι) + 1 - (C + Cᴴ) := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rwa [halg] at hsum
  let A := CFC.abs M
  have hA0 : 0 ≤ A := CFC.abs_nonneg M
  let S := CFC.sqrt A
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg A
  have hSh : Sᴴ = S := hS0.posSemidef.isHermitian.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA0
  have hSconj : (S * ((1 : Operator ι) + 1 - (C + Cᴴ)) * Sᴴ).PosSemidef :=
    h2C.mul_mul_conjTranspose_same S
  have htr_nonneg := re_trace_nonneg_of_posSemidef hSconj
  have htr_SCS_herm : ((S * Cᴴ * S).trace).re = ((S * C * S).trace).re := by
    have hconjT : (S * C * S)ᴴ = S * Cᴴ * S := by
      simp [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc]
    rw [← hconjT, Matrix.trace_conjTranspose]
    simp
  have htr_expand :
      ((S * ((1 : Operator ι) + 1 - (C + Cᴴ)) * Sᴴ).trace).re =
        2 * (A.trace).re - 2 * ((S * C * S).trace).re := by
    rw [hSh]
    have hmat : S * ((1 : Operator ι) + 1 - (C + Cᴴ)) * S =
        (S * S + S * S) - (S * C * S + S * Cᴴ * S) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one]
    rw [hmat, hSS, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Complex.sub_re, Complex.add_re, Complex.add_re, htr_SCS_herm]
    ring
  have hSCS_eq : (K * M).trace = (S * C * S).trace := by
    calc (K * M).trace
        = (K * ((U : Operator ι) * A)).trace := by nth_rw 1 [hM]
      _ = (C * (S * S)).trace := by simp [C, A, hSS, Matrix.mul_assoc]
      _ = (S * C * S).trace := by
          rw [← Matrix.mul_assoc C S S, Matrix.trace_mul_cycle C S S, Matrix.mul_assoc]
  rw [hSCS_eq, ← re_trace_cfc_abs_eq_traceNorm M]
  linarith


/-- Attainment of `traceNorm M` by a unitary matrix. -/
lemma exists_unitary_re_trace_mul_eq_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Operator ι) :
    ∃ U : Matrix.unitaryGroup ι ℂ, (((U : Operator ι) * M).trace).re = traceNorm M := by
  obtain ⟨V, hM⟩ := exists_unitary_mul_abs M
  refine ⟨star V, ?_⟩
  have hV : ((star V : Matrix.unitaryGroup ι ℂ) : Operator ι) * (V : Operator ι) = 1 :=
    Unitary.coe_star_mul_self V
  have hmul : ((star V : Matrix.unitaryGroup ι ℂ) : Operator ι) * M = CFC.abs M := by
    calc ((star V : Matrix.unitaryGroup ι ℂ) : Operator ι) * M
        = (((star V : Matrix.unitaryGroup ι ℂ) : Operator ι) * (V : Operator ι)) *
            CFC.abs M := by nth_rw 1 [hM]; rw [Matrix.mul_assoc]
      _ = CFC.abs M := by rw [hV, Matrix.one_mul]
  rw [hmul, re_trace_cfc_abs_eq_traceNorm M]

lemma unitary_is_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : (U : Operator ι)ᴴ * (U : Operator ι) ≤ 1 := by
  have h : (U : Operator ι)ᴴ * (U : Operator ι) = 1 := Unitary.coe_star_mul_self U
  rw [h]

lemma traceNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) :
    0 ≤ traceNorm M := by
  rw [traceNorm]
  exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

lemma traceNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Operator ι) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨U, hU⟩ := exists_unitary_re_trace_mul_eq_traceNorm (A + B)
  have hA := re_trace_mul_le_traceNorm_of_contraction A (U : Operator ι) (unitary_is_contraction U)
  have hB := re_trace_mul_le_traceNorm_of_contraction B (U : Operator ι) (unitary_is_contraction U)
  rw [← hU, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  linarith


lemma traceNorm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B S : Operator ι) :
    traceNorm (A - B) ≤ traceNorm (A - S) + traceNorm (S - B) := by
  have h : A - B = (A - S) + (S - B) := by abel
  rw [h]
  exact traceNorm_add_le (A - S) (S - B)

lemma traceNorm_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) :
    traceNorm (-M) = traceNorm M := by
  have hle : ∀ X : Operator ι, traceNorm (-X) ≤ traceNorm X := by
    intro X
    obtain ⟨U, hU⟩ := exists_unitary_re_trace_mul_eq_traceNorm (-X)
    have hK : (- (U : Operator ι))ᴴ * (- (U : Operator ι)) ≤ 1 := by
      simpa using unitary_is_contraction U
    have h := re_trace_mul_le_traceNorm_of_contraction X (- (U : Operator ι)) hK
    have hEq : (((- (U : Operator ι)) * X).trace).re = (((U : Operator ι) * (-X)).trace).re := by
      simp
    linarith

  exact le_antisymm (hle M) (by simpa using hle (-M))

lemma traceNorm_sub_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Operator ι) :
    traceNorm (A - B) = traceNorm (B - A) := by
  have h : A - B = -(B - A) := by abel
  rw [h, traceNorm_neg]

lemma re_trace_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) :
    (M.trace).re ≤ traceNorm M := by
  simpa using re_trace_mul_le_traceNorm_of_contraction M 1 (by simp)

lemma neg_re_trace_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) :
    -(M.trace).re ≤ traceNorm M := by
  have hK : (- (1 : Operator ι))ᴴ * (- (1 : Operator ι)) ≤ 1 := by simp
  simpa using re_trace_mul_le_traceNorm_of_contraction M (-1) hK

lemma traceNorm_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Operator ι} (hA : A.PosSemidef) :
    traceNorm A = (A.trace).re := by
  rw [← re_trace_cfc_abs_eq_traceNorm A, CFC.abs_of_nonneg A hA.nonneg]

lemma traceNorm_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (M : Operator ι) :
    traceNorm (c • M) = ‖c‖ * traceNorm M := by
  rw [← re_trace_cfc_abs_eq_traceNorm, CFC.abs_smul, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, re_trace_cfc_abs_eq_traceNorm]

lemma transpose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) : (U : Operator ι)ᵀ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : (U : Operator ι) * (U : Operator ι)ᴴ = 1 := Unitary.coe_mul_star_self U
  have h2 : (U : Operator ι)ᴴ * (U : Operator ι) = 1 := Unitary.coe_star_mul_self U
  have hconjT : ((U : Operator ι)ᵀ)ᴴ = ((U : Operator ι)ᴴ)ᵀ := by
    ext i j; rfl
  change ((U : Operator ι)ᵀ) * ((U : Operator ι)ᵀ)ᴴ = 1
  rw [hconjT, ← Matrix.transpose_mul, h2, Matrix.transpose_one]

lemma traceNorm_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) :
    traceNorm Mᵀ = traceNorm M := by
  have hle : ∀ X : Operator ι, traceNorm Xᵀ ≤ traceNorm X := by
    intro X
    obtain ⟨U, hU⟩ := exists_unitary_re_trace_mul_eq_traceNorm Xᵀ
    let UT : Matrix.unitaryGroup ι ℂ := ⟨(U : Operator ι)ᵀ, transpose_mem_unitaryGroup U⟩
    have h := re_trace_mul_le_traceNorm_of_contraction X (UT : Operator ι) (unitary_is_contraction UT)
    have htr : (((UT : Operator ι) * X).trace).re = (((U : Operator ι) * Xᵀ).trace).re := by
      have h1 : (UT : Operator ι) * X = (Xᵀ * (U : Operator ι))ᵀ := by
        simp [UT, Matrix.transpose_mul]
      rw [h1, Matrix.trace_transpose, Matrix.trace_mul_comm]
    linarith

  exact le_antisymm (hle M) (by simpa using hle Mᵀ)

lemma traceNorm_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Operator ι) :
    traceNorm Mᴴ = traceNorm M := by
  have hle : ∀ X : Operator ι, traceNorm Xᴴ ≤ traceNorm X := by
    intro X
    obtain ⟨U, hU⟩ := exists_unitary_re_trace_mul_eq_traceNorm Xᴴ
    have h := re_trace_mul_le_traceNorm_of_contraction X ((U : Operator ι)ᴴ)
      (unitary_is_contraction (star U))
    have htr : ((((U : Operator ι)ᴴ) * X).trace).re = (((U : Operator ι) * Xᴴ).trace).re := by
      have h1 : ((U : Operator ι)ᴴ * X)ᴴ = Xᴴ * (U : Operator ι) := by simp
      have h2 : (((U : Operator ι)ᴴ * X)ᴴ).trace = star (((U : Operator ι)ᴴ * X).trace) :=
        Matrix.trace_conjTranspose _
      have hre : ((((U : Operator ι)ᴴ * X)ᴴ).trace).re = (((U : Operator ι)ᴴ * X).trace).re := by
        rw [h2]; simp
      rw [← hre, h1, Matrix.trace_mul_comm]
    linarith

  exact le_antisymm (hle M) (by simpa using hle Mᴴ)

lemma traceNorm_unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (M : Operator ι) :
    traceNorm ((U : Operator ι) * M) = traceNorm M := by
  have hle : ∀ (W : Matrix.unitaryGroup ι ℂ) (X : Operator ι),
      traceNorm ((W : Operator ι) * X) ≤ traceNorm X := by
    intro W X
    obtain ⟨V, hV⟩ := exists_unitary_re_trace_mul_eq_traceNorm ((W : Operator ι) * X)
    have hVW := re_trace_mul_le_traceNorm_of_contraction X
      (((V * W : Matrix.unitaryGroup ι ℂ) : Operator ι)) (unitary_is_contraction (V * W))
    simpa [Submonoid.coe_mul, Matrix.mul_assoc, hV] using hVW
  refine le_antisymm (hle U M) ?_
  have h2 := hle (star U) ((U : Operator ι) * M)
  have hU : ((star U : Matrix.unitaryGroup ι ℂ) : Operator ι) * (U : Operator ι) = 1 :=
    Unitary.coe_star_mul_self U
  simpa [← Matrix.mul_assoc, hU] using h2

lemma traceNorm_mul_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Operator ι) (U : Matrix.unitaryGroup ι ℂ) :
    traceNorm (M * (U : Operator ι)) = traceNorm M := by
  rw [← traceNorm_conjTranspose (M * (U : Operator ι)), Matrix.conjTranspose_mul,
    show (U : Operator ι)ᴴ = ((star U : Matrix.unitaryGroup ι ℂ) : Operator ι) from rfl,
    traceNorm_unitary_mul, traceNorm_conjTranspose]

/-- **Powers–Størmer & Root-Fidelity Trace-Norm Inequality**:
For any positive semidefinite `A, B`, `2 ‖√A √B‖₁ + ‖A - B‖₁ ≥ Re(tr A) + Re(tr B)`. -/
theorem powers_stormer_root_fidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Operator ι) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.trace).re + (B.trace).re ≤
      2 * traceNorm (CFC.sqrt A * CFC.sqrt B) + traceNorm (A - B) := by
  let X := CFC.sqrt A
  let Y := CFC.sqrt B
  have hX : X.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hY : Y.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hX2 : X * X = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hY2 : Y * Y = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  let H := X - Y
  have hH : H.IsHermitian := hX.isHermitian.sub hY.isHermitian
  let V := hH.eigenvectorUnitary
  let mu := hH.eigenvalues
  let sgn : ι → ℂ := fun i => if 0 ≤ mu i then 1 else -1
  let D : Operator ι := Matrix.diagonal sgn
  have hD_sq : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hmi : 0 ≤ mu i <;> simp [sgn, hmi]
    · simp [hij]
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hmi : 0 ≤ mu i <;> simp [D, sgn, hmi]
    · simp [D, hij, eq_comm]
  let Vm : Operator ι := (V : Operator ι)
  have hVsV : Vmᴴ * Vm = 1 := Unitary.coe_star_mul_self V
  have hVVs : Vm * Vmᴴ = 1 := Unitary.coe_mul_star_self V
  let Umat : Operator ι := Vm * D * Vmᴴ
  have hU_herm : Umatᴴ = Umat := by
    simp [Umat, Matrix.conjTranspose_mul, hD_herm, Matrix.mul_assoc]
  have hU_sq : Umat * Umat = 1 := by
    have h1 : Umat * Umat = Vm * (D * ((Vmᴴ * Vm) * (D * Vmᴴ))) := by
      simp only [Umat, Matrix.mul_assoc]
    rw [h1, hVsV, Matrix.one_mul, ← Matrix.mul_assoc D D Vmᴴ, hD_sq, Matrix.one_mul, hVVs]
  have hU_contr : Umatᴴ * Umat ≤ 1 := by rw [hU_herm, hU_sq]
  have hH_spec : H = Vm * Matrix.diagonal (Complex.ofReal ∘ mu) * Vmᴴ := hH.spectral_theorem
  let absMu : ι → ℂ := fun i => ((|mu i| : ℝ) : ℂ)
  have hDsgn_mu : D * Matrix.diagonal (Complex.ofReal ∘ mu) = Matrix.diagonal absMu := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    by_cases hmi : 0 ≤ mu i
    · simp [sgn, absMu, hmi, abs_of_nonneg hmi]
    · have hlt : mu i < 0 := not_le.mp hmi
      simp [sgn, absMu, hmi, abs_of_neg hlt]
  have hmu_Dsgn : Matrix.diagonal (Complex.ofReal ∘ mu) * D = Matrix.diagonal absMu := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    by_cases hmi : 0 ≤ mu i
    · simp [sgn, absMu, hmi, abs_of_nonneg hmi]
    · have hlt : mu i < 0 := not_le.mp hmi
      simp [sgn, absMu, hmi, abs_of_neg hlt]
  let absH : Operator ι := Vm * Matrix.diagonal absMu * Vmᴴ
  have hUH : Umat * H = absH := by
    have h1 : Umat * H =
        Vm * (D * ((Vmᴴ * Vm) * (Matrix.diagonal (Complex.ofReal ∘ mu) * Vmᴴ))) := by
      nth_rw 1 [hH_spec]; simp only [Umat, Matrix.mul_assoc]
    rw [h1, hVsV, Matrix.one_mul, ← Matrix.mul_assoc D _ Vmᴴ, hDsgn_mu]
    simp only [absH, Matrix.mul_assoc]
  have hHU : H * Umat = absH := by
    have h1 : H * Umat =
        Vm * (Matrix.diagonal (Complex.ofReal ∘ mu) * ((Vmᴴ * Vm) * (D * Vmᴴ))) := by
      nth_rw 1 [hH_spec]; simp only [Umat, Matrix.mul_assoc]
    rw [h1, hVsV, Matrix.one_mul, ← Matrix.mul_assoc _ D Vmᴴ, hmu_Dsgn]
    simp only [absH, Matrix.mul_assoc]
  have hAB_id : (2 : ℂ) • (A - B) = (X + Y) * H + H * (X + Y) := by
    simp only [H, ← hX2, ← hY2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      two_smul]
    abel
  have htr_UAB : (2 : ℝ) * ((Umat * (A - B)).trace).re = (2 : ℝ) * ((absH * (X + Y)).trace).re := by
    have h1 : (Umat * ((2 : ℂ) • (A - B))).trace = (2 : ℂ) * (absH * (X + Y)).trace := by
      rw [hAB_id, Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc Umat H, hUH,
        ← Matrix.mul_assoc Umat (X + Y) H, Matrix.trace_mul_cycle Umat (X + Y) H, hHU, two_mul]
    rw [Matrix.mul_smul, Matrix.trace_smul] at h1
    have hre := congrArg Complex.re h1
    simpa [Complex.mul_re] using hre
  let Ktilde : Operator ι := Vmᴴ * (X + Y) * Vm
  have htr_absH : ((absH * (X + Y)).trace).re = ∑ i : ι, |mu i| * (Ktilde i i).re := by
    have hcyc : (absH * (X + Y)).trace = (Matrix.diagonal absMu * Ktilde).trace := by
      have h1 : absH * (X + Y) = Vm * (Matrix.diagonal absMu * (Vmᴴ * (X + Y))) := by
        simp only [absH, Matrix.mul_assoc]
      have h2 : Matrix.diagonal absMu * (Vmᴴ * (X + Y)) * Vm = Matrix.diagonal absMu * Ktilde := by
        simp only [Ktilde, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm, h2]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag, absMu, Complex.mul_re]
  have hK_diag : ∀ i : ι, |mu i| ≤ (Ktilde i i).re := by
    intro i
    let vi : ι → ℂ := ⇑(hH.eigenvectorBasis i)
    have hvi : Vm *ᵥ Pi.single i 1 = vi := hH.eigenvectorUnitary_mulVec i
    have hX_nn : 0 ≤ (star vi ⬝ᵥ (X *ᵥ vi)).re := hX.re_dotProduct_nonneg vi
    have hY_nn : 0 ≤ (star vi ⬝ᵥ (Y *ᵥ vi)).re := hY.re_dotProduct_nonneg vi
    have hH_ev : (star vi ⬝ᵥ (H *ᵥ vi)).re = mu i := (hH.eigenvalues_eq i).symm
    have hK_ii : Ktilde i i = star vi ⬝ᵥ ((X + Y) *ᵥ vi) := by
      have hsingle : Ktilde i i = star (Pi.single i (1 : ℂ)) ⬝ᵥ (Ktilde *ᵥ Pi.single i 1) := by
        simp
      rw [hsingle]
      have hmulv : Ktilde *ᵥ Pi.single i 1 = Vmᴴ *ᵥ ((X + Y) *ᵥ vi) := by
        simp only [Ktilde, ← Matrix.mulVec_mulVec, hvi]
      rw [hmulv, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hvi]
    have hsum_re : (Ktilde i i).re = (star vi ⬝ᵥ (X *ᵥ vi)).re + (star vi ⬝ᵥ (Y *ᵥ vi)).re := by
      rw [hK_ii, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hdiff_re : mu i = (star vi ⬝ᵥ (X *ᵥ vi)).re - (star vi ⬝ᵥ (Y *ᵥ vi)).re := by
      rw [← hH_ev]
      simp [H, Matrix.sub_mulVec, dotProduct_sub]
    rw [abs_le]
    constructor <;> linarith
  have hH2_tr : ((H * H).trace).re = ∑ i : ι, (mu i) ^ 2 := by
    have hH2 : H * H = Vm *
        (Matrix.diagonal (Complex.ofReal ∘ mu) * Matrix.diagonal (Complex.ofReal ∘ mu)) * Vmᴴ := by
      have h1 : H * H =
          Vm * (Matrix.diagonal (Complex.ofReal ∘ mu) *
            ((Vmᴴ * Vm) * (Matrix.diagonal (Complex.ofReal ∘ mu) * Vmᴴ))) := by
        nth_rw 1 [hH_spec]; nth_rw 1 [hH_spec]; simp only [Matrix.mul_assoc]
      rw [h1, hVsV, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    have htr_cyc : (H * H).trace =
        (Matrix.diagonal (Complex.ofReal ∘ mu) * Matrix.diagonal (Complex.ofReal ∘ mu)).trace := by
      rw [hH2, Matrix.trace_mul_comm, ← Matrix.mul_assoc Vmᴴ Vm, hVsV, Matrix.one_mul]
    rw [htr_cyc, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq, Complex.mul_re]
  have hsum_sq_le : (∑ i : ι, (mu i) ^ 2) ≤ ∑ i : ι, |mu i| * (Ktilde i i).re := by
    refine Finset.sum_le_sum fun i _ => ?_
    have habs_sq : (mu i) ^ 2 = |mu i| * |mu i| := by rw [← sq_abs, sq]
    rw [habs_sq]
    exact mul_le_mul_of_nonneg_left (hK_diag i) (abs_nonneg (mu i))
  have hH2_expand : ((H * H).trace).re =
      (A.trace).re + (B.trace).re - 2 * ((X * Y).trace).re := by
    have hexp : H * H = A + B - (X * Y + Y * X) := by
      simp only [H, ← hX2, ← hY2, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hexp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_mul_comm Y X, Complex.sub_re, Complex.add_re, Complex.add_re]
    ring
  have hdiff_bound : ((H * H).trace).re ≤ traceNorm (A - B) := by
    have h1 := re_trace_mul_le_traceNorm_of_contraction (A - B) Umat hU_contr
    linarith

  have hXY_bound : ((X * Y).trace).re ≤ traceNorm (X * Y) := re_trace_le_traceNorm (X * Y)
  linarith


/-- **Sharp Three-Operator Single-Bit Trace-Norm Inequality**:
For all `A, B, S ≥ 0`, `3 ‖A - S‖₁ + 3 ‖B - S‖₁ + 4 ‖√A √B‖₁ ≥ Re(tr A) + Re(tr B) + 2 Re(tr S)`. -/
theorem three_operator_bit_ineq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B S : Operator ι) (hA : A.PosSemidef) (hB : B.PosSemidef) (hS : S.PosSemidef) :
    (A.trace).re + (B.trace).re + 2 * (S.trace).re ≤
      3 * traceNorm (A - S) + 3 * traceNorm (B - S) +
        4 * traceNorm (CFC.sqrt A * CFC.sqrt B) := by
  have hps := powers_stormer_root_fidelity A B hA hB
  have htri : traceNorm (A - B) ≤ traceNorm (A - S) + traceNorm (B - S) := by
    have h := traceNorm_sub_le A B S
    rwa [traceNorm_sub_comm S B] at h
  have htrA : ((S - A).trace).re ≤ traceNorm (A - S) := by
    have h := neg_re_trace_le_traceNorm (A - S)
    rw [Matrix.trace_sub, Complex.sub_re] at h
    rw [Matrix.trace_sub, Complex.sub_re]
    linarith

  have htrB : ((S - B).trace).re ≤ traceNorm (B - S) := by
    have h := neg_re_trace_le_traceNorm (B - S)
    rw [Matrix.trace_sub, Complex.sub_re] at h
    rw [Matrix.trace_sub, Complex.sub_re]
    linarith

  have _ := hS
  rw [Matrix.trace_sub, Complex.sub_re] at htrA htrB
  linarith


lemma cfc_sqrt_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Operator ι} (hA : A.PosSemidef) :
    CFC.sqrt Aᵀ = (CFC.sqrt A)ᵀ := by
  have hAT : Aᵀ.PosSemidef := hA.transpose
  have hS : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hST : ((CFC.sqrt A)ᵀ).PosSemidef := hS.transpose
  rw [CFC.sqrt_eq_iff Aᵀ (CFC.sqrt A)ᵀ hAT.nonneg hST.nonneg,
    ← Matrix.transpose_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Purification root-fidelity identity (`Lemma 5.2` of OpenAI 2026):
when `W * Wᴴ = R`, `‖√((Wᴴ D₀ W)ᵀ) √((Wᴴ D₁ W)ᵀ)‖₁ = ‖√D₀ R √D₁‖₁`. -/
theorem traceNorm_sqrt_transpose_purification {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W R D0 D1 : Operator ι) (hW : W * Wᴴ = R)
    (hD0 : D0.PosSemidef) (hD1 : D1.PosSemidef) :
    traceNorm (CFC.sqrt (Wᴴ * D0 * W)ᵀ * CFC.sqrt (Wᴴ * D1 * W)ᵀ) =
      traceNorm (CFC.sqrt D0 * R * CFC.sqrt D1) := by
  let τ0 := Wᴴ * D0 * W
  let τ1 := Wᴴ * D1 * W
  have hτ0 : τ0.PosSemidef := hD0.conjTranspose_mul_mul_same W
  have hτ1 : τ1.PosSemidef := hD1.conjTranspose_mul_mul_same W
  rw [cfc_sqrt_transpose hτ0, cfc_sqrt_transpose hτ1, ← Matrix.transpose_mul,
    traceNorm_transpose]
  let F0 := CFC.sqrt D0 * W
  let F1 := CFC.sqrt D1 * W
  have hS0 : (CFC.sqrt D0).PosSemidef := (CFC.sqrt_nonneg D0).posSemidef
  have hS1 : (CFC.sqrt D1).PosSemidef := (CFC.sqrt_nonneg D1).posSemidef
  have habs0 : CFC.abs F0 = CFC.sqrt τ0 := by
    change CFC.sqrt (F0ᴴ * F0) = CFC.sqrt τ0
    congr 1
    calc F0ᴴ * F0
        = Wᴴ * ((CFC.sqrt D0)ᴴ * CFC.sqrt D0) * W := by
          simp [F0, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = τ0 := by
          rw [hS0.isHermitian.eq, CFC.sqrt_mul_sqrt_self D0 hD0.nonneg]
  have habs1 : CFC.abs F1 = CFC.sqrt τ1 := by
    change CFC.sqrt (F1ᴴ * F1) = CFC.sqrt τ1
    congr 1
    calc F1ᴴ * F1
        = Wᴴ * ((CFC.sqrt D1)ᴴ * CFC.sqrt D1) * W := by
          simp [F1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = τ1 := by
          rw [hS1.isHermitian.eq, CFC.sqrt_mul_sqrt_self D1 hD1.nonneg]
  obtain ⟨U0, hF0⟩ := exists_unitary_mul_abs F0
  obtain ⟨U1, hF1⟩ := exists_unitary_mul_abs F1
  rw [habs0] at hF0
  rw [habs1] at hF1
  have hprod : F0 * F1ᴴ =
      (U0 : Operator ι) * (CFC.sqrt τ0 * CFC.sqrt τ1) * ((star U1 : Matrix.unitaryGroup ι ℂ) : Operator ι) := by
    have hτ1s : (CFC.sqrt τ1)ᴴ = CFC.sqrt τ1 :=
      (CFC.sqrt_nonneg τ1).posSemidef.isHermitian.eq
    have hU1s : (U1 : Operator ι)ᴴ = ((star U1 : Matrix.unitaryGroup ι ℂ) : Operator ι) := rfl
    calc F0 * F1ᴴ
        = ((U0 : Operator ι) * CFC.sqrt τ0) * ((U1 : Operator ι) * CFC.sqrt τ1)ᴴ := by
          rw [← hF0, ← hF1]
      _ = (U0 : Operator ι) * (CFC.sqrt τ0 * CFC.sqrt τ1) *
            ((star U1 : Matrix.unitaryGroup ι ℂ) : Operator ι) := by
          simp only [Matrix.conjTranspose_mul, hτ1s, hU1s, Matrix.mul_assoc]
  have hFR : F0 * F1ᴴ = CFC.sqrt D0 * R * CFC.sqrt D1 := by
    calc F0 * F1ᴴ
        = CFC.sqrt D0 * (W * Wᴴ) * (CFC.sqrt D1)ᴴ := by
          simp [F0, F1, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = CFC.sqrt D0 * R * CFC.sqrt D1 := by
          rw [hW, hS1.isHermitian.eq]
  have hcomm : traceNorm (CFC.sqrt τ1 * CFC.sqrt τ0) = traceNorm (CFC.sqrt τ0 * CFC.sqrt τ1) := by
    have h0h := (CFC.sqrt_nonneg τ0).posSemidef.isHermitian.eq
    have h1h := (CFC.sqrt_nonneg τ1).posSemidef.isHermitian.eq
    rw [← traceNorm_conjTranspose (CFC.sqrt τ1 * CFC.sqrt τ0),
      Matrix.conjTranspose_mul, h0h, h1h]
  rw [hcomm, ← hFR, hprod, traceNorm_mul_unitary, traceNorm_unitary_mul]

/-! ## Section 3: Exact Two-Transcript Public-Coin Optimality (`gap ≤ 2 / 3` on Every State) -/

/-- **Two-Transcript Public-Coin Optimality Theorem**:
For *every* bipartite purification `W` satisfying `(W * Wᴴ).trace = 1` (including product states
and maximally entangled states alike), the explicit 2-transcript public-coin protocol
(`p₀ = 1/3, s₀ = 2/3; p₁ = 2/3, s₁ = 1/3`) achieves unhalved trace-norm error exactly `2 / 3`.
Hence `FiniteTranscriptBitGap W gap` implies `gap ≤ 2 / 3`. -/
theorem finiteTranscriptBitGap_le_two_thirds {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (W : Operator (A × B)) (hW_tr : (W * Wᴴ).trace = 1)
    {gap : ℝ} (hgap : FiniteTranscriptBitGap W gap) :
    gap ≤ 2 / 3 := by
  let ω : Operator (A × B) := (Wᴴ * W)ᵀ
  have hω_pos : ω.PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self W).transpose
  have hω_tr : ω.trace = 1 := by
    change ((Wᴴ * W)ᵀ).trace = 1
    rw [Matrix.trace_transpose, Matrix.trace_mul_comm, hW_tr]
  have hω_tn : traceNorm ω = 1 := by
    rw [traceNorm_of_posSemidef hω_pos, hω_tr, Complex.one_re]
  let X : Fin 2 → Fin 2 → Operator A := fun t i =>
    if t = 0 then (if i = 0 then (1 / 3 : ℝ) • (1 : Operator A) else 0)
    else (1 / 3 : ℝ) • (1 : Operator A)
  let Y : Fin 2 → Fin 2 → Operator B := fun t j =>
    if t = 0 then (if j = 0 then (1 : Operator B) else 0)
    else (1 / 2 : ℝ) • (1 : Operator B)
  let σ : Fin 2 → Operator (A × B) := fun t =>
    if t = 0 then (2 / 3 : ℝ) • ω else (1 / 3 : ℝ) • ω
  have honeA : (1 : Operator A).PosSemidef := Matrix.PosSemidef.one
  have honeB : (1 : Operator B).PosSemidef := Matrix.PosSemidef.one
  have hX_pos : ∀ t i, (X t i).PosSemidef := by
    intro t i
    fin_cases t <;> fin_cases i <;>
      simp only [X, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero]
    · exact honeA.smul (by norm_num)
    · exact Matrix.PosSemidef.zero
    · exact honeA.smul (by norm_num)
    · exact honeA.smul (by norm_num)
  have hY_pos : ∀ t j, (Y t j).PosSemidef := by
    intro t j
    fin_cases t <;> fin_cases j <;>
      simp only [Y, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero]
    · exact honeB
    · exact Matrix.PosSemidef.zero
    · exact honeB.smul (by norm_num)
    · exact honeB.smul (by norm_num)
  have hσ_pos : ∀ t, (σ t).PosSemidef := by
    intro t
    fin_cases t <;> simp only [σ, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero]
    · exact hω_pos.smul (by norm_num)
    · exact hω_pos.smul (by norm_num)
  have heve_smul : ∀ (a b : ℝ),
      eveBlock W (a • (1 : Operator A)) (b • (1 : Operator B)) = ((a * b : ℝ) : ℂ) • ω := by
    intro a b
    have hkr : (a • (1 : Operator A)) ⊗ₖ (b • (1 : Operator B)) =
        ((a * b : ℝ) : ℂ) • (1 : Operator (A × B)) := by
      ext p q
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;>
        simp [Matrix.kroneckerMap_apply, h1, h2, Complex.real_smul]
    simp [eveBlock, ω, hkr]
  have heve_zeroL : ∀ (M : Operator B), eveBlock W (0 : Operator A) M = 0 := by
    intro M
    have hkr : (0 : Operator A) ⊗ₖ M = 0 := by ext p q; simp [Matrix.kroneckerMap_apply]
    simp [eveBlock, hkr]
  have heve_zeroR : ∀ (M : Operator A), eveBlock W M (0 : Operator B) = 0 := by
    intro M
    have hkr : M ⊗ₖ (0 : Operator B) = 0 := by ext p q; simp [Matrix.kroneckerMap_apply]
    simp [eveBlock, hkr]
  have hτ_eval :
      eveBlock W (X 0 0) (Y 0 0) = ((1 / 3 : ℂ)) • ω ∧
      eveBlock W (X 0 0) (Y 0 1) = 0 ∧
      eveBlock W (X 0 1) (Y 0 0) = 0 ∧
      eveBlock W (X 0 1) (Y 0 1) = 0 ∧
      eveBlock W (X 1 0) (Y 1 0) = ((1 / 6 : ℂ)) • ω ∧
      eveBlock W (X 1 0) (Y 1 1) = ((1 / 6 : ℂ)) • ω ∧
      eveBlock W (X 1 1) (Y 1 0) = ((1 / 6 : ℂ)) • ω ∧
      eveBlock W (X 1 1) (Y 1 1) = ((1 / 6 : ℂ)) • ω := by
    have h1 : eveBlock W ((1 / 3 : ℝ) • (1 : Operator A)) (1 : Operator B) =
        ((1 / 3 : ℂ)) • ω := by
      have h1' := heve_smul (1 / 3 : ℝ) (1 : ℝ)
      have hone_smul : (1 : ℝ) • (1 : Operator B) = (1 : Operator B) := one_smul ℝ _
      rw [hone_smul] at h1'
      convert h1' using 2
      norm_num
    have h2 : eveBlock W ((1 / 3 : ℝ) • (1 : Operator A))
        ((1 / 2 : ℝ) • (1 : Operator B)) = ((1 / 6 : ℂ)) • ω := by
      convert heve_smul (1 / 3 : ℝ) (1 / 2 : ℝ) using 2
      norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [X, Y] using h1
    · simp [X, Y, heve_zeroR]
    · simp [X, Y, heve_zeroL]
    · simp [X, Y, heve_zeroL]
    · simpa [X, Y] using h2
    · simpa [X, Y] using h2
    · simpa [X, Y] using h2
    · simpa [X, Y] using h2
  rcases hτ_eval with ⟨h000, h001, h010, h011, h100, h101, h110, h111⟩
  have hσ0 : σ 0 = ((2 / 3 : ℝ) : ℂ) • ω := by
    ext p q; simp [σ, Complex.real_smul]
  have hσ1 : σ 1 = ((1 / 3 : ℝ) : ℂ) • ω := by
    ext p q; simp [σ, Complex.real_smul]
  have htr_τ : (∑ t : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, (eveBlock W (X t i) (Y t j)).trace) = 1 := by
    simp only [Fin.sum_univ_two]
    rw [h000, h001, h010, h011, h100, h101, h110, h111]
    simp [Matrix.trace_smul, hω_tr]
    norm_num
  have htr_σ : (∑ t : Fin 2, (σ t).trace) = 1 := by
    simp only [Fin.sum_univ_two]
    rw [hσ0, hσ1]
    simp [Matrix.trace_smul, hω_tr]
    norm_num
  have happ := hgap 2 X Y σ hX_pos hY_pos hσ_pos htr_τ htr_σ
  have htn_c : ∀ c : ℝ, traceNorm ((c : ℂ) • ω) = |c| := by
    intro c
    rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, hω_tn, mul_one]
  have hsum_val :
      (∑ t : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        traceNorm (eveBlock W (X t i) (Y t j) -
          (if i = j then (1 / 2 : ℂ) • σ t else 0))) = 2 / 3 := by
    simp only [Fin.sum_univ_two]
    rw [h000, h001, h010, h011, h100, h101, h110, h111, hσ0, hσ1]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, sub_zero]
    have e1 : ((1 / 3 : ℂ) • ω - (1 / 2 : ℂ) • (((2 / 3 : ℝ) : ℂ) • ω)) = ((0 : ℝ) : ℂ) • ω := by
      rw [smul_smul, ← sub_smul]; congr 1; norm_num
    have e2 : ((0 : Operator (A × B)) - (1 / 2 : ℂ) • (((2 / 3 : ℝ) : ℂ) • ω)) =
        ((- (1 / 3) : ℝ) : ℂ) • ω := by
      rw [zero_sub, smul_smul, ← neg_smul]; congr 1; norm_num
    have e3 : ((0 : Operator (A × B))) = ((0 : ℝ) : ℂ) • ω := by simp
    have e4 : ((1 / 6 : ℂ) • ω - (1 / 2 : ℂ) • (((1 / 3 : ℝ) : ℂ) • ω)) = ((0 : ℝ) : ℂ) • ω := by
      rw [smul_smul, ← sub_smul]; congr 1; norm_num
    have e5 : ((1 / 6 : ℂ) • ω) = ((1 / 6 : ℝ) : ℂ) • ω := by push_cast; rfl
    rw [e1, e2, e4, e5, e3]
    simp only [htn_c]
    norm_num
  linarith



/-! ## Section 4: Positive-Definite Operator Geometric Mean & Crossed-Coherence Theorem -/

lemma star_sum_elim {κ : Type*} (u v : κ → ℂ) :
    star (Sum.elim u v) = Sum.elim (star u) (star v) := by
  ext (i | i) <;> rfl

lemma fromBlocks_swap_posSemidef {κ : Type*} [Fintype κ]
    {A B C D : Operator κ} (h : (Matrix.fromBlocks A B C D).PosSemidef) :
    (Matrix.fromBlocks D C B A).PosSemidef := by
  have hs := (Matrix.posSemidef_submatrix_equiv (Equiv.sumComm κ κ)).mpr h
  have heq :
      (Matrix.fromBlocks A B C D).submatrix (Equiv.sumComm κ κ) (Equiv.sumComm κ κ) =
        Matrix.fromBlocks D C B A := by
    ext (i | i) (j | j) <;> rfl
  rwa [heq] at hs

lemma posDef_add_posSemidef {ι : Type*} [Fintype ι]
    {A B : Operator ι} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A + B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.add hB.isHermitian) fun x hx => ?_
  have h1 : 0 < star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ star x ⬝ᵥ (B *ᵥ x) := hB.dotProduct_mulVec_nonneg x
  rw [Matrix.add_mulVec, dotProduct_add]
  rw [Complex.pos_iff] at h1 ⊢
  rw [Complex.nonneg_iff] at h2
  refine ⟨by simp only [Complex.add_re]; linarith [h1.1, h2.1],
    by simp only [Complex.add_im]; linarith [h1.2, h2.2]⟩

lemma posDef_smul_of_pos {ι : Type*} [Fintype ι]
    {A : Operator ι} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hA.posSemidef.smul hc.le).isHermitian fun x hx => ?_
  have h1 : 0 < star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_pos hx
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  rw [Complex.pos_iff] at h1 ⊢
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hc h1.1
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [h1.2]

lemma posDef_pos_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : 0 < ε) : (ε • (1 : Operator ι)).PosDef :=
  posDef_smul_of_pos Matrix.PosDef.one hε

lemma posDef_of_posSemidef_add_pos_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Operator ι} (hP : P.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (P + ε • (1 : Operator ι)).PosDef := by
  rw [add_comm]
  exact posDef_add_posSemidef (posDef_pos_smul_one hε) hP

/-- Operator geometric mean `A # B = A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}` for `A, B > 0`. -/
noncomputable def geomMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Operator ι) : Operator ι :=
  CFC.sqrt A * CFC.sqrt (CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹) * CFC.sqrt A

lemma posDef_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Operator ι} (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  have hS_psd : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  rw [hS_psd.posDef_iff_isUnit]
  exact isUnit_of_mul_isUnit_left (hSS ▸ hA.isUnit)

lemma posSemidef_geomMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Operator ι} (hA : A.PosDef) (hB : B.PosDef) :
    (geomMean A B).PosSemidef := by
  have hAs : (CFC.sqrt A).IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hmid : (CFC.sqrt (CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹)).PosSemidef :=
    (CFC.sqrt_nonneg _).posSemidef
  have _ := hA; have _ := hB
  simpa [geomMean, hAs.eq, Matrix.mul_assoc] using
    hmid.mul_mul_conjTranspose_same (CFC.sqrt A)

lemma posDef_geomMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Operator ι} (hA : A.PosDef) (hB : B.PosDef) :
    (geomMean A B).PosDef := by
  have hAinv : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  have hAs : (CFC.sqrt A).PosDef := posDef_cfc_sqrt hA
  have hAinvs : (CFC.sqrt A⁻¹).PosDef := posDef_cfc_sqrt hAinv
  have hAinvs_h : (CFC.sqrt A⁻¹)ᴴ = CFC.sqrt A⁻¹ := hAinvs.isHermitian.eq
  have hinner : (CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹).PosDef := by
    nth_rw 1 [← hAinvs_h]
    exact hB.conjTranspose_mul_mul_same hAinvs.mulVec_injective
  have hmid : (CFC.sqrt (CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹)).PosDef := posDef_cfc_sqrt hinner
  have hpsd := posSemidef_geomMean hA hB
  rw [hpsd.posDef_iff_isUnit]
  exact (hAs.isUnit.mul hmid.isUnit).mul hAs.isUnit

lemma sqrt_mul_inv_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Operator ι} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A⁻¹ = 1 ∧ CFC.sqrt A⁻¹ * CFC.sqrt A = 1 := by
  have hAs : (CFC.sqrt A).PosDef := posDef_cfc_sqrt hA
  have hinv_eq : (CFC.sqrt A)⁻¹ = CFC.sqrt A⁻¹ := hA.posSemidef.inv_sqrt
  constructor
  · rw [← hinv_eq, Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hAs.isUnit)]
  · rw [← hinv_eq, Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hAs.isUnit)]

/-- Block positivity `[[A, A # B], [A # B, B]] ≥ 0`. -/
lemma fromBlocks_geomMean_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Operator ι} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A (geomMean A B) (geomMean A B) B).PosSemidef := by
  let S := CFC.sqrt (CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹)
  have hAinvs_h : (CFC.sqrt A⁻¹)ᴴ = CFC.sqrt A⁻¹ :=
    (CFC.sqrt_nonneg A⁻¹).posSemidef.isHermitian.eq
  have hinner_psd : (CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹).PosSemidef := by
    nth_rw 2 [← hAinvs_h]
    exact hB.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt A⁻¹)
  have hS_sq : S * S = CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hinner_psd.nonneg
  have hSh : Sᴴ = S := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hAsh : (CFC.sqrt A)ᴴ = CFC.sqrt A := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  rcases sqrt_mul_inv_sqrt hA with ⟨hAAi, hAiA⟩
  let L : Operator (ι ⊕ ι) := Matrix.fromBlocks (CFC.sqrt A) 0 (CFC.sqrt A * S) 0
  have hLL : L * Lᴴ = Matrix.fromBlocks A (geomMean A B) (geomMean A B) B := by
    simp only [L, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, hSh, hAsh,
      Matrix.mul_zero, add_zero]
    have h11 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    have h12 : CFC.sqrt A * (S * CFC.sqrt A) = geomMean A B := by
      simp [geomMean, S, Matrix.mul_assoc]
    have h21 : CFC.sqrt A * S * CFC.sqrt A = geomMean A B := rfl
    have h22 : (CFC.sqrt A * S) * (S * CFC.sqrt A) = B := by
      calc (CFC.sqrt A * S) * (S * CFC.sqrt A)
          = CFC.sqrt A * (S * S) * CFC.sqrt A := by simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt A * CFC.sqrt A⁻¹) * B * (CFC.sqrt A⁻¹ * CFC.sqrt A) := by
            rw [hS_sq]; simp only [Matrix.mul_assoc]
        _ = B := by rw [hAAi, hAiA, Matrix.one_mul, Matrix.mul_one]
    rw [h11, h12, h21, h22]
  rw [← hLL]
  exact Matrix.posSemidef_self_mul_conjTranspose L

lemma self_le_cfc_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Operator ι} (hG : G.IsHermitian) :
    G ≤ CFC.abs G := by
  rw [Matrix.le_iff]
  have hsub : CFC.abs G - G = 2 • G⁻ := CFC.abs_sub_self G hG
  have hneg : (0 : Operator ι) ≤ 2 • G⁻ := by
    rw [two_smul]
    exact add_nonneg (CFC.negPart_nonneg G) (CFC.negPart_nonneg G)
  rw [hsub]
  exact hneg.posSemidef

open scoped Matrix.Norms.L2Operator in
/-- Maximality of `A # B` (`Bhatia Thm. 4.1.3(iii)`):
if `G` is Hermitian and `[[A, G], [G, B]] ≥ 0`, then `G ≤ A # B`. -/
lemma le_geomMean_of_fromBlocks_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B G : Operator ι} (hA : A.PosDef) (hG : G.IsHermitian)
    (hblk : (Matrix.fromBlocks A G G B).PosSemidef) :
    G ≤ geomMean A B := by
  rcases hA.isUnit.nonempty_invertible with ⟨_⟩
  have hschur : (B - Gᴴ * A⁻¹ * G).PosSemidef := by
    have hblk' : (Matrix.fromBlocks A G Gᴴ B).PosSemidef := by rwa [hG.eq]
    exact (hA.fromBlocks₁₁ G B).mp hblk'
  rw [hG.eq] at hschur
  have hAinvs_h : (CFC.sqrt A⁻¹)ᴴ = CFC.sqrt A⁻¹ :=
    (CFC.sqrt_nonneg A⁻¹).posSemidef.isHermitian.eq
  have hAinv_sq : CFC.sqrt A⁻¹ * CFC.sqrt A⁻¹ = A⁻¹ :=
    CFC.sqrt_mul_sqrt_self A⁻¹ (Matrix.posDef_inv_iff.mpr hA).posSemidef.nonneg
  let Gt := CFC.sqrt A⁻¹ * G * CFC.sqrt A⁻¹
  let Bt := CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹
  have hGt_h : Gt.IsHermitian := by
    change Gtᴴ = Gt
    simp [Gt, Matrix.conjTranspose_mul, hAinvs_h, hG.eq, Matrix.mul_assoc]
  have hGt2_le_Bt : Gtᴴ * Gt ≤ Bt := by
    rw [Matrix.le_iff]
    have hconj := hschur.mul_mul_conjTranspose_same (CFC.sqrt A⁻¹)
    rw [hAinvs_h] at hconj
    have halg : CFC.sqrt A⁻¹ * (B - G * A⁻¹ * G) * CFC.sqrt A⁻¹ = Bt - Gtᴴ * Gt := by
      calc CFC.sqrt A⁻¹ * (B - G * A⁻¹ * G) * CFC.sqrt A⁻¹
          = Bt - CFC.sqrt A⁻¹ * G * A⁻¹ * G * CFC.sqrt A⁻¹ := by
            simp only [Bt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = Bt - CFC.sqrt A⁻¹ * G * (CFC.sqrt A⁻¹ * CFC.sqrt A⁻¹) * G * CFC.sqrt A⁻¹ := by
            nth_rw 2 [← hAinv_sq]
        _ = Bt - Gtᴴ * Gt := by
            rw [hGt_h.eq]
            simp only [Gt, Matrix.mul_assoc]
    rwa [halg] at hconj
  have hSqrt_le : CFC.abs Gt ≤ CFC.sqrt Bt :=
    CFC.sqrt_le_sqrt (Gtᴴ * Gt) Bt hGt2_le_Bt
  have hGt_le : Gt ≤ CFC.sqrt Bt := (self_le_cfc_abs hGt_h).trans hSqrt_le
  have hAsh : (CFC.sqrt A)ᴴ = CFC.sqrt A := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  rcases sqrt_mul_inv_sqrt hA with ⟨hAAi, hAiA⟩
  have hfinal := (Matrix.le_iff.mp hGt_le).mul_mul_conjTranspose_same (CFC.sqrt A)
  rw [hAsh] at hfinal
  have halg2 : CFC.sqrt A * (CFC.sqrt Bt - Gt) * CFC.sqrt A = geomMean A B - G := by
    have hG_rec : CFC.sqrt A * Gt * CFC.sqrt A = G := by
      calc CFC.sqrt A * Gt * CFC.sqrt A
          = (CFC.sqrt A * CFC.sqrt A⁻¹) * G * (CFC.sqrt A⁻¹ * CFC.sqrt A) := by
            simp only [Gt, Matrix.mul_assoc]
        _ = G := by rw [hAAi, hAiA, Matrix.one_mul, Matrix.mul_one]
    simp only [geomMean, Bt, Matrix.mul_sub, Matrix.sub_mul, hG_rec]
  rw [Matrix.le_iff, ← halg2]
  exact hfinal

/-- Symmetry `A # B = B # A`. -/
lemma geomMean_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Operator ι} (hA : A.PosDef) (hB : B.PosDef) :
    geomMean A B = geomMean B A := by
  have h1 : geomMean B A ≤ geomMean A B :=
    le_geomMean_of_fromBlocks_posSemidef hA (posSemidef_geomMean hB hA).isHermitian
      (fromBlocks_swap_posSemidef (fromBlocks_geomMean_posSemidef hB hA))
  have h2 : geomMean A B ≤ geomMean B A :=
    le_geomMean_of_fromBlocks_posSemidef hB (posSemidef_geomMean hA hB).isHermitian
      (fromBlocks_swap_posSemidef (fromBlocks_geomMean_posSemidef hA hB))
  exact le_antisymm h2 h1

lemma geomMean_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Operator ι} (hA : A.PosDef) (hB : B.PosDef) :
    (geomMean A B)⁻¹ = geomMean A⁻¹ B⁻¹ := by
  have hAinv : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  have hBinv : B⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hB
  have hGM : (geomMean A B).PosDef := posDef_geomMean hA hB
  rcases sqrt_mul_inv_sqrt hA with ⟨hAAi, hAiA⟩
  let M1 := CFC.sqrt A⁻¹ * B * CFC.sqrt A⁻¹
  let M2 := CFC.sqrt A * B⁻¹ * CFC.sqrt A
  have hAinvs : (CFC.sqrt A⁻¹).PosDef := posDef_cfc_sqrt hAinv
  have hM1_pd : M1.PosDef := by
    have hh : (CFC.sqrt A⁻¹)ᴴ = CFC.sqrt A⁻¹ := hAinvs.isHermitian.eq
    dsimp [M1]
    nth_rw 1 [← hh]
    exact hB.conjTranspose_mul_mul_same hAinvs.mulVec_injective
  have hM1_M2 : M1 * M2 = 1 := by
    have hBBi : B * B⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B (isUnit_iff_isUnit_det _ |>.mp hB.isUnit)
    calc M1 * M2
        = CFC.sqrt A⁻¹ * (B * ((CFC.sqrt A⁻¹ * CFC.sqrt A) * (B⁻¹ * CFC.sqrt A))) := by
          simp only [M1, M2, Matrix.mul_assoc]
      _ = CFC.sqrt A⁻¹ * ((B * B⁻¹) * CFC.sqrt A) := by
          rw [hAiA, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBBi, Matrix.one_mul, hAiA]
  have hM2_eq_inv : M2 = M1⁻¹ := by
    have hM1_inv : M1⁻¹ * M1 = 1 :=
      Matrix.nonsing_inv_mul M1 (isUnit_iff_isUnit_det _ |>.mp hM1_pd.isUnit)
    calc M2 = (M1⁻¹ * M1) * M2 := by rw [hM1_inv, Matrix.one_mul]
      _ = M1⁻¹ * (M1 * M2) := by rw [Matrix.mul_assoc]
      _ = M1⁻¹ := by rw [hM1_M2, Matrix.mul_one]
  rcases sqrt_mul_inv_sqrt hM1_pd with ⟨hS12, _⟩
  have hAinv_inv : (A⁻¹)⁻¹ = A :=
    Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_isUnit_det _ |>.mp hA.isUnit)
  have hprod : geomMean A B * geomMean A⁻¹ B⁻¹ = 1 := by
    have hG2 : geomMean A⁻¹ B⁻¹ = CFC.sqrt A⁻¹ * CFC.sqrt M1⁻¹ * CFC.sqrt A⁻¹ := by
      simp only [geomMean, hAinv_inv, ← hM2_eq_inv, M2]
    rw [hG2]
    calc (CFC.sqrt A * CFC.sqrt M1 * CFC.sqrt A) *
            (CFC.sqrt A⁻¹ * CFC.sqrt M1⁻¹ * CFC.sqrt A⁻¹)
        = CFC.sqrt A * (CFC.sqrt M1 * ((CFC.sqrt A * CFC.sqrt A⁻¹) *
            (CFC.sqrt M1⁻¹ * CFC.sqrt A⁻¹))) := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt A * ((CFC.sqrt M1 * CFC.sqrt M1⁻¹) * CFC.sqrt A⁻¹) := by
          rw [hAAi, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS12, Matrix.one_mul, hAAi]
  have hGM_left : (geomMean A B)⁻¹ * geomMean A B = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hGM.isUnit)
  calc (geomMean A B)⁻¹
      = (geomMean A B)⁻¹ * (geomMean A B * geomMean A⁻¹ B⁻¹) := by rw [hprod, Matrix.mul_one]
    _ = ((geomMean A B)⁻¹ * geomMean A B) * geomMean A⁻¹ B⁻¹ := by rw [Matrix.mul_assoc]
    _ = geomMean A⁻¹ B⁻¹ := by rw [hGM_left, Matrix.one_mul]

private lemma sum_elim_dotProduct_elim {α β : Type*} [Fintype α] [Fintype β]
    (u1 : α → ℂ) (u2 : β → ℂ) (v1 : α → ℂ) (v2 : β → ℂ) :
    Sum.elim u1 u2 ⬝ᵥ Sum.elim v1 v2 = u1 ⬝ᵥ v1 + u2 ⬝ᵥ v2 := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma fromBlocks_diag_posSemidef {ι : Type*} [Fintype ι]
    {P Q : Operator ι} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P 0 0 Q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
    hP.isHermitian.eq, hQ.isHermitian.eq], fun x => ?_⟩
  have h1 : ((Matrix.fromBlocks P 0 0 Q) *ᵥ x) ∘ Sum.inl = P *ᵥ (x ∘ Sum.inl) := by
    nth_rw 1 [← Sum.elim_comp_inl_inr x]
    simp [Matrix.fromBlocks_mulVec]
  have h2 : ((Matrix.fromBlocks P 0 0 Q) *ᵥ x) ∘ Sum.inr = Q *ᵥ (x ∘ Sum.inr) := by
    nth_rw 1 [← Sum.elim_comp_inl_inr x]
    simp [Matrix.fromBlocks_mulVec]
  rw [← Sum.elim_comp_inl_inr ((Matrix.fromBlocks P 0 0 Q) *ᵥ x)]
  nth_rw 1 [← Sum.elim_comp_inl_inr x]
  rw [star_sum_elim, sum_elim_dotProduct_elim, h1, h2]
  exact add_nonneg (hP.dotProduct_mulVec_nonneg _) (hQ.dotProduct_mulVec_nonneg _)

/-- **Alakhrass Lemma (`t = 1/2`)**:
If `[[A₁, W], [Wᴴ, B₁]] ≥ 0` and `[[A₂, W], [Wᴴ, B₂]] ≥ 0` for `A₁, A₂, B₁, B₂ > 0`,
then `[[A₁ # A₂, W], [Wᴴ, B₁ # B₂]] ≥ 0`. -/
lemma alakhrass_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A1 A2 B1 B2 W : Operator ι}
    (hA1 : A1.PosDef) (hA2 : A2.PosDef) (hB1 : B1.PosDef) (hB2 : B2.PosDef)
    (h1 : (Matrix.fromBlocks A1 W Wᴴ B1).PosSemidef)
    (h2 : (Matrix.fromBlocks A2 W Wᴴ B2).PosSemidef) :
    (Matrix.fromBlocks (geomMean A1 A2) W Wᴴ (geomMean B1 B2)).PosSemidef := by
  have hGM_A : (geomMean A1 A2).PosDef := posDef_geomMean hA1 hA2
  rcases hA1.isUnit.nonempty_invertible with ⟨_⟩
  rcases hA2.isUnit.nonempty_invertible with ⟨_⟩
  rcases hGM_A.isUnit.nonempty_invertible with ⟨_⟩
  rw [hGM_A.fromBlocks₁₁ W (geomMean B1 B2)]
  have hs1 : (B1 - Wᴴ * A1⁻¹ * W).PosSemidef := (hA1.fromBlocks₁₁ W B1).mp h1
  have hs2 : (B2 - Wᴴ * A2⁻¹ * W).PosSemidef := (hA2.fromBlocks₁₁ W B2).mp h2
  have hA1i : A1⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA1
  have hA2i : A2⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA2
  have hblk_inv := fromBlocks_geomMean_posSemidef hA1i hA2i
  let D : Operator (ι ⊕ ι) := Matrix.fromBlocks W 0 0 W
  have hconj := hblk_inv.conjTranspose_mul_mul_same D
  have hconj_eq : Dᴴ * Matrix.fromBlocks A1⁻¹ (geomMean A1⁻¹ A2⁻¹) (geomMean A1⁻¹ A2⁻¹) A2⁻¹ * D =
      Matrix.fromBlocks (Wᴴ * A1⁻¹ * W) (Wᴴ * (geomMean A1 A2)⁻¹ * W)
        (Wᴴ * (geomMean A1 A2)⁻¹ * W) (Wᴴ * A2⁻¹ * W) := by
    rw [← geomMean_inv hA1 hA2]
    simp [D, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  rw [hconj_eq] at hconj
  have htot := hconj.add (fromBlocks_diag_posSemidef hs1 hs2)
  have htot_eq :
      Matrix.fromBlocks (Wᴴ * A1⁻¹ * W) (Wᴴ * (geomMean A1 A2)⁻¹ * W)
        (Wᴴ * (geomMean A1 A2)⁻¹ * W) (Wᴴ * A2⁻¹ * W) +
      Matrix.fromBlocks (B1 - Wᴴ * A1⁻¹ * W) 0 0 (B2 - Wᴴ * A2⁻¹ * W) =
      Matrix.fromBlocks B1 (Wᴴ * (geomMean A1 A2)⁻¹ * W) (Wᴴ * (geomMean A1 A2)⁻¹ * W) B2 := by
    simp [Matrix.fromBlocks_add]
  rw [htot_eq] at htot
  have hWh : (Wᴴ * (geomMean A1 A2)⁻¹ * W).IsHermitian := by
    have hGMi_h : ((geomMean A1 A2)⁻¹).IsHermitian :=
      (Matrix.posDef_inv_iff.mpr hGM_A).isHermitian
    exact Matrix.isHermitian_conjTranspose_mul_mul W hGMi_h
  have hle := le_geomMean_of_fromBlocks_posSemidef hB1 hWh htot
  have _ := hB2
  exact Matrix.le_iff.mp hle

lemma geomMean_smul_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Operator ι} (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 < c) :
    geomMean (c • A) (c • B) = c • geomMean A B := by
  have hcA : (c • A).PosDef := posDef_smul_of_pos hA hc
  have hcB : (c • B).PosDef := posDef_smul_of_pos hB hc
  have hc_ne_C : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h1 : c • geomMean A B ≤ geomMean (c • A) (c • B) := by
    have hblk := (fromBlocks_geomMean_posSemidef hA hB).smul hc.le
    have hsm : c • Matrix.fromBlocks A (geomMean A B) (geomMean A B) B =
        Matrix.fromBlocks (c • A) (c • geomMean A B) (c • geomMean A B) (c • B) := by
      ext (i | i) (j | j) <;> simp
    rw [hsm] at hblk
    exact le_geomMean_of_fromBlocks_posSemidef hcA
      ((posSemidef_geomMean hA hB).smul hc.le).isHermitian hblk
  have h2 : geomMean (c • A) (c • B) ≤ c • geomMean A B := by
    have hci : 0 < c⁻¹ := inv_pos.mpr hc
    have hblk := (fromBlocks_geomMean_posSemidef hcA hcB).smul hci.le
    have hsm : c⁻¹ • Matrix.fromBlocks (c • A) (geomMean (c • A) (c • B))
          (geomMean (c • A) (c • B)) (c • B) =
        Matrix.fromBlocks A (c⁻¹ • geomMean (c • A) (c • B))
          (c⁻¹ • geomMean (c • A) (c • B)) B := by
      ext (i | i) (j | j) <;> simp [Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ hc_ne_C]
    rw [hsm] at hblk
    have hle := le_geomMean_of_fromBlocks_posSemidef hA
      ((posSemidef_geomMean hcA hcB).smul hci.le).isHermitian hblk
    have hmul := (Matrix.le_iff.mp hle).smul hc.le
    have halg : c • (geomMean A B - c⁻¹ • geomMean (c • A) (c • B)) =
        c • geomMean A B - geomMean (c • A) (c • B) := by
      ext i j
      simp [Complex.real_smul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hc_ne_C]
    rw [Matrix.le_iff, ← halg]
    exact hmul
  exact le_antisymm h2 h1

lemma cfc_sqrt_kronecker {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Operator α} {B : Operator β} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B := by
  have hAB : (A ⊗ₖ B).PosSemidef := hA.kronecker hB
  have hSA : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSB : (CFC.sqrt B).PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hSAB : (CFC.sqrt A ⊗ₖ CFC.sqrt B).PosSemidef := hSA.kronecker hSB
  rw [CFC.sqrt_eq_iff (A ⊗ₖ B) (CFC.sqrt A ⊗ₖ CFC.sqrt B) hAB.nonneg hSAB.nonneg,
    ← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg,
    CFC.sqrt_mul_sqrt_self B hB.nonneg]

lemma inv_kronecker_posDef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Operator α} {B : Operator β} (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  have hAB : (A ⊗ₖ B).PosDef := hA.kronecker hB
  have hAAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_isUnit_det _ |>.mp hA.isUnit)
  have hBBi : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_isUnit_det _ |>.mp hB.isUnit)
  have hprod : (A ⊗ₖ B) * (A⁻¹ ⊗ₖ B⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hAAi, hBBi, Matrix.one_kronecker_one]
  have hleft : (A ⊗ₖ B)⁻¹ * (A ⊗ₖ B) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp hAB.isUnit)
  calc (A ⊗ₖ B)⁻¹
      = (A ⊗ₖ B)⁻¹ * ((A ⊗ₖ B) * (A⁻¹ ⊗ₖ B⁻¹)) := by rw [hprod, Matrix.mul_one]
    _ = ((A ⊗ₖ B)⁻¹ * (A ⊗ₖ B)) * (A⁻¹ ⊗ₖ B⁻¹) := by rw [Matrix.mul_assoc]
    _ = A⁻¹ ⊗ₖ B⁻¹ := by rw [hleft, Matrix.one_mul]

/-- Tensor-product multiplicativity `(A₀ ⊗ B₀) # (A₁ ⊗ B₁) = (A₀ # A₁) ⊗ (B₀ # B₁)`. -/
lemma geomMean_kronecker {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A0 A1 : Operator α} {B0 B1 : Operator β}
    (hA0 : A0.PosDef) (hA1 : A1.PosDef) (hB0 : B0.PosDef) (hB1 : B1.PosDef) :
    geomMean (A0 ⊗ₖ B0) (A1 ⊗ₖ B1) = geomMean A0 A1 ⊗ₖ geomMean B0 B1 := by
  have hA0i : A0⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA0
  have hB0i : B0⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hB0
  have hAi_s := posDef_cfc_sqrt hA0i
  have hBi_s := posDef_cfc_sqrt hB0i
  have hM_A : (CFC.sqrt A0⁻¹ * A1 * CFC.sqrt A0⁻¹).PosDef := by
    have hh := hAi_s.isHermitian.eq
    nth_rw 1 [← hh]
    exact hA1.conjTranspose_mul_mul_same hAi_s.mulVec_injective
  have hM_B : (CFC.sqrt B0⁻¹ * B1 * CFC.sqrt B0⁻¹).PosDef := by
    have hh := hBi_s.isHermitian.eq
    nth_rw 1 [← hh]
    exact hB1.conjTranspose_mul_mul_same hBi_s.mulVec_injective
  simp only [geomMean]
  rw [cfc_sqrt_kronecker hA0.posSemidef hB0.posSemidef,
    inv_kronecker_posDef hA0 hB0,
    cfc_sqrt_kronecker hA0i.posSemidef hB0i.posSemidef,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    cfc_sqrt_kronecker hM_A.posSemidef hM_B.posSemidef,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-! ### Pullback Maps of Positive Semidefinite Choi Kernels and `n`-Copy Tensor Powers -/

/-- Pullback `Φ_K(D)_{a,b} = ∑_{x,y} K_{(a,x),(b,y)} D_{x,y}` from output `Out` to input `In`. -/
def choiPullback {In Out : Type*} [Fintype Out]
    (K : Operator (In × Out)) (D : Operator Out) : Operator In :=
  Matrix.of fun a b => ∑ x : Out, ∑ y : Out, K (a, x) (b, y) * D x y

/-- Partial transpose on the input factor `In` of `Operator (In × Out)`. -/
def choiInputTranspose {In Out : Type*} (K : Operator (In × Out)) : Operator (In × Out) :=
  Matrix.of fun p q => K (q.1, p.2) (p.1, q.2)

lemma choiPullback_add {In Out : Type*} [Fintype Out]
    (K1 K2 : Operator (In × Out)) (D : Operator Out) :
    choiPullback (K1 + K2) D = choiPullback K1 D + choiPullback K2 D := by
  ext a b
  simp only [choiPullback, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma choiPullback_add_right {In Out : Type*} [Fintype Out]
    (K : Operator (In × Out)) (D1 D2 : Operator Out) :
    choiPullback K (D1 + D2) = choiPullback K D1 + choiPullback K D2 := by
  ext a b
  simp only [choiPullback, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma choiPullback_sub {In Out : Type*} [Fintype Out]
    (K1 K2 : Operator (In × Out)) (D : Operator Out) :
    choiPullback (K1 - K2) D = choiPullback K1 D - choiPullback K2 D := by
  ext a b
  simp only [choiPullback, Matrix.of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma choiPullback_neg_right {In Out : Type*} [Fintype Out]
    (K : Operator (In × Out)) (D : Operator Out) :
    choiPullback K (-D) = - choiPullback K D := by
  ext a b
  simp [choiPullback, ← Finset.sum_neg_distrib]

lemma choiPullback_conjTranspose {In Out : Type*} [Fintype Out]
    {K : Operator (In × Out)} (hK : K.IsHermitian) (D : Operator Out) :
    (choiPullback K D)ᴴ = choiPullback K Dᴴ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, choiPullback, Matrix.of_apply, star_sum, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hKxy : star (K (b, y) (a, x)) = K (a, x) (b, y) := by
    change (Kᴴ) (a, x) (b, y) = K (a, x) (b, y)
    rw [hK.eq]
  rw [hKxy, mul_comm]

lemma choiPullback_inputTranspose {In Out : Type*} [Fintype Out]
    (K : Operator (In × Out)) (D : Operator Out) :
    choiPullback (choiInputTranspose K) D = (choiPullback K D)ᵀ := by
  ext a b
  simp [choiPullback, choiInputTranspose]

/-- Bilinear identity `(u ⬝ᵥ choiPullback K (Pᴴ * Q) *ᵥ v) = ∑ z, star (w_u z) ⬝ᵥ (K *ᵥ w_v z)`. -/
private lemma choiPullback_conjTranspose_mul_quad {In Out : Type*} [Fintype In] [Fintype Out]
    (K : Operator (In × Out)) (P Q : Operator Out) (u v : In → ℂ) :
    star u ⬝ᵥ ((choiPullback K (Pᴴ * Q)) *ᵥ v) =
      ∑ z : Out,
        star (fun p : In × Out => u p.1 * P z p.2) ⬝ᵥ
          (K *ᵥ (fun p : In × Out => v p.1 * Q z p.2)) := by
  have hLHS :
      star u ⬝ᵥ ((choiPullback K (Pᴴ * Q)) *ᵥ v) =
        ∑ a : In, ∑ b : In, ∑ x : Out, ∑ y : Out, ∑ z : Out,
          (star (u a) * star (P z x)) * (K (a, x) (b, y) * (v b * Q z y)) := by
    simp only [dotProduct, Matrix.mulVec, choiPullback, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  have hRHS :
      (∑ z : Out,
        star (fun p : In × Out => u p.1 * P z p.2) ⬝ᵥ
          (K *ᵥ (fun p : In × Out => v p.1 * Q z p.2))) =
        ∑ z : Out, ∑ a : In, ∑ x : Out, ∑ b : In, ∑ y : Out,
          (star (u a) * star (P z x)) * (K (a, x) (b, y) * (v b * Q z y)) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, star_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hLHS, hRHS]
  -- Move `∑ z` across `∑ y`, `∑ x`, `∑ b`, `∑ a` step by step without metavariables:
  have s1 :
      (∑ a : In, ∑ b : In, ∑ x : Out, ∑ y : Out, ∑ z : Out,
        (star (u a) * star (P z x)) * (K (a, x) (b, y) * (v b * Q z y))) =
      ∑ a : In, ∑ b : In, ∑ z : Out, ∑ x : Out, ∑ y : Out,
        (star (u a) * star (P z x)) * (K (a, x) (b, y) * (v b * Q z y)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    trans (∑ x : Out, ∑ z : Out, ∑ y : Out,
      (star (u a) * star (P z x)) * (K (a, x) (b, y) * (v b * Q z y)))
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [s1]
  trans (∑ a : In, ∑ z : Out, ∑ b : In, ∑ x : Out, ∑ y : Out,
    (star (u a) * star (P z x)) * (K (a, x) (b, y) * (v b * Q z y)))
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- Complete positivity (`1`-positivity) of `choiPullback K` when `K ≥ 0`. -/
lemma choiPullback_posSemidef {In Out : Type*} [Fintype In] [Fintype Out] [DecidableEq Out]
    {K : Operator (In × Out)} (hK : K.PosSemidef)
    {D : Operator Out} (hD : D.PosSemidef) :
    (choiPullback K D).PosSemidef := by
  let S := CFC.sqrt D
  have hSh : Sᴴ = S := (CFC.sqrt_nonneg D).posSemidef.isHermitian.eq
  have hSS : Sᴴ * S = D := by rw [hSh, CFC.sqrt_mul_sqrt_self D hD.nonneg]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, choiPullback_conjTranspose hK.isHermitian, hD.isHermitian.eq],
    fun v => ?_⟩
  rw [← hSS, choiPullback_conjTranspose_mul_quad]
  exact Finset.sum_nonneg fun z _ => hK.dotProduct_mulVec_nonneg _

/-- Helper: `choiPullback K` preserves `2 × 2` factorized outer blocks `[[Pᴴ P, Pᴴ Q], [Qᴴ P, Qᴴ Q]]`. -/
private lemma choiPullback_factor_fromBlocks_posSemidef {In Out : Type*}
    [Fintype In] [Fintype Out]
    {K : Operator (In × Out)} (hK : K.PosSemidef)
    (P Q : Operator Out) :
    (Matrix.fromBlocks (choiPullback K (Pᴴ * P)) (choiPullback K (Pᴴ * Q))
      (choiPullback K (Qᴴ * P)) (choiPullback K (Qᴴ * Q))).PosSemidef := by
  let M := Matrix.fromBlocks (choiPullback K (Pᴴ * P)) (choiPullback K (Pᴴ * Q))
      (choiPullback K (Qᴴ * P)) (choiPullback K (Qᴴ * Q))
  have hHerm : M.IsHermitian := by
    simp [M, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
      choiPullback_conjTranspose hK.isHermitian]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v => ?_⟩
  let u0 : In → ℂ := v ∘ Sum.inl
  let u1 : In → ℂ := v ∘ Sum.inr
  let w : Out → In × Out → ℂ := fun z p => u0 p.1 * P z p.2 + u1 p.1 * Q z p.2
  have hsplit :
      star v ⬝ᵥ (M *ᵥ v) =
        star u0 ⬝ᵥ ((choiPullback K (Pᴴ * P)) *ᵥ u0) +
        star u0 ⬝ᵥ ((choiPullback K (Pᴴ * Q)) *ᵥ u1) +
        star u1 ⬝ᵥ ((choiPullback K (Qᴴ * P)) *ᵥ u0) +
        star u1 ⬝ᵥ ((choiPullback K (Qᴴ * Q)) *ᵥ u1) := by
    have hL : (M *ᵥ v) ∘ Sum.inl =
        (choiPullback K (Pᴴ * P)) *ᵥ u0 + (choiPullback K (Pᴴ * Q)) *ᵥ u1 := by
      nth_rw 1 [← Sum.elim_comp_inl_inr v]
      simp [M, u0, u1, Matrix.fromBlocks_mulVec]
    have hR : (M *ᵥ v) ∘ Sum.inr =
        (choiPullback K (Qᴴ * P)) *ᵥ u0 + (choiPullback K (Qᴴ * Q)) *ᵥ u1 := by
      nth_rw 1 [← Sum.elim_comp_inl_inr v]
      simp [M, u0, u1, Matrix.fromBlocks_mulVec]
    rw [← Sum.elim_comp_inl_inr (M *ᵥ v)]
    nth_rw 1 [← Sum.elim_comp_inl_inr v]
    rw [star_sum_elim, sum_elim_dotProduct_elim, hL, hR]
    simp only [u0, u1, dotProduct_add]
    ring
  rw [hsplit,
    choiPullback_conjTranspose_mul_quad K P P u0 u0,
    choiPullback_conjTranspose_mul_quad K P Q u0 u1,
    choiPullback_conjTranspose_mul_quad K Q P u1 u0,
    choiPullback_conjTranspose_mul_quad K Q Q u1 u1,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hcomb :
      (∑ z : Out,
        (star (fun p : In × Out => u0 p.1 * P z p.2) ⬝ᵥ (K *ᵥ fun p => u0 p.1 * P z p.2) +
         star (fun p : In × Out => u0 p.1 * P z p.2) ⬝ᵥ (K *ᵥ fun p => u1 p.1 * Q z p.2) +
         star (fun p : In × Out => u1 p.1 * Q z p.2) ⬝ᵥ (K *ᵥ fun p => u0 p.1 * P z p.2) +
         star (fun p : In × Out => u1 p.1 * Q z p.2) ⬝ᵥ (K *ᵥ fun p => u1 p.1 * Q z p.2))) =
      ∑ z : Out, star (w z) ⬝ᵥ (K *ᵥ w z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    have hw_eq : w z = (fun p : In × Out => u0 p.1 * P z p.2) +
        (fun p : In × Out => u1 p.1 * Q z p.2) := rfl
    rw [hw_eq, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  rw [hcomb]
  exact Finset.sum_nonneg fun z _ => hK.dotProduct_mulVec_nonneg (w z)

/-- `2`-positivity of `choiPullback K` on `2 × 2` block matrices `fromBlocks D00 Z Zᴴ D11 ≥ 0`. -/
lemma choiPullback_fromBlocks_posSemidef {In Out : Type*}
    [Fintype In] [Fintype Out] [DecidableEq Out]
    {K : Operator (In × Out)} (hK : K.PosSemidef)
    {D00 Z D11 : Operator Out}
    (hB : (Matrix.fromBlocks D00 Z Zᴴ D11).PosSemidef) :
    (Matrix.fromBlocks (choiPullback K D00) (choiPullback K Z)
      (choiPullback K Zᴴ) (choiPullback K D11)).PosSemidef := by
  let B : Operator (Out ⊕ Out) := Matrix.fromBlocks D00 Z Zᴴ D11
  let S : Operator (Out ⊕ Out) := CFC.sqrt B
  have hSh : Sᴴ = S := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have hSS : Sᴴ * S = B := by rw [hSh, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  let S11 := S.toBlocks₁₁
  let S12 := S.toBlocks₁₂
  let S21 := S.toBlocks₂₁
  let S22 := S.toBlocks₂₂
  have hS_blk : S = Matrix.fromBlocks S11 S12 S21 S22 := (Matrix.fromBlocks_toBlocks S).symm
  have hB_eq : Matrix.fromBlocks (S11ᴴ * S11 + S21ᴴ * S21) (S11ᴴ * S12 + S21ᴴ * S22)
      (S12ᴴ * S11 + S22ᴴ * S21) (S12ᴴ * S12 + S22ᴴ * S22) = Matrix.fromBlocks D00 Z Zᴴ D11 := by
    calc _ = (Matrix.fromBlocks S11 S12 S21 S22)ᴴ * Matrix.fromBlocks S11 S12 S21 S22 := by
            simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      _ = Sᴴ * S := by rw [← hS_blk]
      _ = Matrix.fromBlocks D00 Z Zᴴ D11 := hSS
  have h00 : D00 = S11ᴴ * S11 + S21ᴴ * S21 := by
    ext x y; exact (congrArg (fun M : Operator (Out ⊕ Out) => M (Sum.inl x) (Sum.inl y)) hB_eq).symm
  have h01 : Z = S11ᴴ * S12 + S21ᴴ * S22 := by
    ext x y; exact (congrArg (fun M : Operator (Out ⊕ Out) => M (Sum.inl x) (Sum.inr y)) hB_eq).symm
  have h10 : Zᴴ = S12ᴴ * S11 + S22ᴴ * S21 := by
    ext x y; exact (congrArg (fun M : Operator (Out ⊕ Out) => M (Sum.inr x) (Sum.inl y)) hB_eq).symm
  have h11 : D11 = S12ᴴ * S12 + S22ᴴ * S22 := by
    ext x y; exact (congrArg (fun M : Operator (Out ⊕ Out) => M (Sum.inr x) (Sum.inr y)) hB_eq).symm
  rw [h00, h10, h01, h11]
  simp only [choiPullback_add_right]
  have hsum := (choiPullback_factor_fromBlocks_posSemidef hK S11 S12).add
    (choiPullback_factor_fromBlocks_posSemidef hK S21 S22)
  simpa [Matrix.fromBlocks_add] using hsum

/-- Bipartite product Choi kernel `(K_A ⊠ K_B)_{((a1,a2),(x1,x2)),((b1,b2),(y1,y2))}`. -/
def prodChoiKernel {InA InB OutA OutB : Type*}
    (KA : Operator (InA × OutA)) (KB : Operator (InB × OutB)) :
    Operator ((InA × InB) × (OutA × OutB)) :=
  Matrix.of fun p q =>
    KA (p.1.1, p.2.1) (q.1.1, q.2.1) * KB (p.1.2, p.2.2) (q.1.2, q.2.2)

lemma choiPullback_prodChoiKernel_kronecker {InA InB OutA OutB : Type*}
    [Fintype OutA] [Fintype OutB]
    (KA : Operator (InA × OutA)) (KB : Operator (InB × OutB))
    (X : Operator OutA) (Y : Operator OutB) :
    choiPullback (prodChoiKernel KA KB) (X ⊗ₖ Y) =
      choiPullback KA X ⊗ₖ choiPullback KB Y := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [choiPullback, prodChoiKernel, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  trans (∑ x1 : OutA, ∑ x2 : OutB, ∑ y1 : OutA, ∑ y2 : OutB,
      (KA (a1, x1) (b1, y1) * KB (a2, x2) (b2, y2)) * (X x1 y1 * Y x2 y2))
  · refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => Fintype.sum_prod_type _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x2 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y2 _ => by ring

/-- `n`-copy grouped Choi tensor power of a bipartite kernel `K`. -/
def groupedChoiPower {InA InB OutA OutB : Type*}
    (K : Operator ((InA × InB) × (OutA × OutB))) (n : ℕ) :
    Operator ((CopyBasis n InA × CopyBasis n InB) × (CopyBasis n OutA × CopyBasis n OutB)) :=
  Matrix.of fun p q =>
    ∏ r : Fin n, K ((p.1.1 r, p.1.2 r), (p.2.1 r, p.2.2 r))
                   ((q.1.1 r, q.1.2 r), (q.2.1 r, q.2.2 r))

lemma groupedChoiPower_inputTranspose {InA InB OutA OutB : Type*}
    (K : Operator ((InA × InB) × (OutA × OutB))) (n : ℕ) :
    choiInputTranspose (groupedChoiPower K n) =
      groupedChoiPower (choiInputTranspose K) n := by
  rfl

lemma groupedChoiPower_prodChoiKernel {InA InB OutA OutB : Type*}
    (KA : Operator (InA × OutA)) (KB : Operator (InB × OutB)) (n : ℕ) :
    groupedChoiPower (prodChoiKernel KA KB) n =
      prodChoiKernel (groupedTensorPower KA n) (groupedTensorPower KB n) := by
  ext p q
  simp [groupedChoiPower, prodChoiKernel, groupedTensorPower, Finset.prod_mul_distrib]

def splitChoiSuccEquiv (n : ℕ) (InA InB OutA OutB : Type*) :
    ((CopyBasis (n + 1) InA × CopyBasis (n + 1) InB) ×
      (CopyBasis (n + 1) OutA × CopyBasis (n + 1) OutB)) ≃
    (((CopyBasis n InA × CopyBasis n InB) × (CopyBasis n OutA × CopyBasis n OutB)) ×
      ((InA × InB) × (OutA × OutB))) where
  toFun p :=
    (((fun k => p.1.1 k.castSucc, fun k => p.1.2 k.castSucc),
      (fun k => p.2.1 k.castSucc, fun k => p.2.2 k.castSucc)),
     ((p.1.1 (Fin.last n), p.1.2 (Fin.last n)),
      (p.2.1 (Fin.last n), p.2.2 (Fin.last n))))
  invFun q :=
    ((Fin.snoc q.1.1.1 q.2.1.1, Fin.snoc q.1.1.2 q.2.1.2),
     (Fin.snoc q.1.2.1 q.2.2.1, Fin.snoc q.1.2.2 q.2.2.2))
  left_inv p := by
    rcases p with ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩
    simp only [Prod.mk.injEq]
    exact ⟨⟨Fin.snoc_init_self a1, Fin.snoc_init_self a2⟩,
           ⟨Fin.snoc_init_self x1, Fin.snoc_init_self x2⟩⟩
  right_inv q := by
    rcases q with ⟨⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩, ⟨⟨ia, ib⟩, ⟨oa, ob⟩⟩⟩
    ext k <;> simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma groupedChoiPower_succ_eq_submatrix {InA InB OutA OutB : Type*}
    (K : Operator ((InA × InB) × (OutA × OutB))) (n : ℕ) :
    groupedChoiPower K (n + 1) =
      (groupedChoiPower K n ⊗ₖ K).submatrix
        (splitChoiSuccEquiv n InA InB OutA OutB)
        (splitChoiSuccEquiv n InA InB OutA OutB) := by
  ext p q
  simp only [groupedChoiPower, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, splitChoiSuccEquiv, Equiv.coe_fn_mk]
  exact Fin.prod_univ_castSucc _

lemma groupedChoiPower_posSemidef {InA InB OutA OutB : Type*}
    [Fintype InA] [Fintype InB] [Fintype OutA] [Fintype OutB]
    {K : Operator ((InA × InB) × (OutA × OutB))} (hK : K.PosSemidef) (n : ℕ) :
    (groupedChoiPower K n).PosSemidef := by
  induction n with
  | zero =>
    have h1 : groupedChoiPower K 0 = Matrix.of (fun _ _ => (1 : ℂ)) := by
      ext p q; simp [groupedChoiPower]
    rw [h1]
    let e : (CopyBasis 0 InA × CopyBasis 0 InB) × (CopyBasis 0 OutA × CopyBasis 0 OutB) → ℂ :=
      fun _ => 1
    have hvec : Matrix.of (fun _ _ => (1 : ℂ)) = Matrix.vecMulVec (star e) e := by
      ext p q; simp [e, Matrix.vecMulVec_apply]
    rw [hvec]
    exact Matrix.posSemidef_vecMulVec_star_self e
  | succ n ih =>
    rw [groupedChoiPower_succ_eq_submatrix]
    exact (Matrix.posSemidef_submatrix_equiv _).mpr (ih.kronecker hK)

lemma groupedTensorPower_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    {K : Operator (A × B)} (hK : K.PosSemidef) (n : ℕ) :
    (groupedTensorPower K n).PosSemidef := by
  let K' : Operator ((A × Unit) × (B × Unit)) :=
    Matrix.of fun p q => K (p.1.1, p.2.1) (q.1.1, q.2.1)
  have hK' : K'.PosSemidef := by
    let e : (A × Unit) × (B × Unit) ≃ A × B :=
      { toFun := fun p => (p.1.1, p.2.1)
        invFun := fun p => ((p.1, ()), (p.2, ()))
        left_inv := fun ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    change (K.submatrix e e).PosSemidef
    exact (Matrix.posSemidef_submatrix_equiv e).mpr hK
  have hpow := groupedChoiPower_posSemidef hK' n
  let en : (CopyBasis n A × CopyBasis n B) ≃
      ((CopyBasis n A × CopyBasis n Unit) × (CopyBasis n B × CopyBasis n Unit)) :=
    { toFun := fun p => ((p.1, fun _ => ()), (p.2, fun _ => ()))
      invFun := fun q => (q.1.1, q.2.1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨_, u1⟩, ⟨_, u2⟩⟩ => by
        have hu1 : (fun _ : Fin n => ()) = u1 := funext fun _ => Subsingleton.elim _ _
        have hu2 : (fun _ : Fin n => ()) = u2 := funext fun _ => Subsingleton.elim _ _
        subst hu1; subst hu2; rfl }
  have hEq : groupedTensorPower K n = (groupedChoiPower K' n).submatrix en en := by
    ext p q; simp [groupedTensorPower, groupedChoiPower, K', en]
  rw [hEq]
  exact (Matrix.posSemidef_submatrix_equiv en).mpr hpow

/-- 4-line inductive binomial positivity `(J^{⊗ n} ± Q^{⊗ n}).PosSemidef`
whenever `(J - Q).PosSemidef` and `(J + Q).PosSemidef`. -/
lemma groupedChoiPower_sub_add_posSemidef {InA InB OutA OutB : Type*}
    [Fintype InA] [Fintype InB] [Fintype OutA] [Fintype OutB]
    {J Q : Operator ((InA × InB) × (OutA × OutB))}
    (hsub : (J - Q).PosSemidef) (hadd : (J + Q).PosSemidef) (n : ℕ) :
    (groupedChoiPower J n - groupedChoiPower Q n).PosSemidef ∧
    (groupedChoiPower J n + groupedChoiPower Q n).PosSemidef := by
  induction n with
  | zero =>
    have hJQ0 : groupedChoiPower J 0 = groupedChoiPower Q 0 := by
      ext p q; simp [groupedChoiPower]
    constructor
    · rw [hJQ0, sub_self]; exact Matrix.PosSemidef.zero
    · rw [← hJQ0]
      have hJ : J.PosSemidef := by
        have h2J : ((1 / 2 : ℝ) • ((J - Q) + (J + Q))).PosSemidef :=
          (hsub.add hadd).smul (by norm_num)
        have heq : (1 / 2 : ℝ) • ((J - Q) + (J + Q)) = J := by
          ext p q; simp [Complex.real_smul]; ring
        rwa [heq] at h2J
      have hp := groupedChoiPower_posSemidef hJ 0
      exact hp.add hp
  | succ n ih =>
    rcases ih with ⟨ih_sub, ih_add⟩
    let Jn := groupedChoiPower J n
    let Qn := groupedChoiPower Q n
    let e := splitChoiSuccEquiv n InA InB OutA OutB
    have hsub_kr : (Jn ⊗ₖ J - Qn ⊗ₖ Q).PosSemidef := by
      have h1 : ((Jn + Qn) ⊗ₖ (J - Q)).PosSemidef := ih_add.kronecker hsub
      have h2 : ((Jn - Qn) ⊗ₖ (J + Q)).PosSemidef := ih_sub.kronecker hadd
      have hsum := (h1.add h2).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have halg : (1 / 2 : ℝ) • (((Jn + Qn) ⊗ₖ (J - Q)) + ((Jn - Qn) ⊗ₖ (J + Q))) =
          Jn ⊗ₖ J - Qn ⊗ₖ Q := by
        ext p q
        simp [Matrix.kroneckerMap_apply, Complex.real_smul]
        ring
      rwa [halg] at hsum
    have hadd_kr : (Jn ⊗ₖ J + Qn ⊗ₖ Q).PosSemidef := by
      have h1 : ((Jn + Qn) ⊗ₖ (J + Q)).PosSemidef := ih_add.kronecker hadd
      have h2 : ((Jn - Qn) ⊗ₖ (J - Q)).PosSemidef := ih_sub.kronecker hsub
      have hsum := (h1.add h2).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have halg : (1 / 2 : ℝ) • (((Jn + Qn) ⊗ₖ (J + Q)) + ((Jn - Qn) ⊗ₖ (J - Q))) =
          Jn ⊗ₖ J + Qn ⊗ₖ Q := by
        ext p q
        simp [Matrix.kroneckerMap_apply, Complex.real_smul]
        ring
      rwa [halg] at hsum
    rw [groupedChoiPower_succ_eq_submatrix J n, groupedChoiPower_succ_eq_submatrix Q n]
    constructor
    · change ((Jn ⊗ₖ J - Qn ⊗ₖ Q).submatrix e e).PosSemidef
      exact (Matrix.posSemidef_submatrix_equiv e).mpr hsub_kr
    · change ((Jn ⊗ₖ J + Qn ⊗ₖ Q).submatrix e e).PosSemidef
      exact (Matrix.posSemidef_submatrix_equiv e).mpr hadd_kr

/-- Maximally entangled unnormalized input vector `u = ∑_a |a, a⟩` on `In × In`. -/
def maxEntVec {In : Type*} [DecidableEq In] : In × In → ℂ :=
  fun p => if p.1 = p.2 then 1 else 0

lemma maxEntVec_quadForm_groupedChoiPower {In OutA OutB : Type*}
    [Fintype In] [DecidableEq In] [Fintype OutA] [Fintype OutB]
    (K : Operator ((In × In) × (OutA × OutB)))
    (R : Operator (OutA × OutB))
    (hR_symm : Rᵀ = R)
    (hK_R : ∀ x y : OutA × OutB,
      (∑ a : In, ∑ b : In, K ((a, a), x) ((b, b), y)) = R x y)
    (n : ℕ)
    (M : Operator (CopyBasis n OutA × CopyBasis n OutB)) :
    star (maxEntVec (In := CopyBasis n In)) ⬝ᵥ
      ((choiPullback (groupedChoiPower K n) M) *ᵥ maxEntVec (In := CopyBasis n In)) =
      (groupedTensorPower R n * M).trace := by
  let OutN := CopyBasis n OutA × CopyBasis n OutB
  have hRn_symm : (groupedTensorPower R n)ᵀ = groupedTensorPower R n := by
    ext x y
    simp only [Matrix.transpose_apply, groupedTensorPower, Matrix.of_apply]
    refine Finset.prod_congr rfl fun r _ => ?_
    exact congrFun (congrFun hR_symm (x.1 r, x.2 r)) (y.1 r, y.2 r)
  have h_inner_sum : ∀ x y : OutN,
      (∑ a : CopyBasis n In, ∑ b : CopyBasis n In,
        (groupedChoiPower K n) ((a, a), x) ((b, b), y)) =
        (groupedTensorPower R n) x y := by
    intro x y
    simp only [groupedChoiPower, groupedTensorPower, Matrix.of_apply, ← hK_R]
    have h1 : (∏ r : Fin n, ∑ a : In, ∑ b : In,
          K ((a, a), (x.1 r, x.2 r)) ((b, b), (y.1 r, y.2 r))) =
        ∏ r : Fin n, ∑ ab : In × In,
          K ((ab.1, ab.1), (x.1 r, x.2 r)) ((ab.2, ab.2), (y.1 r, y.2 r)) := by
      refine Finset.prod_congr rfl fun r _ =>
        (Fintype.sum_prod_type (fun ab : In × In =>
          K ((ab.1, ab.1), (x.1 r, x.2 r)) ((ab.2, ab.2), (y.1 r, y.2 r)))).symm
    rw [h1, Fintype.prod_sum]
    let ePi : (Fin n → In × In) ≃ (CopyBasis n In × CopyBasis n In) :=
      { toFun := fun f => (fun r => (f r).1, fun r => (f r).2)
        invFun := fun p r => (p.1 r, p.2 r)
        left_inv := fun f => funext fun r => Prod.eta (f r)
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.sum_comp ePi.symm, Fintype.sum_prod_type]
    rfl
  have hstep1 :
      star (maxEntVec (In := CopyBasis n In)) ⬝ᵥ
        ((choiPullback (groupedChoiPower K n) M) *ᵥ maxEntVec (In := CopyBasis n In)) =
      ∑ a : CopyBasis n In, ∑ b : CopyBasis n In,
        ∑ x : OutN, ∑ y : OutN, (groupedChoiPower K n) ((a, a), x) ((b, b), y) * M x y := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp only [Pi.star_apply, maxEntVec, ↓reduceIte, star_one, one_mul,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, mul_one]; rfl
      · intro b' _ hb'; simp [hb'.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro a' _ ha'; simp [maxEntVec, ha'.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hstep2 :
      (∑ a : CopyBasis n In, ∑ b : CopyBasis n In,
        ∑ x : OutN, ∑ y : OutN, (groupedChoiPower K n) ((a, a), x) ((b, b), y) * M x y) =
      ∑ x : OutN, ∑ y : OutN, (groupedTensorPower R n) x y * M x y := by
    trans (∑ a : CopyBasis n In, ∑ x : OutN, ∑ b : CopyBasis n In, ∑ y : OutN,
        (groupedChoiPower K n) ((a, a), x) ((b, b), y) * M x y)
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    trans (∑ a : CopyBasis n In, ∑ y : OutN, ∑ b : CopyBasis n In,
        (groupedChoiPower K n) ((a, a), x) ((b, b), y) * M x y)
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← h_inner_sum x y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
  have hstep3 :
      (∑ x : OutN, ∑ y : OutN, (groupedTensorPower R n) x y * M x y) =
        (groupedTensorPower R n * M).trace := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hsym : (groupedTensorPower R n) x y = (groupedTensorPower R n) y x :=
      congrFun (congrFun hRn_symm y) x
    rw [hsym]
  rw [hstep1, hstep2, hstep3]

/-- Scalar `2 × 2` positive semidefinite off-diagonal bound:
if `[[A, W], [Wᴴ, B]] ≥ 0`, then `(Re(vᴴ W v))^2 ≤ Re(vᴴ A v) * Re(vᴴ B v)`. -/
lemma re_quadForm_sq_le_of_fromBlocks_posSemidef {ι : Type*} [Fintype ι]
    {A B W : Operator ι} (hblk : (Matrix.fromBlocks A W Wᴴ B).PosSemidef)
    (v : ι → ℂ) :
    ((star v ⬝ᵥ (W *ᵥ v)).re) ^ 2 ≤
      (star v ⬝ᵥ (A *ᵥ v)).re * (star v ⬝ᵥ (B *ᵥ v)).re := by
  let a : ℝ := (star v ⬝ᵥ (A *ᵥ v)).re
  let b : ℝ := (star v ⬝ᵥ (B *ᵥ v)).re
  let w : ℝ := (star v ⬝ᵥ (W *ᵥ v)).re
  have hWh_v : (star v ⬝ᵥ (Wᴴ *ᵥ v)).re = w := by
    have h1 : star (star v ⬝ᵥ (W *ᵥ v)) = star v ⬝ᵥ (Wᴴ *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul, star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hre : (star (star v ⬝ᵥ (W *ᵥ v))).re = w := by simp [w]
    rw [← h1, hre]
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * w + b := by
    intro t
    let z : ℂ := ((-t : ℝ) : ℂ)
    let vt : ι ⊕ ι → ℂ := Sum.elim (z • v) v
    have hnn : 0 ≤ (star vt ⬝ᵥ ((Matrix.fromBlocks A W Wᴴ B) *ᵥ vt)).re :=
      hblk.re_dotProduct_nonneg vt
    have hst : star z = z := by simp [z]
    have p1 : (star (z • v) ⬝ᵥ (z • (A *ᵥ v))).re = t ^ 2 * a := by
      rw [star_smul, hst, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have ht2 : z * z = ((t ^ 2 : ℝ) : ℂ) := by dsimp [z]; push_cast; ring
      rw [ht2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have p2 : (star (z • v) ⬝ᵥ (W *ᵥ v)).re = -(t * w) := by
      rw [star_smul, hst, smul_dotProduct, smul_eq_mul]
      dsimp [z]
      simp [Complex.mul_re, w]
    have p3 : (star v ⬝ᵥ (z • (Wᴴ *ᵥ v))).re = -(t * w) := by
      rw [dotProduct_smul, smul_eq_mul]
      dsimp [z]
      simp [Complex.mul_re, hWh_v]
    have hmulv_eq :
        (star vt ⬝ᵥ ((Matrix.fromBlocks A W Wᴴ B) *ᵥ vt)).re =
        (star (z • v) ⬝ᵥ (z • (A *ᵥ v))).re +
        (star (z • v) ⬝ᵥ (W *ᵥ v)).re +
        (star v ⬝ᵥ (z • (Wᴴ *ᵥ v))).re + b := by
      have hL : ((Matrix.fromBlocks A W Wᴴ B) *ᵥ vt) ∘ Sum.inl = z • (A *ᵥ v) + W *ᵥ v := by
        simp [vt, Matrix.fromBlocks_mulVec, Matrix.mulVec_smul]
      have hR : ((Matrix.fromBlocks A W Wᴴ B) *ᵥ vt) ∘ Sum.inr = z • (Wᴴ *ᵥ v) + B *ᵥ v := by
        simp [vt, Matrix.fromBlocks_mulVec, Matrix.mulVec_smul]
      rw [← Sum.elim_comp_inl_inr ((Matrix.fromBlocks A W Wᴴ B) *ᵥ vt)]
      nth_rw 1 [← Sum.elim_comp_inl_inr vt]
      rw [star_sum_elim, sum_elim_dotProduct_elim, hL, hR]
      simp only [vt, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, Complex.add_re, b]
      ring
    rw [hmulv_eq, p1, p2, p3] at hnn
    linarith
  have ha_nn : 0 ≤ a := by
    have h0 : 0 ≤ (star (Sum.elim v (0 : ι → ℂ)) ⬝ᵥ
        ((Matrix.fromBlocks A W Wᴴ B) *ᵥ Sum.elim v 0)).re :=
      hblk.re_dotProduct_nonneg (Sum.elim v 0)
    have hL : ((Matrix.fromBlocks A W Wᴴ B) *ᵥ Sum.elim v (0 : ι → ℂ)) ∘ Sum.inl = A *ᵥ v := by
      simp [Matrix.fromBlocks_mulVec]
    have hR : ((Matrix.fromBlocks A W Wᴴ B) *ᵥ Sum.elim v (0 : ι → ℂ)) ∘ Sum.inr = Wᴴ *ᵥ v := by
      simp [Matrix.fromBlocks_mulVec]
    rw [← Sum.elim_comp_inl_inr ((Matrix.fromBlocks A W Wᴴ B) *ᵥ Sum.elim v 0),
      star_sum_elim, sum_elim_dotProduct_elim, hL, hR] at h0
    simpa [a] using h0
  change w ^ 2 ≤ a * b
  by_cases ha0 : a = 0
  · have hw0 : w = 0 := by
      by_contra hne
      let t0 : ℝ := (b + 1) / (2 * w)
      have hq := hquad t0
      rw [ha0, mul_zero, zero_sub] at hq
      have htw : 2 * t0 * w = b + 1 := by
        dsimp [t0]; field_simp [hne]
      linarith
    rw [hw0, ha0]; norm_num
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hq := hquad (w / a)
    have hsimp : (w / a) ^ 2 * a - 2 * (w / a) * w + b = b - w ^ 2 / a := by
      field_simp [ha0]; ring
    rw [hsimp] at hq
    have hmul := mul_le_mul_of_nonneg_right hq ha_pos.le
    have hsimp2 : (b - w ^ 2 / a) * a = a * b - w ^ 2 := by
      field_simp [ha0]
    linarith

private lemma kronecker_add_smul_one {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Operator α) (ε : ℝ) :
    (A + ε • (1 : Operator α)) ⊗ₖ (B + ε • (1 : Operator α)) =
      A ⊗ₖ B + (ε • (A ⊗ₖ (1 : Operator α) + (1 : Operator α) ⊗ₖ B) +
        (ε ^ 2) • (1 : Operator (α × α))) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;>
    simp [Matrix.kroneckerMap_apply, h1, h2, Complex.real_smul] <;> ring

private lemma eps_limit_quad_bound {X c01 c10 M1 M2 : ℝ}
    (hc01 : 0 ≤ c01) (hc10 : 0 ≤ c10) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (h_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → X ^ 2 ≤ (c01 + ε * M1) * (c10 + ε * M2)) :
    X ^ 2 ≤ c01 * c10 := by
  apply le_of_forall_pos_le_add
  intro η hη
  let B_lin : ℝ := c01 * M2 + c10 * M1 + M1 * M2 + 1
  have hB_pos : 0 < B_lin := by positivity
  let ε0 : ℝ := min 1 (η / B_lin)
  have hε0_pos : 0 < ε0 := lt_min zero_lt_one (div_pos hη hB_pos)
  have hε0_le1 : ε0 ≤ 1 := min_le_left _ _
  have hε0_B : ε0 * B_lin ≤ η := by
    calc ε0 * B_lin ≤ (η / B_lin) * B_lin :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hB_pos.le
      _ = η := div_mul_cancel₀ η hB_pos.ne'
  have hbd := h_eps ε0 hε0_pos hε0_le1
  have hexp : (c01 + ε0 * M1) * (c10 + ε0 * M2) ≤ c01 * c10 + ε0 * B_lin := by
    have h1 : ε0 ^ 2 * (M1 * M2) ≤ ε0 * (M1 * M2) := by
      have he2 : ε0 ^ 2 ≤ ε0 := by nlinarith
      exact mul_le_mul_of_nonneg_right he2 (mul_nonneg hM1 hM2)
    dsimp [B_lin]
    nlinarith
  linarith

/-- Abstract positive-definite Alakhrass + geometric-mean swap bound on atomic operators
(factored out so `whnf` never unfolds nested Kronecker products under `geomMean`). -/
private lemma quadForm_sq_le_of_alakhrass_swap {β : Type*} [Fintype β] [DecidableEq β]
    {H00e H11e H01e H10e Δ00 Δ11 W : Operator β}
    (u : β → ℂ)
    (hH00e : H00e.PosDef) (hH11e : H11e.PosDef)
    (hH01e : H01e.PosDef) (hH10e : H10e.PosDef)
    (hA1 : (H00e + Δ00).PosDef) (hB1 : (H11e + Δ11).PosDef)
    (hA2 : (H11e - Δ11).PosDef) (hB2 : (H00e - Δ00).PosDef)
    (hDir_e : (Matrix.fromBlocks (H00e + Δ00) W Wᴴ (H11e + Δ11)).PosSemidef)
    (hRev_e : (Matrix.fromBlocks (H11e - Δ11) W Wᴴ (H00e - Δ00)).PosSemidef)
    (hGe_eq : geomMean H00e H11e = geomMean H01e H10e) :
    ((star u ⬝ᵥ (W *ᵥ u)).re) ^ 2 ≤
      (star u ⬝ᵥ (H01e *ᵥ u)).re * (star u ⬝ᵥ (H10e *ᵥ u)).re := by
  have hAlak := alakhrass_half hA1 hA2 hB1 hB2 hDir_e hRev_e
  have hG1_comm : geomMean (H11e + Δ11) (H00e - Δ00) = geomMean (H00e - Δ00) (H11e + Δ11) :=
    geomMean_comm hB1 hB2
  have h2H_blk :
      (Matrix.fromBlocks ((2 : ℝ) • H00e)
        (geomMean (H00e + Δ00) (H11e - Δ11) + geomMean (H11e + Δ11) (H00e - Δ00))
        (geomMean (H00e + Δ00) (H11e - Δ11) + geomMean (H11e + Δ11) (H00e - Δ00))
        ((2 : ℝ) • H11e)).PosSemidef := by
    have hb0 := fromBlocks_geomMean_posSemidef hA1 hA2
    have hb1 := fromBlocks_geomMean_posSemidef hB2 hB1
    rw [← hG1_comm] at hb1
    have hsum := hb0.add hb1
    have heqA : (H00e + Δ00) + (H00e - Δ00) = (2 : ℝ) • H00e := by
      ext p q; simp [Complex.real_smul]; ring
    have heqB : (H11e - Δ11) + (H11e + Δ11) = (2 : ℝ) • H11e := by
      ext p q; simp [Complex.real_smul]; ring
    simpa [Matrix.fromBlocks_add, heqA, heqB] using hsum
  have h2H00 : ((2 : ℝ) • H00e).PosDef := posDef_smul_of_pos hH00e (by norm_num)
  have hG01_herm :
      (geomMean (H00e + Δ00) (H11e - Δ11) + geomMean (H11e + Δ11) (H00e - Δ00)).IsHermitian :=
    (posSemidef_geomMean hA1 hA2).isHermitian.add (posSemidef_geomMean hB1 hB2).isHermitian
  have hG_sum_le :
      geomMean (H00e + Δ00) (H11e - Δ11) + geomMean (H11e + Δ11) (H00e - Δ00) ≤
        (2 : ℝ) • geomMean H00e H11e := by
    have hle := le_geomMean_of_fromBlocks_posSemidef h2H00 hG01_herm h2H_blk
    rwa [geomMean_smul_same hH00e hH11e (by norm_num : (0 : ℝ) < 2)] at hle
  have hGe_blk :
      (Matrix.fromBlocks H01e (geomMean H00e H11e) (geomMean H00e H11e)ᴴ H10e).PosSemidef := by
    rw [(posSemidef_geomMean hH00e hH11e).isHermitian.eq, hGe_eq]
    exact fromBlocks_geomMean_posSemidef hH01e hH10e
  have hW_sq := re_quadForm_sq_le_of_fromBlocks_posSemidef hAlak u
  let g0 : ℝ := (star u ⬝ᵥ (geomMean (H00e + Δ00) (H11e - Δ11) *ᵥ u)).re
  let g1 : ℝ := (star u ⬝ᵥ (geomMean (H11e + Δ11) (H00e - Δ00) *ᵥ u)).re
  let ge : ℝ := (star u ⬝ᵥ (geomMean H00e H11e *ᵥ u)).re
  have hg_sum_le : g0 + g1 ≤ 2 * ge := by
    have hnn : 0 ≤ (star u ⬝ᵥ ((((2 : ℝ) • geomMean H00e H11e -
        (geomMean (H00e + Δ00) (H11e - Δ11) +
         geomMean (H11e + Δ11) (H00e - Δ00))) *ᵥ u))).re :=
      (Matrix.le_iff.mp hG_sum_le).re_dotProduct_nonneg u
    have hexp : (star u ⬝ᵥ ((((2 : ℝ) • geomMean H00e H11e -
        (geomMean (H00e + Δ00) (H11e - Δ11) +
         geomMean (H11e + Δ11) (H00e - Δ00))) *ᵥ u))).re = 2 * ge - (g0 + g1) := by
      simp [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, Complex.real_smul, g0, g1, ge]
    linarith
  have hamgm : g0 * g1 ≤ ge ^ 2 := by
    have hg0_nn : 0 ≤ g0 := (posSemidef_geomMean hA1 hA2).re_dotProduct_nonneg u
    have hg1_nn : 0 ≤ g1 := (posSemidef_geomMean hB1 hB2).re_dotProduct_nonneg u
    have hsq : 0 ≤ (g0 - g1) ^ 2 := sq_nonneg _
    nlinarith
  have hW_le_ge2 : ((star u ⬝ᵥ (W *ᵥ u)).re) ^ 2 ≤ ge ^ 2 := le_trans hW_sq hamgm
  exact le_trans hW_le_ge2 (re_quadForm_sq_le_of_fromBlocks_posSemidef hGe_blk u)

/-- Regularized single-`ε` core of the crossed-coherence theorem. -/
private lemma crossed_coherence_regularized_step {α : Type*} [Fintype α] [DecidableEq α]
    (P0 P1 Q0 Q1 : Operator α)
    (Δ00 Δ11 W : Operator (α × α))
    (u : α × α → ℂ)
    (hP0 : P0.PosSemidef) (hP1 : P1.PosSemidef)
    (hQ0 : Q0.PosSemidef) (hQ1 : Q1.PosSemidef)
    (hΔ00 : Δ00.PosSemidef) (hΔ11 : Δ11.PosSemidef)
    (hQ00_psd : (P0 ⊗ₖ Q0 - Δ00).PosSemidef)
    (hQ11_psd : (P1 ⊗ₖ Q1 - Δ11).PosSemidef)
    (hDir0 : (Matrix.fromBlocks (P0 ⊗ₖ Q0 + Δ00) W Wᴴ (P1 ⊗ₖ Q1 + Δ11)).PosSemidef)
    (hRev0 : (Matrix.fromBlocks (P1 ⊗ₖ Q1 - Δ11) W Wᴴ (P0 ⊗ₖ Q0 - Δ00)).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((star u ⬝ᵥ (W *ᵥ u)).re) ^ 2 ≤
      ((star u ⬝ᵥ ((P0 ⊗ₖ Q1) *ᵥ u)).re +
        ε * ((star u ⬝ᵥ ((P0 ⊗ₖ (1 : Operator α) + (1 : Operator α) ⊗ₖ Q1) *ᵥ u)).re +
             (star u ⬝ᵥ ((1 : Operator (α × α)) *ᵥ u)).re)) *
      ((star u ⬝ᵥ ((P1 ⊗ₖ Q0) *ᵥ u)).re +
        ε * ((star u ⬝ᵥ ((P1 ⊗ₖ (1 : Operator α) + (1 : Operator α) ⊗ₖ Q0) *ᵥ u)).re +
             (star u ⬝ᵥ ((1 : Operator (α × α)) *ᵥ u)).re)) := by
  have hP0e : (P0 + ε • (1 : Operator α)).PosDef := posDef_of_posSemidef_add_pos_smul_one hP0 hε
  have hP1e : (P1 + ε • (1 : Operator α)).PosDef := posDef_of_posSemidef_add_pos_smul_one hP1 hε
  have hQ0e : (Q0 + ε • (1 : Operator α)).PosDef := posDef_of_posSemidef_add_pos_smul_one hQ0 hε
  have hQ1e : (Q1 + ε • (1 : Operator α)).PosDef := posDef_of_posSemidef_add_pos_smul_one hQ1 hε
  have hH00e : ((P0 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))).PosDef :=
    hP0e.kronecker hQ0e
  have hH11e : ((P1 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))).PosDef :=
    hP1e.kronecker hQ1e
  have hH01e : ((P0 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))).PosDef :=
    hP0e.kronecker hQ1e
  have hH10e : ((P1 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))).PosDef :=
    hP1e.kronecker hQ0e
  let δ00 := ε • (P0 ⊗ₖ (1 : Operator α) + (1 : Operator α) ⊗ₖ Q0) +
    (ε ^ 2) • (1 : Operator (α × α))
  let δ11 := ε • (P1 ⊗ₖ (1 : Operator α) + (1 : Operator α) ⊗ₖ Q1) +
    (ε ^ 2) • (1 : Operator (α × α))
  have hδ00_pd : δ00.PosDef := by
    dsimp [δ00]; rw [add_comm]
    exact posDef_add_posSemidef (posDef_pos_smul_one (sq_pos_of_pos hε))
      (((hP0.kronecker Matrix.PosSemidef.one).add (Matrix.PosSemidef.one.kronecker hQ0)).smul hε.le)
  have hδ11_pd : δ11.PosDef := by
    dsimp [δ11]; rw [add_comm]
    exact posDef_add_posSemidef (posDef_pos_smul_one (sq_pos_of_pos hε))
      (((hP1.kronecker Matrix.PosSemidef.one).add (Matrix.PosSemidef.one.kronecker hQ1)).smul hε.le)
  have hH00e_eq : (P0 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α)) = P0 ⊗ₖ Q0 + δ00 :=
    kronecker_add_smul_one P0 Q0 ε
  have hH11e_eq : (P1 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α)) = P1 ⊗ₖ Q1 + δ11 :=
    kronecker_add_smul_one P1 Q1 ε
  have hA1 : (((P0 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) + Δ00).PosDef :=
    posDef_add_posSemidef hH00e hΔ00
  have hB1 : (((P1 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))) + Δ11).PosDef :=
    posDef_add_posSemidef hH11e hΔ11
  have hA2 : (((P1 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))) - Δ11).PosDef := by
    have heq : ((P1 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))) - Δ11 =
        δ11 + (P1 ⊗ₖ Q1 - Δ11) := by rw [hH11e_eq]; abel
    rw [heq]; exact posDef_add_posSemidef hδ11_pd hQ11_psd
  have hB2 : (((P0 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) - Δ00).PosDef := by
    have heq : ((P0 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) - Δ00 =
        δ00 + (P0 ⊗ₖ Q0 - Δ00) := by rw [hH00e_eq]; abel
    rw [heq]; exact posDef_add_posSemidef hδ00_pd hQ00_psd
  have hDir_e :
      (Matrix.fromBlocks (((P0 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) + Δ00) W Wᴴ
        (((P1 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))) + Δ11)).PosSemidef := by
    have h := hDir0.add (fromBlocks_diag_posSemidef hδ00_pd.posSemidef hδ11_pd.posSemidef)
    have heq1 : (P0 ⊗ₖ Q0 + Δ00) + δ00 =
        ((P0 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) + Δ00 := by
      rw [hH00e_eq]; abel
    have heq2 : (P1 ⊗ₖ Q1 + Δ11) + δ11 =
        ((P1 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))) + Δ11 := by
      rw [hH11e_eq]; abel
    simpa [Matrix.fromBlocks_add, heq1, heq2] using h
  have hRev_e :
      (Matrix.fromBlocks (((P1 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))) - Δ11) W Wᴴ
        (((P0 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) - Δ00)).PosSemidef := by
    have h := hRev0.add (fromBlocks_diag_posSemidef hδ11_pd.posSemidef hδ00_pd.posSemidef)
    have heq1 : (P1 ⊗ₖ Q1 - Δ11) + δ11 =
        ((P1 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))) - Δ11 := by
      rw [hH11e_eq]; abel
    have heq2 : (P0 ⊗ₖ Q0 - Δ00) + δ00 =
        ((P0 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) - Δ00 := by
      rw [hH00e_eq]; abel
    simpa [Matrix.fromBlocks_add, heq1, heq2] using h
  have hGe_eq :
      geomMean ((P0 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α)))
               ((P1 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))) =
      geomMean ((P0 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α)))
               ((P1 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) := by
    rw [geomMean_kronecker hP0e hP1e hQ0e hQ1e,
      geomMean_kronecker hP0e hP1e hQ1e hQ0e,
      geomMean_comm hQ0e hQ1e]
  have hswap := quadForm_sq_le_of_alakhrass_swap u
    hH00e hH11e hH01e hH10e hA1 hB1 hA2 hB2 hDir_e hRev_e hGe_eq
  have hI_nn : 0 ≤ (star u ⬝ᵥ ((1 : Operator (α × α)) *ᵥ u)).re :=
    Matrix.PosSemidef.one.re_dotProduct_nonneg u
  have he2_le : ε ^ 2 ≤ ε := by nlinarith
  have hmul_le :
      (ε ^ 2) * (star u ⬝ᵥ ((1 : Operator (α × α)) *ᵥ u)).re ≤
        ε * (star u ⬝ᵥ ((1 : Operator (α × α)) *ᵥ u)).re :=
    mul_le_mul_of_nonneg_right he2_le hI_nn
  have hH01e_u :
      (star u ⬝ᵥ (((P0 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))) *ᵥ u)).re ≤
        (star u ⬝ᵥ ((P0 ⊗ₖ Q1) *ᵥ u)).re +
          ε * ((star u ⬝ᵥ ((P0 ⊗ₖ (1 : Operator α) + (1 : Operator α) ⊗ₖ Q1) *ᵥ u)).re +
               (star u ⬝ᵥ ((1 : Operator (α × α)) *ᵥ u)).re) := by
    have hexp := kronecker_add_smul_one P0 Q1 ε
    have hre :
        (star u ⬝ᵥ (((P0 + ε • (1 : Operator α)) ⊗ₖ (Q1 + ε • (1 : Operator α))) *ᵥ u)).re =
        (star u ⬝ᵥ ((P0 ⊗ₖ Q1) *ᵥ u)).re +
        ε * (star u ⬝ᵥ ((P0 ⊗ₖ (1 : Operator α) + (1 : Operator α) ⊗ₖ Q1) *ᵥ u)).re +
        (ε ^ 2) * (star u ⬝ᵥ ((1 : Operator (α × α)) *ᵥ u)).re := by
      rw [hexp]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    linarith
  have hH10e_u :
      (star u ⬝ᵥ (((P1 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) *ᵥ u)).re ≤
        (star u ⬝ᵥ ((P1 ⊗ₖ Q0) *ᵥ u)).re +
          ε * ((star u ⬝ᵥ ((P1 ⊗ₖ (1 : Operator α) + (1 : Operator α) ⊗ₖ Q0) *ᵥ u)).re +
               (star u ⬝ᵥ ((1 : Operator (α × α)) *ᵥ u)).re) := by
    have hexp := kronecker_add_smul_one P1 Q0 ε
    have hre :
        (star u ⬝ᵥ (((P1 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) *ᵥ u)).re =
        (star u ⬝ᵥ ((P1 ⊗ₖ Q0) *ᵥ u)).re +
        ε * (star u ⬝ᵥ ((P1 ⊗ₖ (1 : Operator α) + (1 : Operator α) ⊗ₖ Q0) *ᵥ u)).re +
        (ε ^ 2) * (star u ⬝ᵥ ((1 : Operator (α × α)) *ᵥ u)).re := by
      rw [hexp]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    linarith
  have h10_nn :
      0 ≤ (star u ⬝ᵥ (((P1 + ε • (1 : Operator α)) ⊗ₖ (Q0 + ε • (1 : Operator α))) *ᵥ u)).re :=
    hH10e.posSemidef.re_dotProduct_nonneg u
  have h01_rhs_nn :
      0 ≤ (star u ⬝ᵥ ((P0 ⊗ₖ Q1) *ᵥ u)).re +
          ε * ((star u ⬝ᵥ ((P0 ⊗ₖ (1 : Operator α) + (1 : Operator α) ⊗ₖ Q1) *ᵥ u)).re +
               (star u ⬝ᵥ ((1 : Operator (α × α)) *ᵥ u)).re) :=
    le_trans (hH01e.posSemidef.re_dotProduct_nonneg u) hH01e_u
  exact le_trans hswap (mul_le_mul hH01e_u hH10e_u h10_nn h01_rhs_nn)

/-- **Sharp `n`-Copy Crossed-Coherence Theorem** (Gao, `doi:10.5281/zenodo.24663540`, Lemma 3;
Blakaj et al., `arXiv:2611.37775v2`, Theorem 5.1):
Given a 1-copy certified representation `(KA, KB, Q)` of `c • ρ` (`c > 0`, `ρ ≥ 0`, `ρᵀ = ρ`),
for every `n : ℕ` and all positive semidefinite `X₀, X₁` and `Y₀, Y₁` on `CopyBasis n Out`,
`‖√(X₀ ⊗ Y₀) ρ^{⊗ n} √(X₁ ⊗ Y₁)‖₁ ≤ √(Re(tr(ρ^{⊗ n}(X₀ ⊗ Y₁))) · Re(tr(ρ^{⊗ n}(X₁ ⊗ Y₀))))`. -/
theorem sharp_crossed_coherence_of_oneCopy_certificate
    {In Out : Type*} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (KA KB : Operator (In × Out))
    (Q : Operator ((In × In) × (Out × Out)))
    (ρ : Operator (Out × Out)) (c : ℝ)
    (hc_pos : 0 < c)
    (hρ_psd : ρ.PosSemidef)
    (hρ_symm : ρᵀ = ρ)
    (hKA : KA.PosSemidef) (hKB : KB.PosSemidef)
    (hJ_sub_Q : (prodChoiKernel KA KB - Q).PosSemidef)
    (hJ_add_Q : (prodChoiKernel KA KB + Q).PosSemidef)
    (hQ_inT : (choiInputTranspose Q).PosSemidef)
    (hJ_R : ∀ x y : Out × Out,
      (∑ a : In, ∑ b : In, (prodChoiKernel KA KB) ((a, a), x) ((b, b), y)) = (c : ℂ) * ρ x y)
    (hQ_R : ∀ x y : Out × Out,
      (∑ a : In, ∑ b : In, Q ((a, a), x) ((b, b), y)) = (c : ℂ) * ρ x y)
    (n : ℕ)
    (X0 X1 : Operator (CopyBasis n Out))
    (Y0 Y1 : Operator (CopyBasis n Out))
    (hX0 : X0.PosSemidef) (hX1 : X1.PosSemidef)
    (hY0 : Y0.PosSemidef) (hY1 : Y1.PosSemidef) :
    traceNorm (CFC.sqrt (X0 ⊗ₖ Y0) * groupedTensorPower ρ n * CFC.sqrt (X1 ⊗ₖ Y1)) ≤
      Real.sqrt (((groupedTensorPower ρ n * (X0 ⊗ₖ Y1)).trace).re *
                 ((groupedTensorPower ρ n * (X1 ⊗ₖ Y0)).trace).re) := by
  let R1 : Operator (Out × Out) := (c : ℂ) • ρ
  have hR1_psd : R1.PosSemidef := by
    have heq : R1 = c • ρ := by ext x y; simp [R1, Complex.real_smul]
    rw [heq]; exact hρ_psd.smul hc_pos.le
  have hR1_symm : R1ᵀ = R1 := by
    ext x y
    have h := congrFun (congrFun hρ_symm x) y
    simp only [Matrix.transpose_apply] at h ⊢
    simp [R1, h]
  have hcn_pos : 0 < c ^ n := pow_pos hc_pos n
  have hRn_eq : groupedTensorPower R1 n = (c ^ n) • groupedTensorPower ρ n := by
    ext p q
    simp [groupedTensorPower, R1, Finset.prod_mul_distrib, Complex.real_smul]
  let J1 := prodChoiKernel KA KB
  let Jn := groupedChoiPower J1 n
  let Qn := groupedChoiPower Q n
  let KAn := groupedTensorPower KA n
  let KBn := groupedTensorPower KB n
  have hKAn : KAn.PosSemidef := groupedTensorPower_posSemidef hKA n
  have hKBn : KBn.PosSemidef := groupedTensorPower_posSemidef hKB n
  have hJn_eq : Jn = prodChoiKernel KAn KBn := groupedChoiPower_prodChoiKernel KA KB n
  have hJ1_psd : J1.PosSemidef := by
    have h2J := (hJ_sub_Q.add hJ_add_Q).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have halg : (1 / 2 : ℝ) • ((J1 - Q) + (J1 + Q)) = J1 := by
      ext p q; simp [Complex.real_smul]; ring
    rwa [halg] at h2J
  have hJn_psd : Jn.PosSemidef := groupedChoiPower_posSemidef hJ1_psd n
  have hJn_sub_Qn : (Jn - Qn).PosSemidef :=
    (groupedChoiPower_sub_add_posSemidef hJ_sub_Q hJ_add_Q n).1
  have hQn_inT : (choiInputTranspose Qn).PosSemidef := by
    rw [groupedChoiPower_inputTranspose]
    exact groupedChoiPower_posSemidef hQ_inT n
  have hQn_herm : Qn.IsHermitian := by
    have hinTh := hQn_inT.isHermitian
    ext p q
    have h := congrFun (congrFun hinTh.eq (q.1, p.2)) (p.1, q.2)
    simpa [choiInputTranspose] using h
  let D00 := X0 ⊗ₖ Y0
  let D11 := X1 ⊗ₖ Y1
  let D01 := X0 ⊗ₖ Y1
  let D10 := X1 ⊗ₖ Y0
  have hD00 : D00.PosSemidef := hX0.kronecker hY0
  have hD11 : D11.PosSemidef := hX1.kronecker hY1
  have hD01 : D01.PosSemidef := hX0.kronecker hY1
  have hD10 : D10.PosSemidef := hX1.kronecker hY0
  let Rn := groupedTensorPower R1 n
  have hRn_psd : Rn.PosSemidef := groupedTensorPower_posSemidef hR1_psd n
  let S00 := CFC.sqrt D00
  let S11 := CFC.sqrt D11
  have hS00_h : S00ᴴ = S00 := (CFC.sqrt_nonneg D00).posSemidef.isHermitian.eq
  have hS11_h : S11ᴴ = S11 := (CFC.sqrt_nonneg D11).posSemidef.isHermitian.eq
  have hS00_sq : S00 * S00 = D00 := CFC.sqrt_mul_sqrt_self D00 hD00.nonneg
  have hS11_sq : S11 * S11 = D11 := CFC.sqrt_mul_sqrt_self D11 hD11.nonneg
  let M_target := S11 * Rn * S00
  obtain ⟨U, hU_tr⟩ := exists_unitary_re_trace_mul_eq_traceNorm M_target
  have htn_symm : traceNorm M_target = traceNorm (S00 * Rn * S11) := by
    have hconj : M_targetᴴ = S00 * Rn * S11 := by
      simp [M_target, Matrix.conjTranspose_mul, hS00_h, hS11_h, hRn_psd.isHermitian.eq,
        Matrix.mul_assoc]
    rw [← traceNorm_conjTranspose M_target, hconj]
  let Um : Operator (CopyBasis n Out × CopyBasis n Out) := (U : Operator _)
  have hUmU : Umᴴ * Um = 1 := Unitary.coe_star_mul_self U
  let Z := S00 * Um * S11
  have hRnZ_tr : ((Rn * Z).trace).re = traceNorm (S00 * Rn * S11) := by
    have hcyc : (Rn * Z).trace = (Um * M_target).trace := by
      calc (Rn * Z).trace
          = ((Rn * S00) * (Um * S11)).trace := by simp only [Z, Matrix.mul_assoc]
        _ = ((Um * S11) * (Rn * S00)).trace := Matrix.trace_mul_comm _ _
        _ = (Um * M_target).trace := by simp only [M_target, Matrix.mul_assoc]
    rw [hcyc, hU_tr, htn_symm]
  have h22_U : (S11 * Umᴴ) * (Um * S11) = D11 := by
    calc (S11 * Umᴴ) * (Um * S11)
        = S11 * ((Umᴴ * Um) * S11) := by simp only [Matrix.mul_assoc]
      _ = D11 := by rw [hUmU, Matrix.one_mul, hS11_sq]
  have hB_pos : (Matrix.fromBlocks D00 Z Zᴴ D11).PosSemidef := by
    let Lp : Operator ((CopyBasis n Out × CopyBasis n Out) ⊕ (CopyBasis n Out × CopyBasis n Out)) :=
      Matrix.fromBlocks S00 0 (S11 * Umᴴ) 0
    have hLL : Lp * Lpᴴ = Matrix.fromBlocks D00 Z Zᴴ D11 := by
      simp [Lp, Z, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        hS00_h, hS11_h, hS00_sq, h22_U, Matrix.mul_assoc]
    rw [← hLL]
    exact Matrix.posSemidef_self_mul_conjTranspose Lp
  have hB_neg : (Matrix.fromBlocks D00 (-Z) (-Z)ᴴ D11).PosSemidef := by
    let Ln : Operator ((CopyBasis n Out × CopyBasis n Out) ⊕ (CopyBasis n Out × CopyBasis n Out)) :=
      Matrix.fromBlocks S00 0 (-(S11 * Umᴴ)) 0
    have hLL : Ln * Lnᴴ = Matrix.fromBlocks D00 (-Z) (-Z)ᴴ D11 := by
      simp [Ln, Z, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        hS00_h, hS11_h, hS00_sq, h22_U, Matrix.mul_assoc]
    rw [← hLL]
    exact Matrix.posSemidef_self_mul_conjTranspose Ln
  let W := choiPullback Qn Z
  let P0 := choiPullback KAn X0
  let P1 := choiPullback KAn X1
  let Q0 := choiPullback KBn Y0
  let Q1 := choiPullback KBn Y1
  let Δ00 := choiPullback (Jn - Qn) D00
  let Δ11 := choiPullback (Jn - Qn) D11
  have hP0 : P0.PosSemidef := choiPullback_posSemidef hKAn hX0
  have hP1 : P1.PosSemidef := choiPullback_posSemidef hKAn hX1
  have hQ0 : Q0.PosSemidef := choiPullback_posSemidef hKBn hY0
  have hQ1 : Q1.PosSemidef := choiPullback_posSemidef hKBn hY1
  have hΔ00 : Δ00.PosSemidef := choiPullback_posSemidef hJn_sub_Qn hD00
  have hΔ11 : Δ11.PosSemidef := choiPullback_posSemidef hJn_sub_Qn hD11
  have hH00_fac : choiPullback Jn D00 = P0 ⊗ₖ Q0 := by
    dsimp [D00, P0, Q0]; rw [hJn_eq, choiPullback_prodChoiKernel_kronecker]
  have hH11_fac : choiPullback Jn D11 = P1 ⊗ₖ Q1 := by
    dsimp [D11, P1, Q1]; rw [hJn_eq, choiPullback_prodChoiKernel_kronecker]
  have hH01_fac : choiPullback Jn D01 = P0 ⊗ₖ Q1 := by
    dsimp [D01, P0, Q1]; rw [hJn_eq, choiPullback_prodChoiKernel_kronecker]
  have hH10_fac : choiPullback Jn D10 = P1 ⊗ₖ Q0 := by
    dsimp [D10, P1, Q0]; rw [hJn_eq, choiPullback_prodChoiKernel_kronecker]
  have hDir0 : (Matrix.fromBlocks (P0 ⊗ₖ Q0 + Δ00) W Wᴴ (P1 ⊗ₖ Q1 + Δ11)).PosSemidef := by
    have h1 := choiPullback_fromBlocks_posSemidef hJn_psd hB_pos
    have h2 := choiPullback_fromBlocks_posSemidef hJn_sub_Qn hB_neg
    have hsum := h1.add h2
    rw [Matrix.fromBlocks_add] at hsum
    have hW12 : choiPullback Jn Z + choiPullback (Jn - Qn) (-Z) = W := by
      rw [choiPullback_neg_right, choiPullback_sub]; dsimp [W]; abel
    have hW21 : choiPullback Jn Zᴴ + choiPullback (Jn - Qn) (-Z)ᴴ = Wᴴ := by
      rw [Matrix.conjTranspose_neg, choiPullback_neg_right, choiPullback_sub,
        ← choiPullback_conjTranspose hQn_herm Z]
      dsimp [W]; abel
    rw [hH00_fac, hH11_fac, hW12, hW21] at hsum
    exact hsum
  have hRev0 : (Matrix.fromBlocks (P1 ⊗ₖ Q1 - Δ11) W Wᴴ (P0 ⊗ₖ Q0 - Δ00)).PosSemidef := by
    have h1 := choiPullback_fromBlocks_posSemidef hQn_inT hB_pos
    simp only [choiPullback_inputTranspose] at h1
    have h1T := h1.transpose
    rw [Matrix.fromBlocks_transpose] at h1T
    simp only [Matrix.transpose_transpose] at h1T
    have hWh_eq : choiPullback Qn Zᴴ = Wᴴ := (choiPullback_conjTranspose hQn_herm Z).symm
    rw [hWh_eq] at h1T
    have hsw := fromBlocks_swap_posSemidef h1T
    have hQ00 : choiPullback Qn D00 = P0 ⊗ₖ Q0 - Δ00 := by
      rw [← hH00_fac]; dsimp [Δ00]; rw [choiPullback_sub]; abel
    have hQ11 : choiPullback Qn D11 = P1 ⊗ₖ Q1 - Δ11 := by
      rw [← hH11_fac]; dsimp [Δ11]; rw [choiPullback_sub]; abel
    rwa [hQ11, hQ00] at hsw
  have hQ00_psd : (P0 ⊗ₖ Q0 - Δ00).PosSemidef := by
    have hQ00 : P0 ⊗ₖ Q0 - Δ00 = (choiPullback (choiInputTranspose Qn) D00)ᵀ := by
      rw [choiPullback_inputTranspose, Matrix.transpose_transpose, ← hH00_fac]
      dsimp [Δ00]; rw [choiPullback_sub]; abel
    rw [hQ00]; exact (choiPullback_posSemidef hQn_inT hD00).transpose
  have hQ11_psd : (P1 ⊗ₖ Q1 - Δ11).PosSemidef := by
    have hQ11 : P1 ⊗ₖ Q1 - Δ11 = (choiPullback (choiInputTranspose Qn) D11)ᵀ := by
      rw [choiPullback_inputTranspose, Matrix.transpose_transpose, ← hH11_fac]
      dsimp [Δ11]; rw [choiPullback_sub]; abel
    rw [hQ11]; exact (choiPullback_posSemidef hQn_inT hD11).transpose
  let u := maxEntVec (In := CopyBasis n In)
  have huW : (star u ⬝ᵥ (W *ᵥ u)).re = ((Rn * Z).trace).re :=
    congrArg Complex.re (maxEntVec_quadForm_groupedChoiPower Q R1 hR1_symm hQ_R n Z)
  let c01 : ℝ := ((Rn * D01).trace).re
  let c10 : ℝ := ((Rn * D10).trace).re
  have hc01_eq : (star u ⬝ᵥ ((P0 ⊗ₖ Q1) *ᵥ u)).re = c01 := by
    rw [← hH01_fac]
    exact congrArg Complex.re (maxEntVec_quadForm_groupedChoiPower J1 R1 hR1_symm hJ_R n D01)
  have hc10_eq : (star u ⬝ᵥ ((P1 ⊗ₖ Q0) *ᵥ u)).re = c10 := by
    rw [← hH10_fac]
    exact congrArg Complex.re (maxEntVec_quadForm_groupedChoiPower J1 R1 hR1_symm hJ_R n D10)
  have hc01_nn : 0 ≤ c01 := by rw [← hc01_eq]; exact (hP0.kronecker hQ1).re_dotProduct_nonneg u
  have hc10_nn : 0 ≤ c10 := by rw [← hc10_eq]; exact (hP1.kronecker hQ0).re_dotProduct_nonneg u
  let M1 : ℝ :=
    (star u ⬝ᵥ ((P0 ⊗ₖ (1 : Operator (CopyBasis n In)) +
      (1 : Operator (CopyBasis n In)) ⊗ₖ Q1) *ᵥ u)).re +
    (star u ⬝ᵥ ((1 : Operator (CopyBasis n In × CopyBasis n In)) *ᵥ u)).re
  let M2 : ℝ :=
    (star u ⬝ᵥ ((P1 ⊗ₖ (1 : Operator (CopyBasis n In)) +
      (1 : Operator (CopyBasis n In)) ⊗ₖ Q0) *ᵥ u)).re +
    (star u ⬝ᵥ ((1 : Operator (CopyBasis n In × CopyBasis n In)) *ᵥ u)).re
  have hM1_nn : 0 ≤ M1 :=
    add_nonneg (((hP0.kronecker Matrix.PosSemidef.one).add
      (Matrix.PosSemidef.one.kronecker hQ1)).re_dotProduct_nonneg u)
      (Matrix.PosSemidef.one.re_dotProduct_nonneg u)
  have hM2_nn : 0 ≤ M2 :=
    add_nonneg (((hP1.kronecker Matrix.PosSemidef.one).add
      (Matrix.PosSemidef.one.kronecker hQ0)).re_dotProduct_nonneg u)
      (Matrix.PosSemidef.one.re_dotProduct_nonneg u)
  have hsq_final : traceNorm (S00 * Rn * S11) ^ 2 ≤ c01 * c10 := by
    rw [← hRnZ_tr]
    refine eps_limit_quad_bound hc01_nn hc10_nn hM1_nn hM2_nn fun ε hε hε1 => ?_
    have hstep := crossed_coherence_regularized_step P0 P1 Q0 Q1 Δ00 Δ11 W u
      hP0 hP1 hQ0 hQ1 hΔ00 hΔ11 hQ00_psd hQ11_psd hDir0 hRev0 hε hε1
    rwa [huW, hc01_eq, hc10_eq] at hstep
  have htn_scale :
      traceNorm (S00 * Rn * S11) =
        (c ^ n) * traceNorm (S00 * groupedTensorPower ρ n * S11) := by
    have hmat : S00 * Rn * S11 = ((c ^ n : ℝ) : ℂ) • (S00 * groupedTensorPower ρ n * S11) := by
      have hRnc : Rn = ((c ^ n : ℝ) : ℂ) • groupedTensorPower ρ n := by
        ext x y; simp [Rn, hRn_eq, Complex.real_smul]
      rw [hRnc, Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcn_pos]
  have hc01_scale : c01 = (c ^ n) * ((groupedTensorPower ρ n * D01).trace).re := by
    dsimp [c01, Rn]; rw [hRn_eq, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hc10_scale : c10 = (c ^ n) * ((groupedTensorPower ρ n * D10).trace).re := by
    dsimp [c10, Rn]; rw [hRn_eq, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [htn_scale, hc01_scale, hc10_scale] at hsq_final
  have hcn2_pos : 0 < (c ^ n) ^ 2 := sq_pos_of_pos hcn_pos
  have hsq_rho :
      traceNorm (S00 * groupedTensorPower ρ n * S11) ^ 2 ≤
        ((groupedTensorPower ρ n * D01).trace).re *
        ((groupedTensorPower ρ n * D10).trace).re := by
    nlinarith
  have _ := hD01; have _ := hD10
  rw [← Real.sqrt_sq (traceNorm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq_rho

/-- **Sharp `2 / 3` Finite-Transcript Bit-Gap Theorem from a One-Copy Certificate**:
Every state `ρ` admitting a 1-copy certified representation `(KA, KB, Q)` satisfies
`FiniteTranscriptBitGap W (2 / 3)` for every copy count `n : ℕ` and every purification `W`. -/
theorem finiteTranscriptBitGap_two_thirds_of_oneCopy_certificate
    {In Out : Type*} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (KA KB : Operator (In × Out))
    (Q : Operator ((In × In) × (Out × Out)))
    (ρ : Operator (Out × Out)) (c : ℝ)
    (hc_pos : 0 < c)
    (hρ_psd : ρ.PosSemidef)
    (hρ_symm : ρᵀ = ρ)
    (hKA : KA.PosSemidef) (hKB : KB.PosSemidef)
    (hJ_sub_Q : (prodChoiKernel KA KB - Q).PosSemidef)
    (hJ_add_Q : (prodChoiKernel KA KB + Q).PosSemidef)
    (hQ_inT : (choiInputTranspose Q).PosSemidef)
    (hJ_R : ∀ x y : Out × Out,
      (∑ a : In, ∑ b : In, (prodChoiKernel KA KB) ((a, a), x) ((b, b), y)) = (c : ℂ) * ρ x y)
    (hQ_R : ∀ x y : Out × Out,
      (∑ a : In, ∑ b : In, Q ((a, a), x) ((b, b), y)) = (c : ℂ) * ρ x y)
    (n : ℕ)
    (W : Operator (CopyBasis n Out × CopyBasis n Out))
    (hW : W * Wᴴ = groupedTensorPower ρ n) :
    FiniteTranscriptBitGap W (2 / 3) := by
  intro m X Y σ hX hY hσ τ htr_τ htr_σ
  let p : Fin m → Fin 2 → Fin 2 → ℝ := fun t i j => ((τ t i j).trace).re
  let s : Fin m → ℝ := fun t => ((σ t).trace).re
  let d00 : Fin m → ℝ := fun t => traceNorm (τ t 0 0 - (1 / 2 : ℂ) • σ t)
  let d11 : Fin m → ℝ := fun t => traceNorm (τ t 1 1 - (1 / 2 : ℂ) • σ t)
  have hτ_psd : ∀ t i j, (τ t i j).PosSemidef := by
    intro t i j
    exact (((hX t i).kronecker (hY t j)).conjTranspose_mul_mul_same W).transpose
  have hp_nn : ∀ t i j, 0 ≤ p t i j := fun t i j => re_trace_nonneg_of_posSemidef (hτ_psd t i j)
  have hτ_tr_eq : ∀ t i j,
      (τ t i j).trace = (groupedTensorPower ρ n * (X t i ⊗ₖ Y t j)).trace := by
    intro t i j
    change ((Wᴴ * (X t i ⊗ₖ Y t j) * W)ᵀ).trace = _
    rw [Matrix.trace_transpose, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW]
  have hper_t : ∀ t : Fin m,
      p t 0 0 + p t 0 1 + p t 1 0 + p t 1 1 + s t ≤
        3 * (d00 t + p t 0 1 + p t 1 0 + d11 t) := by
    intro t
    let S_t : Operator (CopyBasis n Out × CopyBasis n Out) := (1 / 2 : ℂ) • σ t
    have hSt_psd : S_t.PosSemidef := by
      have heq : S_t = (1 / 2 : ℝ) • σ t := by ext u v; simp [S_t, Complex.real_smul]
      rw [heq]; exact (hσ t).smul (by norm_num)
    have hSt_tr : (S_t.trace).re = (1 / 2 : ℝ) * s t := by
      dsimp [S_t, s]
      rw [Matrix.trace_smul]
      simp [Complex.mul_re]
    have h3op := three_operator_bit_ineq (τ t 0 0) (τ t 1 1) S_t
      (hτ_psd t 0 0) (hτ_psd t 1 1) hSt_psd
    rw [hSt_tr] at h3op
    have hpur := traceNorm_sqrt_transpose_purification W (groupedTensorPower ρ n)
      (X t 0 ⊗ₖ Y t 0) (X t 1 ⊗ₖ Y t 1) hW
      ((hX t 0).kronecker (hY t 0)) ((hX t 1).kronecker (hY t 1))
    have hcross := sharp_crossed_coherence_of_oneCopy_certificate
      KA KB Q ρ c hc_pos hρ_psd hρ_symm hKA hKB hJ_sub_Q hJ_add_Q hQ_inT hJ_R hQ_R n
      (X t 0) (X t 1) (Y t 0) (Y t 1) (hX t 0) (hX t 1) (hY t 0) (hY t 1)
    have h01_eq : ((groupedTensorPower ρ n * (X t 0 ⊗ₖ Y t 1)).trace).re = p t 0 1 := by
      dsimp [p]; rw [hτ_tr_eq]
    have h10_eq : ((groupedTensorPower ρ n * (X t 1 ⊗ₖ Y t 0)).trace).re = p t 1 0 := by
      dsimp [p]; rw [hτ_tr_eq]
    rw [h01_eq, h10_eq] at hcross
    have hamgm : 2 * Real.sqrt (p t 0 1 * p t 1 0) ≤ p t 0 1 + p t 1 0 := by
      have hsq : 0 ≤ (Real.sqrt (p t 0 1) - Real.sqrt (p t 1 0)) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt (p t 0 1) - Real.sqrt (p t 1 0)) ^ 2 =
          p t 0 1 + p t 1 0 - 2 * (Real.sqrt (p t 0 1) * Real.sqrt (p t 1 0)) := by
        calc (Real.sqrt (p t 0 1) - Real.sqrt (p t 1 0)) ^ 2
            = Real.sqrt (p t 0 1) ^ 2 + Real.sqrt (p t 1 0) ^ 2 -
                2 * (Real.sqrt (p t 0 1) * Real.sqrt (p t 1 0)) := by ring
          _ = p t 0 1 + p t 1 0 - 2 * (Real.sqrt (p t 0 1) * Real.sqrt (p t 1 0)) := by
                rw [Real.sq_sqrt (hp_nn t 0 1), Real.sq_sqrt (hp_nn t 1 0)]
      rw [Real.sqrt_mul (hp_nn t 0 1)]
      linarith
    have hf_le : traceNorm (CFC.sqrt (τ t 0 0) * CFC.sqrt (τ t 1 1)) ≤
        Real.sqrt (p t 0 1 * p t 1 0) := by
      change traceNorm (CFC.sqrt (Wᴴ * (X t 0 ⊗ₖ Y t 0) * W)ᵀ *
        CFC.sqrt (Wᴴ * (X t 1 ⊗ₖ Y t 1) * W)ᵀ) ≤ _
      rw [hpur]
      exact hcross
    dsimp [p, d00, d11, S_t] at h3op ⊢
    linarith
  have hsum_p : (∑ t : Fin m, (p t 0 0 + p t 0 1 + p t 1 0 + p t 1 1)) = 1 := by
    have hre := congrArg Complex.re htr_τ
    simp only [Complex.re_sum, Complex.one_re, Fin.sum_univ_two] at hre
    convert hre using 2 with t
    dsimp [p]
    ring
  have hsum_s : (∑ t : Fin m, s t) = 1 := by
    have hre := congrArg Complex.re htr_σ
    simpa [s, Complex.re_sum] using hre
  have hterm_eq : ∀ t : Fin m,
      (∑ i : Fin 2, ∑ j : Fin 2,
        traceNorm (τ t i j - (if i = j then (1 / 2 : ℂ) • σ t else 0))) =
      d00 t + p t 0 1 + p t 1 0 + d11 t := by
    intro t
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, sub_zero]
    rw [traceNorm_of_posSemidef (hτ_psd t 0 1), traceNorm_of_posSemidef (hτ_psd t 1 0)]
    dsimp [d00, d11, p]
    ring
  simp_rw [hterm_eq]
  have hsum_ineq :
      (∑ t : Fin m, (p t 0 0 + p t 0 1 + p t 1 0 + p t 1 1 + s t)) ≤
        3 * ∑ t : Fin m, (d00 t + p t 0 1 + p t 1 0 + d11 t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => hper_t t
  have hLHS_2 : (∑ t : Fin m, (p t 0 0 + p t 0 1 + p t 1 0 + p t 1 1 + s t)) = 2 := by
    rw [Finset.sum_add_distrib, hsum_p, hsum_s]
    norm_num
  linarith

end PC000264Proof

namespace PC000264Proof

/-! ## Section 5: Explicit Rational SOS Presentation of Faisal's `Fin 8` Certificate (`arXiv:2611.34921v2`, Theorem 2(b) and Section VI) Pushed Forward to `Fin 10` -/

abbrev W2 := Fin 8 × Fin 8
abbrev W4 := (Fin 8 × Fin 8) × (Fin 8 × Fin 8)

def vec3 {α : Type*} (x0 x1 x2 : α) (i : Fin 3) : α :=
  if i = 0 then x0 else if i = 1 then x1 else x2

@[simp] lemma vec3_zero {α : Type*} (x0 x1 x2 : α) : vec3 x0 x1 x2 0 = x0 := rfl
@[simp] lemma vec3_one  {α : Type*} (x0 x1 x2 : α) : vec3 x0 x1 x2 1 = x1 := rfl
@[simp] lemma vec3_two  {α : Type*} (x0 x1 x2 : α) : vec3 x0 x1 x2 2 = x2 := rfl

def mat3 {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) : Matrix (Fin 3) (Fin 3) α :=
  fun i j => vec3 (vec3 a00 a01 a02 j) (vec3 a10 a11 a12 j) (vec3 a20 a21 a22 j) i

@[simp] lemma mat3_apply {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) (i j : Fin 3) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 i j =
      vec3 (vec3 a00 a01 a02 j) (vec3 a10 a11 a12 j) (vec3 a20 a21 a22 j) i := rfl

def vec6 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) (k : Fin 6) : α :=
  if k = 0 then x0
  else if k = 1 then x1
  else if k = 2 then x2
  else if k = 3 then x3
  else if k = 4 then x4
  else x5

@[simp] lemma vec6_zero  {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : vec6 x0 x1 x2 x3 x4 x5 0 = x0 := rfl
@[simp] lemma vec6_one   {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : vec6 x0 x1 x2 x3 x4 x5 1 = x1 := rfl
@[simp] lemma vec6_two   {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : vec6 x0 x1 x2 x3 x4 x5 2 = x2 := rfl
@[simp] lemma vec6_three {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : vec6 x0 x1 x2 x3 x4 x5 3 = x3 := rfl
@[simp] lemma vec6_four  {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : vec6 x0 x1 x2 x3 x4 x5 4 = x4 := rfl
@[simp] lemma vec6_five  {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : vec6 x0 x1 x2 x3 x4 x5 5 = x5 := rfl

private lemma conjTranspose_ofReal_smul {α β : Type*} (r : ℝ) (M : Matrix α β ℂ) :
    (((r : ℝ) : ℂ) • M)ᴴ = ((r : ℝ) : ℂ) • Mᴴ := by
  ext i j; simp

private lemma ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℂ) else 0) = (if Q then (1 : ℂ) else 0) := by
  by_cases hP : P
  · have hQ : Q := h.mp hP
    simp [hP, hQ]
  · have hQ : ¬ Q := fun hq => hP (h.mpr hq)
    simp [hP, hQ]

private lemma ite_and_mul_one_zero (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℂ) else 0) * (if Q then (1 : ℂ) else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma star_ite_one_zero (P : Prop) [Decidable P] :
    star (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
  by_cases hP : P <;> simp [hP]

def permOp {α : Type*} [DecidableEq α] (e : Equiv.Perm α) : Operator α :=
  (1 : Operator α).submatrix e id

lemma permOp_apply {α : Type*} [DecidableEq α] (e : Equiv.Perm α) (p q : α) :
    permOp e p q = if e p = q then 1 else 0 := by
  simp [permOp, Matrix.one_apply]

lemma permOp_refl {α : Type*} [DecidableEq α] :
    permOp (Equiv.refl α) = (1 : Operator α) := by
  ext p q; rfl

lemma permOp_mul {α : Type*} [Fintype α] [DecidableEq α] (e1 e2 : Equiv.Perm α) :
    permOp e1 * permOp e2 = permOp (e1.trans e2) := by
  ext p q
  simp only [Matrix.mul_apply, permOp_apply, boole_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Equiv.trans_apply]
  exact ite_one_zero_congr Iff.rfl

lemma permOp_conjTranspose {α : Type*} [DecidableEq α] (e : Equiv.Perm α) :
    (permOp e)ᴴ = permOp e.symm := by
  ext p q
  have hiff : (e q = p) ↔ (e.symm p = q) := by rw [Equiv.symm_apply_eq, eq_comm]
  simp only [Matrix.conjTranspose_apply, permOp_apply, hiff]
  split_ifs <;> simp

lemma permOp_mul_left {α β : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (M : Matrix α β ℂ) (p : α) (z : β) :
    (permOp e * M) p z = M (e p) z := by
  simp [Matrix.mul_apply, permOp_apply]

lemma mul_permOp_right {α β : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix β α ℂ) (e : Equiv.Perm α) (z : β) (q : α) :
    (M * permOp e) z q = M z (e.symm q) := by
  rw [Matrix.mul_apply]
  have h : ∀ r : α, M z r * permOp e r q = if r = e.symm q then M z r else 0 := by
    intro r
    rw [permOp_apply]
    by_cases hr : r = e.symm q
    · simp only [hr, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
    · have her : ¬ (e r = q) := fun hq => hr (by rw [← hq, Equiv.symm_apply_apply])
      simp only [her, hr, ↓reduceIte, mul_zero]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def mkInvol {α : Type*} (f : α → α) (hf : ∀ x, f (f x) = x) : Equiv.Perm α :=
  ⟨f, f, hf, hf⟩

def eS : Equiv.Perm W4 :=
  mkInvol (fun p => ((p.1.2, p.1.1), p.2)) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)

def e13 : Equiv.Perm W4 :=
  mkInvol (fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)

def e14 : Equiv.Perm W4 :=
  mkInvol (fun p => ((p.2.2, p.1.2), (p.2.1, p.1.1))) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)

def e34 : Equiv.Perm W4 :=
  mkInvol (fun p => (p.1, (p.2.2, p.2.1))) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)

def eCp : Equiv.Perm W4 := e13.trans e14
def eCm : Equiv.Perm W4 := e14.trans e13

def permS : Operator W4 := permOp eS
def F13 : Operator W4 := permOp e13
def F14 : Operator W4 := permOp e14
def F34 : Operator W4 := permOp e34
def Cp : Operator W4 := permOp eCp
def Cm : Operator W4 := permOp eCm

lemma F13_apply (p q : W4) : F13 p q = if ((p.2.1, p.1.2), (p.1.1, p.2.2)) = q then 1 else 0 := by
  simp [F13, e13, mkInvol, permOp_apply]

lemma permS_conjTranspose : permSᴴ = permS := permOp_conjTranspose eS
lemma F13_conjTranspose : F13ᴴ = F13 := permOp_conjTranspose e13
lemma F14_conjTranspose : F14ᴴ = F14 := permOp_conjTranspose e14
lemma F34_conjTranspose : F34ᴴ = F34 := permOp_conjTranspose e34
lemma Cp_conjTranspose : Cpᴴ = Cm := permOp_conjTranspose eCp
lemma Cm_conjTranspose : Cmᴴ = Cp := permOp_conjTranspose eCm

private lemma s3_perm_mul (ea eb ec : Equiv.Perm W4) (h : ∀ p : W4, (ea.trans eb) p = ec p) :
    permOp ea * permOp eb = permOp ec := by
  rw [permOp_mul]
  congr 1
  exact Equiv.ext h

lemma F13_mul_F13 : F13 * F13 = 1 :=
  (s3_perm_mul e13 e13 (Equiv.refl W4) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)).trans permOp_refl
lemma F13_mul_F14 : F13 * F14 = Cp := permOp_mul e13 e14
lemma F13_mul_F34 : F13 * F34 = Cm := s3_perm_mul e13 e34 eCm (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma F13_mul_Cp : F13 * Cp = F14 := s3_perm_mul e13 eCp e14 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma F13_mul_Cm : F13 * Cm = F34 := s3_perm_mul e13 eCm e34 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)

lemma F14_mul_F13 : F14 * F13 = Cm := permOp_mul e14 e13
lemma F14_mul_F14 : F14 * F14 = 1 :=
  (s3_perm_mul e14 e14 (Equiv.refl W4) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)).trans permOp_refl
lemma F14_mul_F34 : F14 * F34 = Cp := s3_perm_mul e14 e34 eCp (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma F14_mul_Cp : F14 * Cp = F34 := s3_perm_mul e14 eCp e34 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma F14_mul_Cm : F14 * Cm = F13 := s3_perm_mul e14 eCm e13 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)

lemma F34_mul_F13 : F34 * F13 = Cp := s3_perm_mul e34 e13 eCp (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma F34_mul_F14 : F34 * F14 = Cm := s3_perm_mul e34 e14 eCm (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma F34_mul_F34 : F34 * F34 = 1 :=
  (s3_perm_mul e34 e34 (Equiv.refl W4) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)).trans permOp_refl
lemma F34_mul_Cp : F34 * Cp = F13 := s3_perm_mul e34 eCp e13 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma F34_mul_Cm : F34 * Cm = F14 := s3_perm_mul e34 eCm e14 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)

lemma Cp_mul_F13 : Cp * F13 = F34 := s3_perm_mul eCp e13 e34 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma Cp_mul_F14 : Cp * F14 = F13 := s3_perm_mul eCp e14 e13 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma Cp_mul_F34 : Cp * F34 = F14 := s3_perm_mul eCp e34 e14 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma Cp_mul_Cp : Cp * Cp = Cm := s3_perm_mul eCp eCp eCm (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma Cp_mul_Cm : Cp * Cm = 1 :=
  (s3_perm_mul eCp eCm (Equiv.refl W4) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)).trans permOp_refl

lemma Cm_mul_F13 : Cm * F13 = F14 := s3_perm_mul eCm e13 e14 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma Cm_mul_F14 : Cm * F14 = F34 := s3_perm_mul eCm e14 e34 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma Cm_mul_F34 : Cm * F34 = F13 := s3_perm_mul eCm e34 e13 (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)
lemma Cm_mul_Cp : Cm * Cp = 1 :=
  (s3_perm_mul eCm eCp (Equiv.refl W4) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)).trans permOp_refl
lemma Cm_mul_Cm : Cm * Cm = Cp := s3_perm_mul eCm eCm eCp (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)

def s3Basis : Fin 6 → Operator W4 := vec6 1 F13 F14 F34 Cp Cm

def s3Combo (s : Fin 6 → ℝ) : Operator W4 :=
  ∑ k : Fin 6, ((s k : ℝ) : ℂ) • s3Basis k

lemma s3Combo_add (a b : Fin 6 → ℝ) :
    s3Combo a + s3Combo b = s3Combo (fun k => a k + b k) := by
  ext p q; simp [s3Combo, Fin.sum_univ_six]; ring

lemma s3Combo_sub (a b : Fin 6 → ℝ) :
    s3Combo a - s3Combo b = s3Combo (fun k => a k - b k) := by
  ext p q; simp [s3Combo, Fin.sum_univ_six]; ring

lemma s3Combo_smul (r : ℝ) (a : Fin 6 → ℝ) :
    r • s3Combo a = s3Combo (fun k => r * a k) := by
  ext p q; simp [s3Combo, Fin.sum_univ_six, Complex.real_smul]; ring

lemma s3Combo_conjTranspose (s : Fin 6 → ℝ) :
    (s3Combo s)ᴴ = s3Combo (vec6 (s 0) (s 1) (s 2) (s 3) (s 5) (s 4)) := by
  simp only [s3Combo, Fin.sum_univ_six, Fin.isValue, s3Basis,
    vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five,
    Matrix.conjTranspose_add, conjTranspose_ofReal_smul,
    Matrix.conjTranspose_one, F13_conjTranspose, F14_conjTranspose, F34_conjTranspose,
    Cp_conjTranspose, Cm_conjTranspose]
  ext p q; simp only [Matrix.add_apply, Matrix.smul_apply]; ring

def s3MulVec (a b : Fin 6 → ℝ) : Fin 6 → ℝ :=
  vec6
    (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 5 + a 5 * b 4)
    (a 0 * b 1 + a 1 * b 0 + a 2 * b 5 + a 3 * b 4 + a 4 * b 2 + a 5 * b 3)
    (a 0 * b 2 + a 1 * b 4 + a 2 * b 0 + a 3 * b 5 + a 4 * b 3 + a 5 * b 1)
    (a 0 * b 3 + a 1 * b 5 + a 2 * b 4 + a 3 * b 0 + a 4 * b 1 + a 5 * b 2)
    (a 0 * b 4 + a 1 * b 2 + a 2 * b 3 + a 3 * b 1 + a 4 * b 0 + a 5 * b 5)
    (a 0 * b 5 + a 1 * b 3 + a 2 * b 1 + a 3 * b 2 + a 4 * b 4 + a 5 * b 0)

lemma s3Combo_mul (a b : Fin 6 → ℝ) :
    s3Combo a * s3Combo b = s3Combo (s3MulVec a b) := by
  simp only [s3Combo, Fin.sum_univ_six, Fin.isValue, s3Basis, s3MulVec,
    vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one,
    F13_mul_F13, F13_mul_F14, F13_mul_F34, F13_mul_Cp, F13_mul_Cm,
    F14_mul_F13, F14_mul_F14, F14_mul_F34, F14_mul_Cp, F14_mul_Cm,
    F34_mul_F13, F34_mul_F14, F34_mul_F34, F34_mul_Cp, F34_mul_Cm,
    Cp_mul_F13, Cp_mul_F14, Cp_mul_F34, Cp_mul_Cp, Cp_mul_Cm,
    Cm_mul_F13, Cm_mul_F14, Cm_mul_F34, Cm_mul_Cp, Cm_mul_Cm]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma s3_four_term_sos_posSemidef
    (s b1 b2 b3 b4 : Fin 6 → ℝ) (c1 c2 c3 c4 : ℝ)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (heq : ∀ k : Fin 6,
      c1 * s3MulVec b1 (vec6 (b1 0) (b1 1) (b1 2) (b1 3) (b1 5) (b1 4)) k +
      c2 * s3MulVec b2 (vec6 (b2 0) (b2 1) (b2 2) (b2 3) (b2 5) (b2 4)) k +
      c3 * s3MulVec b3 (vec6 (b3 0) (b3 1) (b3 2) (b3 3) (b3 5) (b3 4)) k +
      c4 * s3MulVec b4 (vec6 (b4 0) (b4 1) (b4 2) (b4 3) (b4 5) (b4 4)) k = s k) :
    (s3Combo s).PosSemidef := by
  have hmat :
      c1 • (s3Combo b1 * (s3Combo b1)ᴴ) +
      c2 • (s3Combo b2 * (s3Combo b2)ᴴ) +
      c3 • (s3Combo b3 * (s3Combo b3)ᴴ) +
      c4 • (s3Combo b4 * (s3Combo b4)ᴴ) = s3Combo s := by
    simp only [s3Combo_conjTranspose, s3Combo_mul, s3Combo_smul, s3Combo_add]
    congr 1; funext k; exact heq k
  rw [← hmat]
  exact ((((Matrix.posSemidef_self_mul_conjTranspose _).smul hc1).add
    ((Matrix.posSemidef_self_mul_conjTranspose _).smul hc2)).add
    ((Matrix.posSemidef_self_mul_conjTranspose _).smul hc3)).add
    ((Matrix.posSemidef_self_mul_conjTranspose _).smul hc4)

def sVecJ : Fin 6 → ℝ := vec6 5 (-3) 0 0 0 0
/-- Rational `S₃` coefficients `(2331/2173, 11573/4346, -3000/2173)` of the one-copy certificate `Q₈`
from Faisal, `arXiv:2611.34921v2`, Section VI (decomposed below into explicit 4-term `ℂ[S₃]`
Sums of Squares and `3 × 3` rational `LDLᵀ` outer products for direct Lean kernel verification). -/
noncomputable def sVecQ : Fin 6 → ℝ :=
  vec6 0 (2331 / 2173) (11573 / 4346) 0 (-3000 / 2173) (-3000 / 2173)
noncomputable def sVecSub : Fin 6 → ℝ := fun k => sVecJ k - sVecQ k
noncomputable def sVecAdd : Fin 6 → ℝ := fun k => sVecJ k + sVecQ k

lemma s3Combo_sub_posSemidef : (s3Combo sVecSub).PosSemidef := by
  refine s3_four_term_sos_posSemidef sVecSub
    (vec6 (1 / 6) (1 / 6) (1 / 6) (1 / 6) (1 / 6) (1 / 6))
    (vec6 (1 / 6) (-1 / 6) (-1 / 6) (-1 / 6) (1 / 6) (1 / 6))
    (vec6 (15730 / 6519) (-23827 / 13038) (-2723 / 6519) (29273 / 13038) (-7865 / 6519) (-7865 / 6519))
    (vec6 (2 / 3) 0 0 0 (-1 / 3) (-1 / 3))
    (4457 / 4346) (63003 / 4346) (2173 / 15730) (5050671 / 136725160)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro k
  fin_cases k <;>
    (dsimp only [s3MulVec, sVecSub, sVecJ, sVecQ]
     simp only [Fin.isValue, vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five]
     norm_num)

lemma s3Combo_add_posSemidef : (s3Combo sVecAdd).PosSemidef := by
  refine s3_four_term_sos_posSemidef sVecAdd
    (vec6 (1 / 6) (1 / 6) (1 / 6) (1 / 6) (1 / 6) (1 / 6))
    (vec6 (1 / 6) (-1 / 6) (-1 / 6) (-1 / 6) (1 / 6) (1 / 6))
    (vec6 (27730 / 6519) (-28325 / 13038) (15761 / 6519) (-3197 / 13038) (-13865 / 6519) (-13865 / 6519))
    (vec6 (2 / 3) 0 0 0 (-1 / 3) (-1 / 3))
    (12927 / 4346) (6533 / 4346) (2173 / 27730) (467925747 / 241029160)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro k
  fin_cases k <;>
    (dsimp only [s3MulVec, sVecAdd, sVecJ, sVecQ]
     simp only [Fin.isValue, vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five]
     norm_num)

/-! ### Output Swap, Partial Isometries `T0, T1, T2`, and `H_1` Subspace Algebra -/

def eOut : Equiv.Perm W2 := mkInvol (fun z => (z.2, z.1)) (fun ⟨_, _⟩ => rfl)
def F_out : Operator W2 := permOp eOut

lemma F_out_apply (z w : W2) : F_out z w = if (z.2, z.1) = w then 1 else 0 := by
  simp [F_out, eOut, mkInvol, permOp_apply]

lemma F_out_conjTranspose : F_outᴴ = F_out := permOp_conjTranspose eOut
lemma F_out_mul_self : F_out * F_out = 1 :=
  (permOp_mul eOut eOut).trans
    ((congrArg permOp (Equiv.ext (fun ⟨_, _⟩ => rfl))).trans permOp_refl)

noncomputable def Pip : Operator W2 := (1 / 2 : ℂ) • (1 + F_out)
noncomputable def Pim : Operator W2 := (1 / 2 : ℂ) • (1 - F_out)

lemma Pip_conjTranspose : Pipᴴ = Pip := by
  simp [Pip, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, F_out_conjTranspose]

lemma Pim_conjTranspose : Pimᴴ = Pim := by
  simp [Pim, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, F_out_conjTranspose]

lemma Pip_mul_self : Pip * Pip = Pip := by
  dsimp [Pip]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, F_out_mul_self]
  ext x y; simp; ring

lemma Pim_mul_self : Pim * Pim = Pim := by
  dsimp [Pim]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, F_out_mul_self]
  ext x y; simp; ring

lemma Pip_mul_Pim : Pip * Pim = 0 := by
  dsimp [Pip, Pim]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, F_out_mul_self]
  ext x y; simp; ring

lemma Pim_mul_Pip : Pim * Pip = 0 := by
  dsimp [Pip, Pim]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, F_out_mul_self]
  ext x y; simp; ring

lemma F_out_mul_Pip : F_out * Pip = Pip := by
  dsimp [Pip]
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, F_out_mul_self]
  ext x y; simp; ring

lemma F_out_mul_Pim : F_out * Pim = -Pim := by
  dsimp [Pim]
  simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, F_out_mul_self]
  ext x y; simp; ring

def partialIso (c : W4 → Prop) [DecidablePred c] (f : W4 → W2) : Matrix W4 W2 ℂ :=
  Matrix.of fun p z => if c p ∧ f p = z then 1 else 0

lemma partialIso_mul_conjTranspose (c1 c2 : W4 → Prop) [DecidablePred c1] [DecidablePred c2]
    (f1 f2 : W4 → W2) :
    partialIso c1 f1 * (partialIso c2 f2)ᴴ =
      Matrix.of fun p q => if c1 p ∧ c2 q ∧ f1 p = f2 q then 1 else 0 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.of_apply]
  have h : ∀ z : W2, partialIso c1 f1 p z * (partialIso c2 f2)ᴴ z q =
      if z = f1 p then (if c1 p ∧ c2 q ∧ f1 p = f2 q then 1 else 0) else 0 := by
    intro z
    simp only [partialIso, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hz : z = f1 p
    · subst hz
      by_cases h1 : c1 p <;> by_cases h2 : c2 q <;> by_cases hf : f1 p = f2 q <;>
        simp [h1, h2, hf, eq_comm]
    · have hne : f1 p ≠ z := Ne.symm hz
      simp [hz, hne]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma partialIso_mul_Fout (c : W4 → Prop) [DecidablePred c] (f : W4 → W2) :
    partialIso c f * F_out = partialIso c (fun p => ((f p).2, (f p).1)) := by
  ext p z
  have h1 := mul_permOp_right (partialIso c f) eOut p z
  change (partialIso c f * F_out) p z = partialIso c f p (eOut.symm z) at h1
  rw [h1]
  have hiff : (f p = (z.2, z.1)) ↔ (((f p).2, (f p).1) = z) := by
    rcases f p with ⟨u, v⟩; rcases z with ⟨z1, z2⟩; simp [Prod.ext_iff, and_comm]
  simp [partialIso, eOut, mkInvol, hiff]

def T0 : Matrix W4 W2 ℂ := partialIso (fun p => p.1.1 = p.1.2) (fun p => p.2)
def T1 : Matrix W4 W2 ℂ := F13 * T0
def T2 : Matrix W4 W2 ℂ := F14 * T0
def T_op : Fin 3 → Matrix W4 W2 ℂ := vec3 T0 T1 T2

lemma T1_eq_partialIso :
    T1 = partialIso (fun p => p.2.1 = p.1.2) (fun p => (p.1.1, p.2.2)) := by
  ext p z; exact permOp_mul_left e13 T0 p z

lemma T2_eq_partialIso :
    T2 = partialIso (fun p => p.2.2 = p.1.2) (fun p => (p.2.1, p.1.1)) := by
  ext p z; exact permOp_mul_left e14 T0 p z

lemma F34_mul_T0 : F34 * T0 = T0 * F_out := by
  dsimp [T0]; rw [partialIso_mul_Fout]
  ext p z; exact permOp_mul_left e34 _ p z

lemma F13_mul_T0 : F13 * T0 = T1 := rfl
lemma F14_mul_T0 : F14 * T0 = T2 := rfl

lemma F13_mul_T1 : F13 * T1 = T0 := by
  rw [T1, ← Matrix.mul_assoc, F13_mul_F13, Matrix.one_mul]

lemma F14_mul_T2 : F14 * T2 = T0 := by
  rw [T2, ← Matrix.mul_assoc, F14_mul_F14, Matrix.one_mul]

lemma F13_mul_T2 : F13 * T2 = T2 * F_out := by
  rw [T2, ← Matrix.mul_assoc, F13_mul_F14, ← F14_mul_F34, Matrix.mul_assoc, F34_mul_T0,
    ← Matrix.mul_assoc]

lemma F14_mul_T1 : F14 * T1 = T1 * F_out := by
  rw [T1, ← Matrix.mul_assoc, F14_mul_F13, ← F13_mul_F34, Matrix.mul_assoc, F34_mul_T0,
    ← Matrix.mul_assoc]

lemma F34_mul_T1 : F34 * T1 = T2 * F_out := by
  rw [T1, ← Matrix.mul_assoc, F34_mul_F13, ← F14_mul_F34, Matrix.mul_assoc, F34_mul_T0,
    ← Matrix.mul_assoc, ← T2]

lemma F34_mul_T2 : F34 * T2 = T1 * F_out := by
  rw [T2, ← Matrix.mul_assoc, F34_mul_F14, ← F13_mul_F34, Matrix.mul_assoc, F34_mul_T0,
    ← Matrix.mul_assoc, ← T1]

lemma Cp_mul_T0 : Cp * T0 = T2 * F_out := by rw [← F13_mul_F14, Matrix.mul_assoc, ← T2, F13_mul_T2]
lemma Cp_mul_T1 : Cp * T1 = T0 * F_out := by
  rw [← F13_mul_F14, Matrix.mul_assoc, F14_mul_T1, ← Matrix.mul_assoc, F13_mul_T1]
lemma Cp_mul_T2 : Cp * T2 = T1 := by rw [← F13_mul_F14, Matrix.mul_assoc, F14_mul_T2, ← T1]

lemma Cm_mul_T0 : Cm * T0 = T1 * F_out := by rw [← F14_mul_F13, Matrix.mul_assoc, ← T1, F14_mul_T1]
lemma Cm_mul_T1 : Cm * T1 = T2 := by rw [← F14_mul_F13, Matrix.mul_assoc, F13_mul_T1, ← T2]
lemma Cm_mul_T2 : Cm * T2 = T0 * F_out := by
  rw [← F14_mul_F13, Matrix.mul_assoc, F13_mul_T2, ← Matrix.mul_assoc, F14_mul_T2]

lemma T0_conjTranspose_mul_T0 : T0ᴴ * T0 = (8 : ℂ) • (1 : Operator W2) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst y
    have h1 : ∀ ab : W2,
        (∑ z : W2, T0ᴴ x (ab, z) * T0 (ab, z) x) =
        if ab.1 = ab.2 then 1 else 0 := by
      intro ab
      rw [Finset.sum_eq_single x]
      · by_cases hab : ab.1 = ab.2 <;> simp [T0, partialIso, hab]
      · intro z _ hzx; simp [T0, partialIso, hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    simp
  · rw [Finset.sum_eq_zero]
    · simp [hxy]
    · intro ab _
      rw [Finset.sum_eq_zero]
      intro z _
      simp only [T0, partialIso, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hzx : z = x
      · subst z; simp [hxy]
      · simp [hzx]

lemma T0_conjTranspose_mul_T1 : T0ᴴ * T1 = (1 : Operator W2) := by
  ext x y
  rw [T1_eq_partialIso, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst y
    rw [Finset.sum_eq_single (x.1, x.1)]
    · rw [Finset.sum_eq_single x]
      · simp [T0, partialIso]
      · intro z _ hzx; simp [T0, partialIso, hzx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro ab _ hab
      rw [Finset.sum_eq_zero]
      intro z _
      simp only [T0, partialIso, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h1 : ab.1 = ab.2 ∧ z = x
      · rcases h1 with ⟨ha, hzx⟩
        subst z
        have hne : ¬ (x.1 = ab.2 ∧ (ab.1, x.2) = x) := by
          rintro ⟨hx1, _⟩; exact hab (Prod.ext (ha.trans hx1.symm) hx1.symm)
        simp only [hne, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · simp [hxy]
    · intro ab _
      rw [Finset.sum_eq_zero]
      intro z _
      simp only [T0, partialIso, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h1 : ab.1 = ab.2 ∧ z = x
      · rcases h1 with ⟨ha, hzx⟩
        subst z
        have hne : ¬ (x.1 = ab.2 ∧ (ab.1, x.2) = y) := by
          rintro ⟨hx1, hy⟩
          have hab1 : ab.1 = x.1 := ha.trans hx1.symm
          rw [hab1, Prod.mk.eta] at hy
          exact hxy hy
        simp only [hne, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, star_zero, zero_mul]

lemma T0_conjTranspose_mul_T2 : T0ᴴ * T2 = (1 : Operator W2) := by
  have hT0F : T0ᴴ * F34 = F_out * T0ᴴ := by
    rw [← F34_conjTranspose, ← Matrix.conjTranspose_mul, F34_mul_T0,
      Matrix.conjTranspose_mul, F_out_conjTranspose]
  have h : T0ᴴ * T2 = F_out * (T0ᴴ * T1) * F_out := by
    calc T0ᴴ * T2
        = T0ᴴ * ((T2 * F_out) * F_out) := by
          rw [Matrix.mul_assoc T2 F_out F_out, F_out_mul_self, Matrix.mul_one]
      _ = T0ᴴ * ((F34 * T1) * F_out) := by rw [F34_mul_T1]
      _ = ((T0ᴴ * F34) * T1) * F_out := by simp only [Matrix.mul_assoc]
      _ = F_out * (T0ᴴ * T1) * F_out := by rw [hT0F]; simp only [Matrix.mul_assoc]
  rw [h, T0_conjTranspose_mul_T1, Matrix.mul_one, F_out_mul_self]

lemma T1_conjTranspose_mul_T0 : T1ᴴ * T0 = 1 := by
  rw [← Matrix.conjTranspose_one, ← T0_conjTranspose_mul_T1, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

lemma T2_conjTranspose_mul_T0 : T2ᴴ * T0 = 1 := by
  rw [← Matrix.conjTranspose_one, ← T0_conjTranspose_mul_T2, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

lemma T1_conjTranspose_mul_T1 : T1ᴴ * T1 = (8 : ℂ) • 1 := by
  rw [T1, Matrix.conjTranspose_mul, F13_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc F13 F13 T0, F13_mul_F13, Matrix.one_mul, T0_conjTranspose_mul_T0]

lemma T2_conjTranspose_mul_T2 : T2ᴴ * T2 = (8 : ℂ) • 1 := by
  rw [T2, Matrix.conjTranspose_mul, F14_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc F14 F14 T0, F14_mul_F14, Matrix.one_mul, T0_conjTranspose_mul_T0]

lemma T1_conjTranspose_mul_T2 : T1ᴴ * T2 = F_out := by
  rw [T1, Matrix.conjTranspose_mul, F13_conjTranspose, Matrix.mul_assoc, F13_mul_T2,
    ← Matrix.mul_assoc, T0_conjTranspose_mul_T2, Matrix.one_mul]

lemma T2_conjTranspose_mul_T1 : T2ᴴ * T1 = F_out := by
  rw [← F_out_conjTranspose, ← T1_conjTranspose_mul_T2, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

def GPos : Matrix (Fin 3) (Fin 3) ℝ := mat3 8 1 1 1 8 1 1 1 8
def GNeg : Matrix (Fin 3) (Fin 3) ℝ := mat3 8 1 1 1 8 (-1) 1 (-1) 8
noncomputable def GPosInv : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3 (9 / 70) (-1 / 70) (-1 / 70) (-1 / 70) (9 / 70) (-1 / 70) (-1 / 70) (-1 / 70) (9 / 70)
noncomputable def GNegInv : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3 (7 / 54) (-1 / 54) (-1 / 54) (-1 / 54) (7 / 54) (1 / 54) (-1 / 54) (1 / 54) (7 / 54)

lemma Top_gram_Pip (i j : Fin 3) :
    (T_op i)ᴴ * T_op j * Pip = ((GPos i j : ℝ) : ℂ) • Pip := by
  fin_cases i <;> fin_cases j <;>
    simp [T_op, GPos, T0_conjTranspose_mul_T0, T0_conjTranspose_mul_T1, T0_conjTranspose_mul_T2,
      T1_conjTranspose_mul_T0, T1_conjTranspose_mul_T1, T1_conjTranspose_mul_T2,
      T2_conjTranspose_mul_T0, T2_conjTranspose_mul_T1, T2_conjTranspose_mul_T2,
      F_out_mul_Pip]

lemma Top_gram_Pim (i j : Fin 3) :
    (T_op i)ᴴ * T_op j * Pim = ((GNeg i j : ℝ) : ℂ) • Pim := by
  fin_cases i <;> fin_cases j <;>
    simp [T_op, GNeg, T0_conjTranspose_mul_T0, T0_conjTranspose_mul_T1, T0_conjTranspose_mul_T2,
      T1_conjTranspose_mul_T0, T1_conjTranspose_mul_T1, T1_conjTranspose_mul_T2,
      T2_conjTranspose_mul_T0, T2_conjTranspose_mul_T1, T2_conjTranspose_mul_T2,
      F_out_mul_Pim]

lemma Pip_Top_gram_Pim (i j : Fin 3) :
    Pip * ((T_op i)ᴴ * T_op j * Pim) = 0 := by
  rw [Top_gram_Pim, Matrix.mul_smul, Pip_mul_Pim, smul_zero]

lemma Pim_Top_gram_Pip (i j : Fin 3) :
    Pim * ((T_op i)ᴴ * T_op j * Pip) = 0 := by
  rw [Top_gram_Pip, Matrix.mul_smul, Pim_mul_Pip, smul_zero]

noncomputable def h1Combo (wp wm : Matrix (Fin 3) (Fin 3) ℝ) : Operator W4 :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((wp i j : ℝ) : ℂ) • (T_op i * Pip * (T_op j)ᴴ) +
     ((wm i j : ℝ) : ℂ) • (T_op i * Pim * (T_op j)ᴴ))

lemma h1Combo_add (wp1 wm1 wp2 wm2 : Matrix (Fin 3) (Fin 3) ℝ) :
    h1Combo wp1 wm1 + h1Combo wp2 wm2 = h1Combo (wp1 + wp2) (wm1 + wm2) := by
  ext p q; simp [h1Combo, Fin.sum_univ_three]; ring

lemma h1Combo_sub (wp1 wm1 wp2 wm2 : Matrix (Fin 3) (Fin 3) ℝ) :
    h1Combo wp1 wm1 - h1Combo wp2 wm2 = h1Combo (wp1 - wp2) (wm1 - wm2) := by
  ext p q; simp [h1Combo, Fin.sum_univ_three]; ring

lemma h1Combo_neg (wp wm : Matrix (Fin 3) (Fin 3) ℝ) :
    -h1Combo wp wm = h1Combo (-wp) (-wm) := by
  ext p q; simp [h1Combo, Fin.sum_univ_three]; ring

lemma h1Combo_conjTranspose (wp wm : Matrix (Fin 3) (Fin 3) ℝ) :
    (h1Combo wp wm)ᴴ = h1Combo wpᵀ wmᵀ := by
  ext p q
  simp only [h1Combo, Fin.sum_univ_three, Matrix.conjTranspose_add, conjTranspose_ofReal_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Pip_conjTranspose, Pim_conjTranspose, Matrix.mul_assoc,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma h1Term_Pip_mul_Pip (i k l j : Fin 3) :
    (T_op i * Pip * (T_op k)ᴴ) * (T_op l * Pip * (T_op j)ᴴ) =
      ((GPos k l : ℝ) : ℂ) • (T_op i * Pip * (T_op j)ᴴ) := by
  have h1 : (T_op i * Pip * (T_op k)ᴴ) * (T_op l * Pip * (T_op j)ᴴ) =
      T_op i * (Pip * ((T_op k)ᴴ * T_op l * Pip)) * (T_op j)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, Top_gram_Pip]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Pip_mul_self]

private lemma h1Term_Pim_mul_Pim (i k l j : Fin 3) :
    (T_op i * Pim * (T_op k)ᴴ) * (T_op l * Pim * (T_op j)ᴴ) =
      ((GNeg k l : ℝ) : ℂ) • (T_op i * Pim * (T_op j)ᴴ) := by
  have h1 : (T_op i * Pim * (T_op k)ᴴ) * (T_op l * Pim * (T_op j)ᴴ) =
      T_op i * (Pim * ((T_op k)ᴴ * T_op l * Pim)) * (T_op j)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, Top_gram_Pim]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Pim_mul_self]

private lemma h1Term_Pip_mul_Pim (i k l j : Fin 3) :
    (T_op i * Pip * (T_op k)ᴴ) * (T_op l * Pim * (T_op j)ᴴ) = 0 := by
  have h1 : (T_op i * Pip * (T_op k)ᴴ) * (T_op l * Pim * (T_op j)ᴴ) =
      T_op i * (Pip * ((T_op k)ᴴ * T_op l * Pim)) * (T_op j)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, Pip_Top_gram_Pim, Matrix.mul_zero, Matrix.zero_mul]

private lemma h1Term_Pim_mul_Pip (i k l j : Fin 3) :
    (T_op i * Pim * (T_op k)ᴴ) * (T_op l * Pip * (T_op j)ᴴ) = 0 := by
  have h1 : (T_op i * Pim * (T_op k)ᴴ) * (T_op l * Pip * (T_op j)ᴴ) =
      T_op i * (Pim * ((T_op k)ᴴ * T_op l * Pip)) * (T_op j)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, Pim_Top_gram_Pip, Matrix.mul_zero, Matrix.zero_mul]

lemma h1Combo_mul (wp1 wm1 wp2 wm2 : Matrix (Fin 3) (Fin 3) ℝ) :
    h1Combo wp1 wm1 * h1Combo wp2 wm2 =
      h1Combo (wp1 * GPos * wp2) (wm1 * GNeg * wm2) := by
  let Bp : Fin 3 → Fin 3 → Operator W4 := fun i j => T_op i * Pip * (T_op j)ᴴ
  let Bm : Fin 3 → Fin 3 → Operator W4 := fun i j => T_op i * Pim * (T_op j)ᴴ
  have hpp : ∀ i k l j, Bp i k * Bp l j = ((GPos k l : ℝ) : ℂ) • Bp i j := h1Term_Pip_mul_Pip
  have hmm : ∀ i k l j, Bm i k * Bm l j = ((GNeg k l : ℝ) : ℂ) • Bm i j := h1Term_Pim_mul_Pim
  have hpm : ∀ i k l j, Bp i k * Bm l j = 0 := h1Term_Pip_mul_Pim
  have hmp : ∀ i k l j, Bm i k * Bp l j = 0 := h1Term_Pim_mul_Pip
  change (∑ i, ∑ k, (((wp1 i k : ℝ) : ℂ) • Bp i k + ((wm1 i k : ℝ) : ℂ) • Bm i k)) *
         (∑ l, ∑ j, (((wp2 l j : ℝ) : ℂ) • Bp l j + ((wm2 l j : ℝ) : ℂ) • Bm l j)) =
         ∑ i, ∑ j, (((((wp1 * GPos * wp2) i j : ℝ) : ℂ) • Bp i j) +
                    ((((wm1 * GNeg * wm2) i j : ℝ) : ℂ) • Bm i j))
  have hexp_p : ∀ i j : Fin 3,
      ((wp1 * GPos * wp2) i j : ℂ) =
        ∑ k : Fin 3, ∑ l : Fin 3, (wp1 i k : ℂ) * (GPos k l : ℂ) * (wp2 l j : ℂ) := by
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    push_cast; ring
  have hexp_m : ∀ i j : Fin 3,
      ((wm1 * GNeg * wm2) i j : ℂ) =
        ∑ k : Fin 3, ∑ l : Fin 3, (wm1 i k : ℂ) * (GNeg k l : ℂ) * (wm2 l j : ℂ) := by
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    push_cast; ring
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpp, hmm, hpm, hmp,
    smul_zero, add_zero, zero_add, hexp_p, hexp_m]
  ext p q
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

def rhoEps (s : Fin 6 → ℝ) (eps : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3
    (s 0 + eps * s 3) (s 1 + eps * s 4) (s 2 + eps * s 5)
    (s 1 + eps * s 5) (s 0 + eps * s 2) (eps * s 3 + s 4)
    (s 2 + eps * s 4) (eps * s 3 + s 5) (s 0 + eps * s 1)

lemma s3Basis_mul_Top_Pip (k : Fin 6) (j : Fin 3) :
    s3Basis k * (T_op j * Pip) =
      ∑ i : Fin 3, ((rhoEps (fun l => if l = k then 1 else 0) 1 i j : ℝ) : ℂ) • (T_op i * Pip) := by
  rw [← Matrix.mul_assoc]
  fin_cases k <;> fin_cases j <;>
    simp [s3Basis, T_op, rhoEps, Fin.sum_univ_three,
      F13_mul_T0, F13_mul_T1, F13_mul_T2, F14_mul_T0, F14_mul_T1, F14_mul_T2,
      F34_mul_T0, F34_mul_T1, F34_mul_T2, Cp_mul_T0, Cp_mul_T1, Cp_mul_T2,
      Cm_mul_T0, Cm_mul_T1, Cm_mul_T2, Matrix.mul_assoc, F_out_mul_Pip]

lemma s3Basis_mul_Top_Pim (k : Fin 6) (j : Fin 3) :
    s3Basis k * (T_op j * Pim) =
      ∑ i : Fin 3, ((rhoEps (fun l => if l = k then 1 else 0) (-1) i j : ℝ) : ℂ) • (T_op i * Pim) := by
  rw [← Matrix.mul_assoc]
  fin_cases k <;> fin_cases j <;>
    simp [s3Basis, T_op, rhoEps, Fin.sum_univ_three,
      F13_mul_T0, F13_mul_T1, F13_mul_T2, F14_mul_T0, F14_mul_T1, F14_mul_T2,
      F34_mul_T0, F34_mul_T1, F34_mul_T2, Cp_mul_T0, Cp_mul_T1, Cp_mul_T2,
      Cm_mul_T0, Cm_mul_T1, Cm_mul_T2, Matrix.mul_assoc, F_out_mul_Pim]

lemma s3Combo_mul_h1Combo (s : Fin 6 → ℝ) (wp wm : Matrix (Fin 3) (Fin 3) ℝ) :
    s3Combo s * h1Combo wp wm = h1Combo (rhoEps s 1 * wp) (rhoEps s (-1) * wm) := by
  let Bp : Fin 3 → Fin 3 → Operator W4 := fun i j => T_op i * Pip * (T_op j)ᴴ
  let Bm : Fin 3 → Fin 3 → Operator W4 := fun i j => T_op i * Pim * (T_op j)ᴴ
  have hp : ∀ (k : Fin 6) (m n : Fin 3),
      s3Basis k * Bp m n =
        ∑ i : Fin 3, ((rhoEps (fun l => if l = k then 1 else 0) 1 i m : ℝ) : ℂ) • Bp i n := by
    intro k m n
    dsimp [Bp]
    rw [← Matrix.mul_assoc (s3Basis k), s3Basis_mul_Top_Pip]
    simp [Fin.sum_univ_three, Matrix.add_mul, Matrix.smul_mul]
  have hm : ∀ (k : Fin 6) (m n : Fin 3),
      s3Basis k * Bm m n =
        ∑ i : Fin 3, ((rhoEps (fun l => if l = k then 1 else 0) (-1) i m : ℝ) : ℂ) • Bm i n := by
    intro k m n
    dsimp [Bm]
    rw [← Matrix.mul_assoc (s3Basis k), s3Basis_mul_Top_Pim]
    simp [Fin.sum_univ_three, Matrix.add_mul, Matrix.smul_mul]
  change (∑ k : Fin 6, ((s k : ℝ) : ℂ) • s3Basis k) *
         (∑ m : Fin 3, ∑ n : Fin 3, (((wp m n : ℝ) : ℂ) • Bp m n + ((wm m n : ℝ) : ℂ) • Bm m n)) =
         ∑ i : Fin 3, ∑ n : Fin 3,
           (((((rhoEps s 1 * wp) i n : ℝ) : ℂ) • Bp i n) +
            ((((rhoEps s (-1) * wm) i n : ℝ) : ℂ) • Bm i n))
  have hexp_p : ∀ i n : Fin 3,
      (((rhoEps s 1 * wp) i n : ℝ) : ℂ) =
        ∑ k : Fin 6, ∑ m : Fin 3,
          (s k : ℂ) * (rhoEps (fun l => if l = k then 1 else 0) 1 i m : ℂ) * (wp m n : ℂ) := by
    intro i n
    simp only [Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_three]
    fin_cases i <;> fin_cases n <;>
      (simp only [rhoEps, mat3_apply, vec3, Fin.isValue, ↓reduceIte, Fin.reduceEq]
       push_cast; ring)
  have hexp_m : ∀ i n : Fin 3,
      (((rhoEps s (-1) * wm) i n : ℝ) : ℂ) =
        ∑ k : Fin 6, ∑ m : Fin 3,
          (s k : ℂ) * (rhoEps (fun l => if l = k then 1 else 0) (-1) i m : ℂ) * (wm m n : ℂ) := by
    intro i n
    simp only [Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_three]
    fin_cases i <;> fin_cases n <;>
      (simp only [rhoEps, mat3_apply, vec3, Fin.isValue, ↓reduceIte, Fin.reduceEq]
       push_cast; ring)
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hp, hm, hexp_p, hexp_m]
  ext p q
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable def PiH1 : Operator W4 := h1Combo GPosInv GNegInv

lemma PiH1_conjTranspose : PiH1ᴴ = PiH1 := by
  rw [PiH1, h1Combo_conjTranspose]
  congr 1
  · ext i j; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> (dsimp only [GPosInv, mat3, vec3]; try norm_num)
  · ext i j; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> (dsimp only [GNegInv, mat3, vec3]; try norm_num)

lemma PiH1_mul_self : PiH1 * PiH1 = PiH1 := by
  rw [PiH1, h1Combo_mul]
  congr 1
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (simp only [GPosInv, GPos, mat3_apply, vec3, Fin.isValue, Fin.reduceEq, ↓reduceIte]; try norm_num)
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (simp only [GNegInv, GNeg, mat3_apply, vec3, Fin.isValue, Fin.reduceEq, ↓reduceIte]; try norm_num)

private lemma proj_perp_s3_decomp (s : Fin 6 → ℝ) (hs : s 4 = s 5) :
    (1 - PiH1) * s3Combo s * (1 - PiH1)ᴴ =
      s3Combo s + h1Combo (-(rhoEps s 1 * GPosInv)) (-(rhoEps s (-1) * GNegInv)) := by
  have hs_h : (s3Combo s)ᴴ = s3Combo s := by
    rw [s3Combo_conjTranspose]; congr 1; funext k; fin_cases k <;> simp [hs]
  have h1 : s3Combo s * PiH1 = h1Combo (rhoEps s 1 * GPosInv) (rhoEps s (-1) * GNegInv) :=
    s3Combo_mul_h1Combo s GPosInv GNegInv
  have hsym_p : (rhoEps s 1 * GPosInv)ᵀ = rhoEps s 1 * GPosInv := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> (simp [rhoEps, GPosInv, mat3, vec3, hs]; try ring)
  have hsym_m : (rhoEps s (-1) * GNegInv)ᵀ = rhoEps s (-1) * GNegInv := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> (simp [rhoEps, GNegInv, mat3, vec3, hs]; try ring)
  have h2 : PiH1 * s3Combo s = s3Combo s * PiH1 := by
    calc PiH1 * s3Combo s
        = (s3Combo s * PiH1)ᴴ := by
          rw [Matrix.conjTranspose_mul, PiH1_conjTranspose, hs_h]
      _ = s3Combo s * PiH1 := by
          rw [h1, h1Combo_conjTranspose, hsym_p, hsym_m]
  have h3 : (s3Combo s * PiH1) * PiH1 = s3Combo s * PiH1 := by
    rw [Matrix.mul_assoc, PiH1_mul_self]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, PiH1_conjTranspose]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h2, h3]
  rw [h1, ← h1Combo_neg]
  ext p q; simp; ring

private lemma h1Vec_outer_posSemidef (v : Fin 3 → ℝ) (P : Operator W2)
    (hPh : Pᴴ = P) (hP2 : P * P = P) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      ((v i * v j : ℝ) : ℂ) • (T_op i * P * (T_op j)ᴴ)).PosSemidef := by
  let L : Matrix W4 W2 ℂ := (∑ i : Fin 3, ((v i : ℝ) : ℂ) • T_op i) * P
  have hEq : L * Lᴴ =
      ∑ i : Fin 3, ∑ j : Fin 3, ((v i * v j : ℝ) : ℂ) • (T_op i * P * (T_op j)ᴴ) := by
    dsimp only [L]
    rw [Matrix.conjTranspose_mul, hPh]
    simp only [Fin.sum_univ_three, Matrix.conjTranspose_add, conjTranspose_ofReal_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    have hm : ∀ i j : Fin 3, (T_op i * P) * (P * (T_op j)ᴴ) = T_op i * P * (T_op j)ᴴ := by
      intro i j
      calc (T_op i * P) * (P * (T_op j)ᴴ)
          = T_op i * (P * P) * (T_op j)ᴴ := by simp only [Matrix.mul_assoc]
        _ = T_op i * P * (T_op j)ᴴ := by rw [hP2]
    simp only [hm]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [← hEq]
  exact Matrix.posSemidef_self_mul_conjTranspose L

private lemma h1Combo_posSemidef_of_sos3
    (wp wm : Matrix (Fin 3) (Fin 3) ℝ)
    (dp1 dp2 dp3 : ℝ) (vp1 vp2 vp3 : Fin 3 → ℝ)
    (dm1 dm2 dm3 : ℝ) (vm1 vm2 vm3 : Fin 3 → ℝ)
    (hdp1 : 0 ≤ dp1) (hdp2 : 0 ≤ dp2) (hdp3 : 0 ≤ dp3)
    (hdm1 : 0 ≤ dm1) (hdm2 : 0 ≤ dm2) (hdm3 : 0 ≤ dm3)
    (hwp : ∀ i j : Fin 3,
      dp1 * (vp1 i * vp1 j) + dp2 * (vp2 i * vp2 j) + dp3 * (vp3 i * vp3 j) = wp i j)
    (hwm : ∀ i j : Fin 3,
      dm1 * (vm1 i * vm1 j) + dm2 * (vm2 i * vm2 j) + dm3 * (vm3 i * vm3 j) = wm i j) :
    (h1Combo wp wm).PosSemidef := by
  have hp := (((h1Vec_outer_posSemidef vp1 Pip Pip_conjTranspose Pip_mul_self).smul hdp1).add
    ((h1Vec_outer_posSemidef vp2 Pip Pip_conjTranspose Pip_mul_self).smul hdp2)).add
    ((h1Vec_outer_posSemidef vp3 Pip Pip_conjTranspose Pip_mul_self).smul hdp3)
  have hm := (((h1Vec_outer_posSemidef vm1 Pim Pim_conjTranspose Pim_mul_self).smul hdm1).add
    ((h1Vec_outer_posSemidef vm2 Pim Pim_conjTranspose Pim_mul_self).smul hdm2)).add
    ((h1Vec_outer_posSemidef vm3 Pim Pim_conjTranspose Pim_mul_self).smul hdm3)
  have htot := hp.add hm
  have hEq :
      (dp1 • ∑ i : Fin 3, ∑ j : Fin 3, ((vp1 i * vp1 j : ℝ) : ℂ) • (T_op i * Pip * (T_op j)ᴴ) +
       dp2 • ∑ i : Fin 3, ∑ j : Fin 3, ((vp2 i * vp2 j : ℝ) : ℂ) • (T_op i * Pip * (T_op j)ᴴ) +
       dp3 • ∑ i : Fin 3, ∑ j : Fin 3, ((vp3 i * vp3 j : ℝ) : ℂ) • (T_op i * Pip * (T_op j)ᴴ)) +
      (dm1 • ∑ i : Fin 3, ∑ j : Fin 3, ((vm1 i * vm1 j : ℝ) : ℂ) • (T_op i * Pim * (T_op j)ᴴ) +
       dm2 • ∑ i : Fin 3, ∑ j : Fin 3, ((vm2 i * vm2 j : ℝ) : ℂ) • (T_op i * Pim * (T_op j)ᴴ) +
       dm3 • ∑ i : Fin 3, ∑ j : Fin 3, ((vm3 i * vm3 j : ℝ) : ℂ) • (T_op i * Pim * (T_op j)ᴴ)) =
      h1Combo wp wm := by
    ext p q
    simp only [h1Combo, ← hwp, ← hwm, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  rwa [hEq] at htot

/-! ### Explicit `Fin 8` Certificate Operators `(KA8, KB8, Q8)` -/

noncomputable def KA8 : Operator W2 := (5 : ℂ) • 1 - (3 : ℂ) • F_out

lemma KA8_posSemidef : KA8.PosSemidef := by
  have hEq : KA8 = (2 : ℝ) • (1 : Operator W2) + (6 : ℝ) • (Pim * Pimᴴ) := by
    rw [Pim_conjTranspose, Pim_mul_self]
    dsimp [KA8, Pim]
    ext x y; simp [Complex.real_smul]; ring
  rw [hEq]
  exact (Matrix.PosSemidef.one.smul (by norm_num)).add
    ((Matrix.posSemidef_self_mul_conjTranspose Pim).smul (by norm_num))

def KB8 : Operator W2 :=
  1 + (2 : ℂ) • Matrix.vecMulVec (maxEntVec (In := Fin 8)) (star (maxEntVec (In := Fin 8)))

lemma KB8_posSemidef : KB8.PosSemidef := by
  have hEq : KB8 = (1 : Operator W2) +
      (2 : ℝ) • Matrix.vecMulVec (maxEntVec (In := Fin 8)) (star (maxEntVec (In := Fin 8))) := by
    ext x y; simp [KB8, Complex.real_smul]
  rw [hEq]
  exact Matrix.PosSemidef.one.add
    ((Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num))

def wpJ : Matrix (Fin 3) (Fin 3) ℝ := mat3 0 0 0 0 0 0 0 0 4
def wmJ : Matrix (Fin 3) (Fin 3) ℝ := mat3 0 0 0 0 0 0 0 0 16

lemma prodChoiKernel_KA8_KB8_eq :
    prodChoiKernel KA8 KB8 = s3Combo sVecJ + h1Combo wpJ wmJ := by
  have h1 : s3Combo sVecJ + h1Combo wpJ wmJ =
      (5 : ℂ) • (1 : Operator W4) - (3 : ℂ) • F13 +
        (10 : ℂ) • (T2 * T2ᴴ) - (6 : ℂ) • (T2 * F_out * T2ᴴ) := by
    dsimp only [s3Combo, sVecJ, s3Basis, h1Combo, wpJ, wmJ, T_op, Pip, Pim]
    simp only [Fin.sum_univ_six, Fin.sum_univ_three, Fin.isValue, mat3_apply,
      vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five,
      vec3_zero, vec3_one, vec3_two,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h1]
  have hT22 := partialIso_mul_conjTranspose
    (fun p : W4 => p.2.2 = p.1.2) (fun q : W4 => q.2.2 = q.1.2)
    (fun p : W4 => (p.2.1, p.1.1)) (fun q : W4 => (q.2.1, q.1.1))
  rw [← T2_eq_partialIso] at hT22
  have hT2F2 : T2 * F_out * T2ᴴ =
      Matrix.of fun p q : W4 =>
        if p.2.2 = p.1.2 ∧ q.2.2 = q.1.2 ∧ (p.1.1, p.2.1) = (q.2.1, q.1.1) then 1 else 0 := by
    have hTF : T2 * F_out = partialIso (fun p => p.2.2 = p.1.2) (fun p => (p.1.1, p.2.1)) := by
      rw [T2_eq_partialIso, partialIso_mul_Fout]
    rw [hTF, T2_eq_partialIso, partialIso_mul_conjTranspose]
  rw [hT22, hT2F2]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [prodChoiKernel, KA8, KB8, F_out_apply, F13_apply,
    maxEntVec, Matrix.vecMulVec_apply, Pi.star_apply, star_ite_one_zero,
    ite_and_mul_one_zero, Matrix.of_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Prod.mk.injEq]
  have hc1 : (x2 = a2 ∧ y2 = b2 ∧ x1 = y1 ∧ a1 = b1) ↔ (a1 = b1 ∧ x1 = y1) ∧ (a2 = x2 ∧ b2 = y2) :=
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h4, h3⟩, ⟨h1.symm, h2.symm⟩⟩,
     fun ⟨⟨h4, h3⟩, ⟨h1, h2⟩⟩ => ⟨h1.symm, h2.symm, h3, h4⟩⟩
  have hc2 : (x2 = a2 ∧ y2 = b2 ∧ a1 = y1 ∧ x1 = b1) ↔ (x1 = b1 ∧ a1 = y1) ∧ (a2 = x2 ∧ b2 = y2) :=
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h4, h3⟩, ⟨h1.symm, h2.symm⟩⟩,
     fun ⟨⟨h4, h3⟩, ⟨h1, h2⟩⟩ => ⟨h1.symm, h2.symm, h3, h4⟩⟩
  have hc3 : ((x1 = b1 ∧ a2 = b2) ∧ a1 = y1 ∧ x2 = y2) ↔ (x1 = b1 ∧ a1 = y1) ∧ (a2 = b2 ∧ x2 = y2) :=
    ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
     fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
  have hc4 : ((a1 = b1 ∧ a2 = b2) ∧ x1 = y1 ∧ x2 = y2) ↔ (a1 = b1 ∧ x1 = y1) ∧ (a2 = b2 ∧ x2 = y2) :=
    ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩,
     fun ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
  rw [ite_one_zero_congr hc1, ite_one_zero_congr hc2, ite_one_zero_congr hc3, ite_one_zero_congr hc4]
  simp only [← ite_and_mul_one_zero]
  ring

noncomputable def LQ1 : Matrix W4 W2 ℂ :=
  permS * (((5 : ℂ) • T0 - (9 : ℂ) • T1 + (10 : ℂ) • T2) * Pip)
noncomputable def LQ2 : Matrix W4 W2 ℂ :=
  permS * (((5 : ℂ) • T0 + (3 : ℂ) • T1 + (10 : ℂ) • T2) * Pim)
noncomputable def LQ3 : Matrix W4 W2 ℂ :=
  permS * (((-1 / 8 : ℂ) • T0 + (1 : ℂ) • T2) * Pim)

noncomputable def Q8_inT : Operator W4 :=
  (1 / 41 : ℝ) • (LQ1 * LQ1ᴴ) + (1 / 53 : ℝ) • (LQ2 * LQ2ᴴ) + (LQ3 * LQ3ᴴ)

noncomputable def Q8 : Operator W4 := choiInputTranspose Q8_inT

lemma choiInputTranspose_Q8_posSemidef : (choiInputTranspose Q8).PosSemidef := by
  have hinv : choiInputTranspose Q8 = Q8_inT := by ext p q; rfl
  rw [hinv]
  exact (((Matrix.posSemidef_self_mul_conjTranspose LQ1).smul (by norm_num)).add
    ((Matrix.posSemidef_self_mul_conjTranspose LQ2).smul (by norm_num))).add
    (Matrix.posSemidef_self_mul_conjTranspose LQ3)

noncomputable def wpQ : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3 (25 / 41) (-7187 / 34768) (11427 / 34768)
       (-7187 / 34768) (-973 / 4346) (-1770 / 2173)
       (11427 / 34768) (-1770 / 2173) (1962 / 2173)

noncomputable def wmQ : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3 (1653 / 3392) (-21133 / 34768) (59427 / 34768)
       (-21133 / 34768) (973 / 4346) (-1770 / 2173)
       (59427 / 34768) (-1770 / 2173) (-1962 / 2173)

private def inTS (M : Operator W4) : Operator W4 :=
  permS * choiInputTranspose M * permS

private lemma inTS_apply (M : Operator W4) (a1 a2 x1 x2 b1 b2 y1 y2 : Fin 8) :
    inTS M ((a1, a2), (x1, x2)) ((b1, b2), (y1, y2)) =
      M ((b2, b1), (x1, x2)) ((a2, a1), (y1, y2)) := by
  have h1 := mul_permOp_right (permOp eS * choiInputTranspose M) eS ((a1, a2), (x1, x2)) ((b1, b2), (y1, y2))
  have h2 := permOp_mul_left eS (choiInputTranspose M) ((a1, a2), (x1, x2)) (eS.symm ((b1, b2), (y1, y2)))
  exact h1.trans h2

private lemma choiInputTranspose_permS_conj (M : Operator W4) :
    choiInputTranspose (permS * M * permSᴴ) = inTS M := by
  rw [permS_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  rw [inTS_apply]
  dsimp only [choiInputTranspose, permS]
  rw [Matrix.of_apply]
  have h1 := mul_permOp_right (permOp eS * M) eS ((b1, b2), (x1, x2)) ((a1, a2), (y1, y2))
  have h2 := permOp_mul_left eS M ((b1, b2), (x1, x2)) (eS.symm ((a1, a2), (y1, y2)))
  exact h1.trans h2

private lemma inTS_add (A B : Operator W4) : inTS (A + B) = inTS A + inTS B := by
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.add_apply]

private lemma inTS_sub (A B : Operator W4) : inTS (A - B) = inTS A - inTS B := by
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.sub_apply]

private lemma inTS_smul (c : ℂ) (A : Operator W4) : inTS (c • A) = c • inTS A := by
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.smul_apply]

private lemma inTS_T00 : inTS (T0 * T0ᴴ) = T0 * T0ᴴ := by
  simp only [T0, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T01 : inTS (T0 * T1ᴴ) = T1 * T0ᴴ := by
  rw [T1_eq_partialIso]; simp only [T0, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T02 : inTS (T0 * T2ᴴ) = T2 * T0ᴴ := by
  rw [T2_eq_partialIso]; simp only [T0, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T10 : inTS (T1 * T0ᴴ) = T0 * T1ᴴ := by
  rw [T1_eq_partialIso]; simp only [T0, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T11 : inTS (T1 * T1ᴴ) = F13 := by
  rw [T1_eq_partialIso]; simp only [partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, F13_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T12 : inTS (T1 * T2ᴴ) = T2 * T1ᴴ := by
  rw [T1_eq_partialIso, T2_eq_partialIso]; simp only [partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T20 : inTS (T2 * T0ᴴ) = T0 * T2ᴴ := by
  rw [T2_eq_partialIso]; simp only [T0, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T21 : inTS (T2 * T1ᴴ) = T1 * T2ᴴ := by
  rw [T1_eq_partialIso, T2_eq_partialIso]; simp only [partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T22 : inTS (T2 * T2ᴴ) = F14 := by
  rw [T2_eq_partialIso]; simp only [partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  have hF14 : F14 ((a1, a2), (x1, x2)) ((b1, b2), (y1, y2)) =
      if ((x2, a2), (x1, a1)) = ((b1, b2), (y1, y2)) then 1 else 0 := by
    simp [F14, e14, mkInvol, permOp_apply]
  rw [hF14]
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T0F0 : inTS (T0 * F_out * T0ᴴ) = T0 * F_out * T0ᴴ := by
  simp only [T0, partialIso_mul_Fout, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T0F1 : inTS (T0 * F_out * T1ᴴ) = T2 * F_out * T0ᴴ := by
  rw [T1_eq_partialIso, T2_eq_partialIso]
  simp only [T0, partialIso_mul_Fout, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T0F2 : inTS (T0 * F_out * T2ᴴ) = T1 * F_out * T0ᴴ := by
  rw [T1_eq_partialIso, T2_eq_partialIso]
  simp only [T0, partialIso_mul_Fout, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T1F0 : inTS (T1 * F_out * T0ᴴ) = T0 * F_out * T2ᴴ := by
  rw [T1_eq_partialIso, T2_eq_partialIso]
  simp only [T0, partialIso_mul_Fout, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T1F1 : inTS (T1 * F_out * T1ᴴ) = T2 * F_out * T2ᴴ := by
  rw [T1_eq_partialIso, T2_eq_partialIso]
  simp only [partialIso_mul_Fout, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T1F2 : inTS (T1 * F_out * T2ᴴ) = Cm := by
  rw [T1_eq_partialIso, T2_eq_partialIso]
  simp only [partialIso_mul_Fout, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  have hCm : Cm ((a1, a2), (x1, x2)) ((b1, b2), (y1, y2)) =
      if ((x1, a2), (x2, a1)) = ((b1, b2), (y1, y2)) then 1 else 0 := by
    simp [Cm, eCm, e14, e13, Equiv.trans_apply, mkInvol, permOp_apply]
  rw [hCm]
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T2F0 : inTS (T2 * F_out * T0ᴴ) = T0 * F_out * T1ᴴ := by
  rw [T1_eq_partialIso, T2_eq_partialIso]
  simp only [T0, partialIso_mul_Fout, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T2F1 : inTS (T2 * F_out * T1ᴴ) = Cp := by
  rw [T1_eq_partialIso, T2_eq_partialIso]
  simp only [partialIso_mul_Fout, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  have hCp : Cp ((a1, a2), (x1, x2)) ((b1, b2), (y1, y2)) =
      if ((x2, a2), (a1, x1)) = ((b1, b2), (y1, y2)) then 1 else 0 := by
    simp [Cp, eCp, e13, e14, Equiv.trans_apply, mkInvol, permOp_apply]
  rw [hCp]
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma inTS_T2F2 : inTS (T2 * F_out * T2ᴴ) = T1 * F_out * T1ᴴ := by
  rw [T1_eq_partialIso, T2_eq_partialIso]
  simp only [partialIso_mul_Fout, partialIso_mul_conjTranspose]
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  simp only [inTS_apply, Matrix.of_apply, Prod.mk.injEq]
  exact ite_one_zero_congr (by aesop)

private lemma vec3_Pip_outer (c0 c1 c2 : ℝ) :
    (((((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pip) *
     ((((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pip)ᴴ) =
      (((1 / 2) * (c0 * c0) : ℝ) : ℂ) • (T0 * T0ᴴ + T0 * F_out * T0ᴴ) +
      (((1 / 2) * (c0 * c1) : ℝ) : ℂ) • (T0 * T1ᴴ + T0 * F_out * T1ᴴ) +
      (((1 / 2) * (c0 * c2) : ℝ) : ℂ) • (T0 * T2ᴴ + T0 * F_out * T2ᴴ) +
      (((1 / 2) * (c1 * c0) : ℝ) : ℂ) • (T1 * T0ᴴ + T1 * F_out * T0ᴴ) +
      (((1 / 2) * (c1 * c1) : ℝ) : ℂ) • (T1 * T1ᴴ + T1 * F_out * T1ᴴ) +
      (((1 / 2) * (c1 * c2) : ℝ) : ℂ) • (T1 * T2ᴴ + T1 * F_out * T2ᴴ) +
      (((1 / 2) * (c2 * c0) : ℝ) : ℂ) • (T2 * T0ᴴ + T2 * F_out * T0ᴴ) +
      (((1 / 2) * (c2 * c1) : ℝ) : ℂ) • (T2 * T1ᴴ + T2 * F_out * T1ᴴ) +
      (((1 / 2) * (c2 * c2) : ℝ) : ℂ) • (T2 * T2ᴴ + T2 * F_out * T2ᴴ) := by
  have h1 : ((((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pip) *
      ((((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pip)ᴴ =
      (((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pip *
        (((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2)ᴴ := by
    rw [Matrix.conjTranspose_mul, Pip_conjTranspose]
    calc ((((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pip) *
            (Pip * (((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2)ᴴ)
        = (((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * (Pip * Pip) *
            (((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Pip_mul_self]
  rw [h1]; dsimp only [Pip]
  simp only [Matrix.conjTranspose_add, conjTranspose_ofReal_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

private lemma vec3_Pim_outer (c0 c1 c2 : ℝ) :
    (((((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pim) *
     ((((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pim)ᴴ) =
      (((1 / 2) * (c0 * c0) : ℝ) : ℂ) • (T0 * T0ᴴ - T0 * F_out * T0ᴴ) +
      (((1 / 2) * (c0 * c1) : ℝ) : ℂ) • (T0 * T1ᴴ - T0 * F_out * T1ᴴ) +
      (((1 / 2) * (c0 * c2) : ℝ) : ℂ) • (T0 * T2ᴴ - T0 * F_out * T2ᴴ) +
      (((1 / 2) * (c1 * c0) : ℝ) : ℂ) • (T1 * T0ᴴ - T1 * F_out * T0ᴴ) +
      (((1 / 2) * (c1 * c1) : ℝ) : ℂ) • (T1 * T1ᴴ - T1 * F_out * T1ᴴ) +
      (((1 / 2) * (c1 * c2) : ℝ) : ℂ) • (T1 * T2ᴴ - T1 * F_out * T2ᴴ) +
      (((1 / 2) * (c2 * c0) : ℝ) : ℂ) • (T2 * T0ᴴ - T2 * F_out * T0ᴴ) +
      (((1 / 2) * (c2 * c1) : ℝ) : ℂ) • (T2 * T1ᴴ - T2 * F_out * T1ᴴ) +
      (((1 / 2) * (c2 * c2) : ℝ) : ℂ) • (T2 * T2ᴴ - T2 * F_out * T2ᴴ) := by
  have h1 : ((((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pim) *
      ((((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pim)ᴴ =
      (((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pim *
        (((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2)ᴴ := by
    rw [Matrix.conjTranspose_mul, Pim_conjTranspose]
    calc ((((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * Pim) *
            (Pim * (((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2)ᴴ)
        = (((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2) * (Pim * Pim) *
            (((c0 : ℝ) : ℂ) • T0 + ((c1 : ℝ) : ℂ) • T1 + ((c2 : ℝ) : ℂ) • T2)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Pim_mul_self]
  rw [h1]; dsimp only [Pim]
  simp only [Matrix.conjTranspose_add, conjTranspose_ofReal_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma Q8_eq_decomp : Q8 = s3Combo sVecQ + h1Combo wpQ wmQ := by
  have hchoi_add : ∀ A B : Operator W4,
      choiInputTranspose (A + B) = choiInputTranspose A + choiInputTranspose B := by
    intro A B; ext p q; rfl
  have hchoi_smul : ∀ (r : ℝ) (A : Operator W4),
      choiInputTranspose (r • A) = r • choiInputTranspose A := by
    intro r A; ext p q; rfl
  let X1 : Matrix W4 W2 ℂ := (((5 : ℝ) : ℂ) • T0 + ((-9 : ℝ) : ℂ) • T1 + ((10 : ℝ) : ℂ) • T2) * Pip
  let X2 : Matrix W4 W2 ℂ := (((5 : ℝ) : ℂ) • T0 + ((3 : ℝ) : ℂ) • T1 + ((10 : ℝ) : ℂ) • T2) * Pim
  let X3 : Matrix W4 W2 ℂ := (((-1 / 8 : ℝ) : ℂ) • T0 + ((0 : ℝ) : ℂ) • T1 + ((1 : ℝ) : ℂ) • T2) * Pim
  have hLQ1 : LQ1 = permS * X1 := by
    dsimp only [LQ1, X1]
    refine congrArg (fun x : Matrix W4 W2 ℂ => permS * (x * Pip)) ?_
    ext p z; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hLQ2 : LQ2 = permS * X2 := by
    dsimp only [LQ2, X2]
    refine congrArg (fun x : Matrix W4 W2 ℂ => permS * (x * Pim)) ?_
    ext p z; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; try ring
  have hLQ3 : LQ3 = permS * X3 := by
    dsimp only [LQ3, X3]
    refine congrArg (fun x : Matrix W4 W2 ℂ => permS * (x * Pim)) ?_
    ext p z; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hperm_outer : ∀ X : Matrix W4 W2 ℂ, (permS * X) * (permS * X)ᴴ = permS * (X * Xᴴ) * permSᴴ := by
    intro X; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  dsimp [Q8, Q8_inT]
  rw [hchoi_add, hchoi_add, hchoi_smul, hchoi_smul, hLQ1, hLQ2, hLQ3,
    hperm_outer, hperm_outer, hperm_outer,
    choiInputTranspose_permS_conj, choiInputTranspose_permS_conj, choiInputTranspose_permS_conj]
  dsimp only [X1, X2, X3]
  rw [vec3_Pip_outer, vec3_Pim_outer, vec3_Pim_outer]
  simp only [inTS_add, inTS_sub, inTS_smul,
    inTS_T00, inTS_T01, inTS_T02, inTS_T10, inTS_T11, inTS_T12, inTS_T20, inTS_T21, inTS_T22,
    inTS_T0F0, inTS_T0F1, inTS_T0F2, inTS_T1F0, inTS_T1F1, inTS_T1F2,
    inTS_T2F0, inTS_T2F1, inTS_T2F2]
  dsimp only [s3Combo, s3Basis, sVecQ, h1Combo, wpQ, wmQ, T_op, Pip, Pim]
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, Fin.isValue, mat3_apply,
    vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five,
    vec3_zero, vec3_one, vec3_two,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-! ### Exact Rational SOS Positivity of `J8 - Q8` and `J8 + Q8` -/

lemma J8_sub_Q8_posSemidef : (prodChoiKernel KA8 KB8 - Q8).PosSemidef := by
  have hsplit :
      prodChoiKernel KA8 KB8 - Q8 =
        (1 - PiH1) * s3Combo sVecSub * (1 - PiH1)ᴴ +
        h1Combo (wpJ - wpQ + rhoEps sVecSub 1 * GPosInv)
                (wmJ - wmQ + rhoEps sVecSub (-1) * GNegInv) := by
    rw [prodChoiKernel_KA8_KB8_eq, Q8_eq_decomp,
      proj_perp_s3_decomp sVecSub (by simp [sVecSub, sVecJ, sVecQ])]
    have halg : (s3Combo sVecJ + h1Combo wpJ wmJ) - (s3Combo sVecQ + h1Combo wpQ wmQ) =
        s3Combo sVecSub + h1Combo (wpJ - wpQ) (wmJ - wmQ) := by
      have hs : s3Combo sVecSub = s3Combo sVecJ - s3Combo sVecQ := (s3Combo_sub sVecJ sVecQ).symm
      rw [hs, ← h1Combo_sub]; abel
    rw [halg, add_assoc, h1Combo_add]
    congr 2 <;> abel
  rw [hsplit]
  refine (s3Combo_sub_posSemidef.mul_mul_conjTranspose_same (1 - PiH1)).add ?_
  refine h1Combo_posSemidef_of_sos3 _ _
    (27343 / 304220) (3478911147 / 26618519872) 0
    (vec3 1 (-234283 / 109372) (-640693 / 109372)) (vec3 0 1 (-1)) (vec3 0 0 0)
    (140473 / 417216) (11290897159 / 16483382766) 0
    (vec3 1 (-333628 / 421419) (-3037724 / 421419)) (vec3 0 1 (-1)) (vec3 0 0 0)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [wpJ, wpQ, rhoEps, sVecSub, sVecJ, sVecQ, GPosInv]
       simp only [mat3_apply, Fin.isValue, vec3_zero, vec3_one, vec3_two,
         vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five]
       norm_num)
  · intro i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [wmJ, wmQ, rhoEps, sVecSub, sVecJ, sVecQ, GNegInv]
       simp only [mat3_apply, Fin.isValue, vec3_zero, vec3_one, vec3_two,
         vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five]
       norm_num)

lemma J8_add_Q8_posSemidef : (prodChoiKernel KA8 KB8 + Q8).PosSemidef := by
  have hsplit :
      prodChoiKernel KA8 KB8 + Q8 =
        (1 - PiH1) * s3Combo sVecAdd * (1 - PiH1)ᴴ +
        h1Combo (wpJ + wpQ + rhoEps sVecAdd 1 * GPosInv)
                (wmJ + wmQ + rhoEps sVecAdd (-1) * GNegInv) := by
    rw [prodChoiKernel_KA8_KB8_eq, Q8_eq_decomp,
      proj_perp_s3_decomp sVecAdd (by simp [sVecAdd, sVecJ, sVecQ])]
    have halg : (s3Combo sVecJ + h1Combo wpJ wmJ) + (s3Combo sVecQ + h1Combo wpQ wmQ) =
        s3Combo sVecAdd + h1Combo (wpJ + wpQ) (wmJ + wmQ) := by
      have hs : s3Combo sVecAdd = s3Combo sVecJ + s3Combo sVecQ := (s3Combo_add sVecJ sVecQ).symm
      rw [hs, ← h1Combo_add]; abel
    rw [halg, add_assoc, h1Combo_add]
    congr 2 <;> abel
  rw [hsplit]
  refine (s3Combo_add_posSemidef.mul_mul_conjTranspose_same (1 - PiH1)).add ?_
  refine h1Combo_posSemidef_of_sos3 _ _
    (389873 / 304220) (160105135275 / 379542924992) (584108905798 / 160105135275)
    (vec3 1 (-878293 / 1559492) (571157 / 1559492)) (vec3 0 1 (-299808313547 / 160105135275)) (vec3 0 0 1)
    (4020479 / 3754944) (3063371563 / 52419005202) (25288190086 / 3063371563)
    (vec3 1 (-2614988 / 4020479) (8000596 / 4020479)) (vec3 0 1 (23364732665 / 3063371563)) (vec3 0 0 1)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [wpJ, wpQ, rhoEps, sVecAdd, sVecJ, sVecQ, GPosInv]
       simp only [mat3_apply, Fin.isValue, vec3_zero, vec3_one, vec3_two,
         vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five]
       norm_num)
  · intro i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [wmJ, wmQ, rhoEps, sVecAdd, sVecJ, sVecQ, GNegInv]
       simp only [mat3_apply, Fin.isValue, vec3_zero, vec3_one, vec3_two,
         vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five]
       norm_num)

/-! ### Exact `Fin 8` Input Contraction `(T0ᴴ * M * T0)` -/

private lemma diagSum_eq_T0_quad (M : Operator W4) (x y : W2) :
    (∑ a : Fin 8, ∑ b : Fin 8, M ((a, a), x) ((b, b), y)) = (T0ᴴ * M * T0) x y := by
  have hL : ∀ q : W4, (T0ᴴ * M) x q = ∑ a : Fin 8, M ((a, a), x) q := by
    intro q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    trans (∑ a : Fin 8, ∑ z : W2, T0ᴴ x ((a, a), z) * M ((a, a), z) q)
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · intro a' _ ha'; rw [Finset.sum_eq_zero]; intro z _; simp [T0, partialIso, ha'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single x]
      · simp [T0, partialIso]
      · intro z _ hzx; simp [T0, partialIso, hzx]
      · intro h; exact absurd (Finset.mem_univ _) h
  symm
  rw [Matrix.mul_apply]
  simp_rw [hL]
  trans (∑ b : Fin 8, ∑ z : W2, (∑ a : Fin 8, M ((a, a), x) ((b, b), z)) * T0 ((b, b), z) y)
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · intro b' _ hb'; rw [Finset.sum_eq_zero]; intro z _; simp [T0, partialIso, hb'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · trans (∑ b : Fin 8, ∑ a : Fin 8, M ((a, a), x) ((b, b), y))
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single y]
      · simp [T0, partialIso]
      · intro z _ hzy; simp [T0, partialIso, hzy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_comm

private lemma T0_quad_s3_add_h1 (s : Fin 6 → ℝ) (wp wm : Matrix (Fin 3) (Fin 3) ℝ) :
    T0ᴴ * (s3Combo s + h1Combo wp wm) * T0 =
      ((8 * s 0 + s 1 + s 2 +
          (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3,
            GPos 0 i * (wp i j + wm i j) * GPos j 0 : ℝ) : ℂ) • (1 : Operator W2) +
      ((8 * s 3 + s 4 + s 5 +
          (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3,
            GPos 0 i * (wp i j - wm i j) * GPos j 0 : ℝ) : ℂ) • F_out := by
  have hF13 : T0ᴴ * F13 * T0 = 1 := by rw [Matrix.mul_assoc, ← T1, T0_conjTranspose_mul_T1]
  have hF14 : T0ᴴ * F14 * T0 = 1 := by rw [Matrix.mul_assoc, ← T2, T0_conjTranspose_mul_T2]
  have hF34 : T0ᴴ * F34 * T0 = (8 : ℂ) • F_out := by
    rw [Matrix.mul_assoc, F34_mul_T0, ← Matrix.mul_assoc, T0_conjTranspose_mul_T0,
      Matrix.smul_mul, Matrix.one_mul]
  have hCp : T0ᴴ * Cp * T0 = F_out := by
    rw [Matrix.mul_assoc, Cp_mul_T0, ← Matrix.mul_assoc, T0_conjTranspose_mul_T2, Matrix.one_mul]
  have hCm : T0ᴴ * Cm * T0 = F_out := by
    rw [Matrix.mul_assoc, Cm_mul_T0, ← Matrix.mul_assoc, T0_conjTranspose_mul_T1, Matrix.one_mul]
  have hTop0 : ∀ i : Fin 3, T0ᴴ * T_op i = ((GPos 0 i : ℝ) : ℂ) • (1 : Operator W2) := by
    intro i; fin_cases i <;>
      simp [T_op, GPos, T0_conjTranspose_mul_T0, T0_conjTranspose_mul_T1, T0_conjTranspose_mul_T2]
  have hTop0R : ∀ j : Fin 3, (T_op j)ᴴ * T0 = ((GPos j 0 : ℝ) : ℂ) • (1 : Operator W2) := by
    intro j; fin_cases j <;>
      simp [T_op, GPos, T0_conjTranspose_mul_T0, T1_conjTranspose_mul_T0, T2_conjTranspose_mul_T0]
  have hH1_p : ∀ i j : Fin 3,
      T0ᴴ * (T_op i * Pip * (T_op j)ᴴ) * T0 =
        ((GPos 0 i * GPos j 0 : ℝ) : ℂ) • Pip := by
    intro i j
    have ha : T0ᴴ * (T_op i * Pip * (T_op j)ᴴ) * T0 =
        (T0ᴴ * T_op i) * Pip * ((T_op j)ᴴ * T0) := by simp only [Matrix.mul_assoc]
    rw [ha, hTop0 i, hTop0R j]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    push_cast; rw [mul_comm (GPos j 0 : ℂ)]
  have hH1_m : ∀ i j : Fin 3,
      T0ᴴ * (T_op i * Pim * (T_op j)ᴴ) * T0 =
        ((GPos 0 i * GPos j 0 : ℝ) : ℂ) • Pim := by
    intro i j
    have ha : T0ᴴ * (T_op i * Pim * (T_op j)ᴴ) * T0 =
        (T0ᴴ * T_op i) * Pim * ((T_op j)ᴴ * T0) := by simp only [Matrix.mul_assoc]
    rw [ha, hTop0 i, hTop0R j]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    push_cast; rw [mul_comm (GPos j 0 : ℂ)]
  dsimp only [s3Combo, s3Basis, h1Combo]
  simp only [Fin.sum_univ_six, Fin.sum_univ_three, Fin.isValue,
    vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    T0_conjTranspose_mul_T0, hF13, hF14, hF34, hCp, hCm, hH1_p, hH1_m]
  dsimp only [Pip, Pim, GPos]
  ext x y
  simp only [mat3_apply, Fin.isValue, vec3_zero, vec3_one, vec3_two,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma J8_diagSum_eq (x y : W2) :
    (∑ a : Fin 8, ∑ b : Fin 8, (prodChoiKernel KA8 KB8) ((a, a), x) ((b, b), y)) =
      ((47 : ℂ) • (1 : Operator W2) - (6 : ℂ) • F_out) x y := by
  rw [diagSum_eq_T0_quad, prodChoiKernel_KA8_KB8_eq, T0_quad_s3_add_h1]
  have hc1 : (8 * sVecJ 0 + sVecJ 1 + sVecJ 2 +
      (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, GPos 0 i * (wpJ i j + wmJ i j) * GPos j 0 : ℝ) = 47 := by
    simp [sVecJ, wpJ, wmJ, GPos, Fin.sum_univ_three]; norm_num
  have hc2 : (8 * sVecJ 3 + sVecJ 4 + sVecJ 5 +
      (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, GPos 0 i * (wpJ i j - wmJ i j) * GPos j 0 : ℝ) = -6 := by
    simp [sVecJ, wpJ, wmJ, GPos, Fin.sum_univ_three]; norm_num
  rw [hc1, hc2]; simp; ring

lemma Q8_diagSum_eq (x y : W2) :
    (∑ a : Fin 8, ∑ b : Fin 8, Q8 ((a, a), x) ((b, b), y)) =
      ((47 : ℂ) • (1 : Operator W2) - (6 : ℂ) • F_out) x y := by
  rw [diagSum_eq_T0_quad, Q8_eq_decomp, T0_quad_s3_add_h1]
  have hc1 : (8 * sVecQ 0 + sVecQ 1 + sVecQ 2 +
      (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, GPos 0 i * (wpQ i j + wmQ i j) * GPos j 0 : ℝ) = 47 := by
    simp [sVecQ, wpQ, wmQ, GPos, Fin.sum_univ_three]; norm_num
  have hc2 : (8 * sVecQ 3 + sVecQ 4 + sVecQ 5 +
      (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, GPos 0 i * (wpQ i j - wmQ i j) * GPos j 0 : ℝ) = -6 := by
    simp [sVecQ, wpQ, wmQ, GPos, Fin.sum_univ_three]; norm_num
  rw [hc1, hc2]; simp; ring

/-! ### Isometric Output Embedding `Fin 8 → Fin 10` and Final Theorems -/

def emb8to10 (a : Fin 8) : Fin 10 := ⟨a.val, by omega⟩

def E1 : Matrix (Fin 8 × Fin 10) (Fin 8 × Fin 8) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = emb8to10 q.2 then 1 else 0

def E2 : Matrix ((Fin 8 × Fin 8) × (Fin 10 × Fin 10)) W4 ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.1 = emb8to10 q.2.1 ∧ p.2.2 = emb8to10 q.2.2 then 1 else 0

private lemma emb8to10_inj {a b : Fin 8} (h : emb8to10 a = emb8to10 b) : a = b := by
  have hv : (emb8to10 a).val = (emb8to10 b).val := congrArg Fin.val h
  exact Fin.ext hv

private lemma exists_emb8to10_of_lt {x : Fin 10} (hx : x.val < 8) :
    emb8to10 ⟨x.val, hx⟩ = x := Fin.ext rfl

private lemma E1_conj_apply (M : Operator W2) (a b : Fin 8) (x y : Fin 10) :
    (E1 * M * E1ᴴ) (a, x) (b, y) =
      if hx : x.val < 8 then
        if hy : y.val < 8 then M (a, ⟨x.val, hx⟩) (b, ⟨y.val, hy⟩) else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : x.val < 8
  · by_cases hy : y.val < 8
    · simp only [hx, hy, ↓reduceDIte]
      rw [Finset.sum_eq_single (b, ⟨y.val, hy⟩)]
      · simp only [Matrix.mul_apply, E1, Matrix.conjTranspose_apply, Matrix.of_apply,
          exists_emb8to10_of_lt hy, and_self, ↓reduceIte, star_one, mul_one]
        rw [Finset.sum_eq_single (a, ⟨x.val, hx⟩)]
        · simp [exists_emb8to10_of_lt hx]
        · rintro ⟨a', u'⟩ _ hne
          have hcond : ¬ (a = a' ∧ x = emb8to10 u') := by
            rintro ⟨rfl, hxu⟩
            have hu : u' = ⟨x.val, hx⟩ := emb8to10_inj (hxu.symm.trans (exists_emb8to10_of_lt hx))
            exact hne (Prod.ext rfl hu)
          simp [hcond]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rintro ⟨b', v'⟩ _ hne
        have hcond : ¬ (b = b' ∧ y = emb8to10 v') := by
          rintro ⟨rfl, hyv⟩
          have hv : v' = ⟨y.val, hy⟩ := emb8to10_inj (hyv.symm.trans (exists_emb8to10_of_lt hy))
          exact hne (Prod.ext rfl hv)
        simp [E1, hcond]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hx, hy, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      rintro ⟨b', v'⟩ _
      have hne : y ≠ emb8to10 v' := fun h => hy (h ▸ v'.isLt)
      simp [E1, hne]
  · simp only [hx, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    rintro ⟨b', v'⟩ _
    have h0 : (E1 * M) (a, x) (b', v') = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_zero]
      rintro ⟨a', u'⟩ _
      have hne : x ≠ emb8to10 u' := fun h => hx (h ▸ u'.isLt)
      simp [E1, hne]
    rw [h0, zero_mul]

private lemma E2_conj_apply (M : Operator W4) (ab cd : W2) (x y : Fin 10 × Fin 10) :
    (E2 * M * E2ᴴ) (ab, x) (cd, y) =
      if hx : inSub8 x then
        if hy : inSub8 y then
          M (ab, (⟨x.1.val, hx.1⟩, ⟨x.2.val, hx.2⟩))
            (cd, (⟨y.1.val, hy.1⟩, ⟨y.2.val, hy.2⟩))
        else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : inSub8 x
  · by_cases hy : inSub8 y
    · simp only [hx, hy, ↓reduceDIte]
      let y8 : W2 := (⟨y.1.val, hy.1⟩, ⟨y.2.val, hy.2⟩)
      let x8 : W2 := (⟨x.1.val, hx.1⟩, ⟨x.2.val, hx.2⟩)
      rw [Finset.sum_eq_single (cd, y8)]
      · simp only [Matrix.mul_apply, E2, Matrix.conjTranspose_apply, Matrix.of_apply,
          y8, exists_emb8to10_of_lt hy.1, exists_emb8to10_of_lt hy.2, and_self, ↓reduceIte,
          star_one, mul_one]
        rw [Finset.sum_eq_single (ab, x8)]
        · simp [x8, exists_emb8to10_of_lt hx.1, exists_emb8to10_of_lt hx.2]
        · rintro ⟨ab', u1, u2⟩ _ hne
          have hcond : ¬ (ab = ab' ∧ x.1 = emb8to10 u1 ∧ x.2 = emb8to10 u2) := by
            rintro ⟨rfl, hu1, hu2⟩
            have e1 : u1 = ⟨x.1.val, hx.1⟩ := emb8to10_inj (hu1.symm.trans (exists_emb8to10_of_lt hx.1))
            have e2 : u2 = ⟨x.2.val, hx.2⟩ := emb8to10_inj (hu2.symm.trans (exists_emb8to10_of_lt hx.2))
            exact hne (Prod.ext rfl (Prod.ext e1 e2))
          simp [hcond]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rintro ⟨cd', v1, v2⟩ _ hne
        have hcond : ¬ (cd = cd' ∧ y.1 = emb8to10 v1 ∧ y.2 = emb8to10 v2) := by
          rintro ⟨rfl, hv1, hv2⟩
          have e1 : v1 = ⟨y.1.val, hy.1⟩ := emb8to10_inj (hv1.symm.trans (exists_emb8to10_of_lt hy.1))
          have e2 : v2 = ⟨y.2.val, hy.2⟩ := emb8to10_inj (hv2.symm.trans (exists_emb8to10_of_lt hy.2))
          exact hne (Prod.ext rfl (Prod.ext e1 e2))
        simp [E2, hcond]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hx, hy, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      rintro ⟨cd', v1, v2⟩ _
      have hcond : ¬ (cd = cd' ∧ y.1 = emb8to10 v1 ∧ y.2 = emb8to10 v2) := by
        rintro ⟨_, hv1, hv2⟩
        exact hy ⟨hv1 ▸ v1.isLt, hv2 ▸ v2.isLt⟩
      simp [E2, hcond]
  · simp only [hx, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    rintro ⟨cd', v1, v2⟩ _
    have h0 : (E2 * M) (ab, x) (cd', (v1, v2)) = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_zero]
      rintro ⟨ab', u1, u2⟩ _
      have hcond : ¬ (ab = ab' ∧ x.1 = emb8to10 u1 ∧ x.2 = emb8to10 u2) := by
        rintro ⟨_, hu1, hu2⟩
        exact hx ⟨hu1 ▸ u1.isLt, hu2 ▸ u2.isLt⟩
      simp [E2, hcond]
    rw [h0, zero_mul]

noncomputable def KA10 : Operator (Fin 8 × Fin 10) := E1 * KA8 * E1ᴴ
noncomputable def KB10 : Operator (Fin 8 × Fin 10) := E1 * KB8 * E1ᴴ
noncomputable def Q10 : Operator ((Fin 8 × Fin 8) × (Fin 10 × Fin 10)) := E2 * Q8 * E2ᴴ

lemma prodChoiKernel_KA10_KB10_eq :
    prodChoiKernel KA10 KB10 = E2 * prodChoiKernel KA8 KB8 * E2ᴴ := by
  ext ⟨⟨a1, a2⟩, ⟨x1, x2⟩⟩ ⟨⟨b1, b2⟩, ⟨y1, y2⟩⟩
  rw [prodChoiKernel, Matrix.of_apply, KA10, KB10, E1_conj_apply, E1_conj_apply, E2_conj_apply]
  by_cases hx1 : x1.val < 8 <;> by_cases hx2 : x2.val < 8 <;>
    by_cases hy1 : y1.val < 8 <;> by_cases hy2 : y2.val < 8 <;>
    simp [inSub8, prodChoiKernel, hx1, hx2, hy1, hy2]

lemma choiInputTranspose_Q10_eq :
    choiInputTranspose Q10 = E2 * choiInputTranspose Q8 * E2ᴴ := by
  ext ⟨ab, x⟩ ⟨cd, y⟩
  simp only [choiInputTranspose, Matrix.of_apply, Q10, E2_conj_apply]

private lemma E2_diagSum_eq_rhoStar (M : Operator W4)
    (hM : ∀ u v : W2,
      (∑ a : Fin 8, ∑ b : Fin 8, M ((a, a), u) ((b, b), v)) =
        ((47 : ℂ) • (1 : Operator W2) - (6 : ℂ) • F_out) u v)
    (x y : Fin 10 × Fin 10) :
    (∑ a : Fin 8, ∑ b : Fin 8, (E2 * M * E2ᴴ) ((a, a), x) ((b, b), y)) =
      (2960 : ℂ) * rhoStar x y := by
  have hrhs : (2960 : ℂ) * rhoStar x y = rawWerner8in10 x y := by
    simp only [rhoStar, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hrhs]
  simp_rw [E2_conj_apply]
  by_cases hx : inSub8 x
  · by_cases hy : inSub8 y
    · simp only [hx, hy, ↓reduceDIte, hM]
      simp only [rawWerner8in10, hx, hy, and_self, ↓reduceIte, F_out_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
      have heq1 : (((⟨x.1.val, hx.1⟩ : Fin 8), (⟨x.2.val, hx.2⟩ : Fin 8)) =
          ((⟨y.1.val, hy.1⟩ : Fin 8), (⟨y.2.val, hy.2⟩ : Fin 8))) ↔ x = y := by
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        simp [Prod.ext_iff, Fin.ext_iff]
      have heq2 : (((⟨x.2.val, hx.2⟩ : Fin 8), (⟨x.1.val, hx.1⟩ : Fin 8)) =
          ((⟨y.1.val, hy.1⟩ : Fin 8), (⟨y.2.val, hy.2⟩ : Fin 8))) ↔ (x.1 = y.2 ∧ x.2 = y.1) := by
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        simp [Prod.ext_iff, Fin.ext_iff, and_comm]
      simp only [heq1, heq2]
      split_ifs <;> ring
    · simp [hx, hy, rawWerner8in10]
  · simp [hx, rawWerner8in10]

lemma rhoStar_transpose : rhoStarᵀ = rhoStar := by
  ext p q
  simp only [Matrix.transpose_apply, rhoStar, rawWerner8in10, Matrix.smul_apply, Matrix.of_apply]
  by_cases hp : inSub8 p <;> by_cases hq : inSub8 q
  · have heq : (q = p) ↔ (p = q) := eq_comm
    have hsw : (q.1 = p.2 ∧ q.2 = p.1) ↔ (p.1 = q.2 ∧ p.2 = q.1) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩
    simp [hp, hq, heq, hsw]
  · simp [hp, hq]
  · simp [hp, hq]
  · simp [hp, hq]

/-- **Sharp `2 / 3` Entangled Secret-Key Gap Theorem** (strictly stronger than `1 / 5`):
`rhoStar` is an entangled density state on `Fin 10 × Fin 10` with a uniform `2 / 3` one-bit
error floor across every finite public-transcript protocol and every copy count `n : ℕ`. -/
theorem exists_entangled_sharp_two_thirds_bit_gap :
    ∃ ρ : Operator (Fin 10 × Fin 10), IsDensity ρ ∧ ¬ IsSeparable ρ ∧
      ∀ (n : ℕ), 0 < n →
        ∀ W : Operator (CopyBasis n (Fin 10) × CopyBasis n (Fin 10)),
          W * Wᴴ = groupedTensorPower ρ n → FiniteTranscriptBitGap W (2 / 3) := by
  refine ⟨rhoStar, rhoStar_isDensity, rhoStar_not_separable, fun n _ W hW => ?_⟩
  exact finiteTranscriptBitGap_two_thirds_of_oneCopy_certificate
    KA10 KB10 Q10 rhoStar 2960 (by norm_num)
    rhoStar_isDensity.1 rhoStar_transpose
    (KA8_posSemidef.mul_mul_conjTranspose_same E1)
    (KB8_posSemidef.mul_mul_conjTranspose_same E1)
    (by
      have h : prodChoiKernel KA10 KB10 - Q10 = E2 * (prodChoiKernel KA8 KB8 - Q8) * E2ᴴ := by
        rw [prodChoiKernel_KA10_KB10_eq, Q10]; simp [Matrix.mul_sub, Matrix.sub_mul]
      rw [h]; exact J8_sub_Q8_posSemidef.mul_mul_conjTranspose_same E2)
    (by
      have h : prodChoiKernel KA10 KB10 + Q10 = E2 * (prodChoiKernel KA8 KB8 + Q8) * E2ᴴ := by
        rw [prodChoiKernel_KA10_KB10_eq, Q10]; simp [Matrix.mul_add, Matrix.add_mul]
      rw [h]; exact J8_add_Q8_posSemidef.mul_mul_conjTranspose_same E2)
    (by
      rw [choiInputTranspose_Q10_eq]
      exact choiInputTranspose_Q8_posSemidef.mul_mul_conjTranspose_same E2)
    (fun x y => by
      rw [prodChoiKernel_KA10_KB10_eq]
      exact E2_diagSum_eq_rhoStar _ J8_diagSum_eq x y)
    (fun x y => E2_diagSum_eq_rhoStar _ Q8_diagSum_eq x y)
    n W hW

end PC000264Proof

open PC000264

/-- Some entangled state in local dimension ten has a uniform one-bit error floor of 1/5
in the finite public-transcript model, even under collective processing of arbitrarily many copies. -/
theorem exists_entangled_uniform_bit_gap :
    ∃ ρ : Operator (Fin 10 × Fin 10), IsDensity ρ ∧ ¬ IsSeparable ρ ∧
      ∀ (n : ℕ), 0 < n →
        ∀ W : Operator (CopyBasis n (Fin 10) × CopyBasis n (Fin 10)),
          W * Wᴴ = groupedTensorPower ρ n → FiniteTranscriptBitGap W (1 / 5) := by
  rcases PC000264Proof.exists_entangled_sharp_two_thirds_bit_gap with ⟨ρ, hdens, hsep, hgap⟩
  refine ⟨ρ, hdens, hsep, fun n hn W hW => ?_⟩
  intro m X Y σ hX hY hσ τ htr_τ htr_σ
  have h23 : (2 / 3 : ℝ) ≤
      ∑ t, ∑ i, ∑ j, traceNorm (τ t i j - (if i = j then (1 / 2 : ℂ) • σ t else 0)) :=
    hgap n hn W hW m X Y σ hX hY hσ htr_τ htr_σ
  linarith
