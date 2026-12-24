import Mathlib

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

/-- Some entangled state in local dimension ten has a uniform one-bit error floor of 1/5
in the finite public-transcript model, even under collective processing of arbitrarily many copies. -/
theorem exists_entangled_uniform_bit_gap :
    ∃ ρ : Operator (Fin 10 × Fin 10), IsDensity ρ ∧ ¬ IsSeparable ρ ∧
      ∀ (n : ℕ), 0 < n →
        ∀ W : Operator (CopyBasis n (Fin 10) × CopyBasis n (Fin 10)),
          W * Wᴴ = groupedTensorPower ρ n → FiniteTranscriptBitGap W (1 / 5) := by sorry
