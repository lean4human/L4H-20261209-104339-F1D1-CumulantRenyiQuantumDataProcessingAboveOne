import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

abbrev CuQuantumRenyi.Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev CuQuantumRenyi.Channel (d : ℕ) := CuQuantumRenyi.Mat d →ₗ[ℂ] CuQuantumRenyi.Mat d

def CuQuantumRenyi.isDensity {d : ℕ} (A : CuQuantumRenyi.Mat d) : Prop :=
  A.PosSemidef ∧ Matrix.trace A = 1

/-- Tensor the channel with the identity on matrices for an ancillary system. -/
noncomputable def CuQuantumRenyi.amplify {d : ℕ} (N : CuQuantumRenyi.Channel d) (k : ℕ) :
    Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ :=
  let basis := (Matrix.stdBasis ℂ (Fin d) (Fin d)).tensorProduct
    (Matrix.stdBasis ℂ (Fin k) (Fin k))
  let coefficients := LinearMap.toMatrix basis basis
    (TensorProduct.map N (LinearMap.id : CuQuantumRenyi.Channel k))
  let pairs := Equiv.prodProdProdComm (Fin d) (Fin d) (Fin k) (Fin k)
  let matrixBasis := Matrix.stdBasis ℂ (Fin d × Fin k) (Fin d × Fin k)
  Matrix.toLin matrixBasis matrixBasis (Matrix.reindex pairs pairs coefficients)

def CuQuantumRenyi.isCPTP {d : ℕ} (N : CuQuantumRenyi.Channel d) : Prop :=
  (∀ (k : ℕ) (X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ),
    X.PosSemidef → (CuQuantumRenyi.amplify N k X).PosSemidef) ∧
  ∀ A, Matrix.trace (N A) = Matrix.trace A

/-- Support inclusion for self-adjoint matrices, expressed by reverse kernel inclusion. -/
def CuQuantumRenyi.supportLE {d : ℕ} (A B : CuQuantumRenyi.Mat d) : Prop :=
  ∀ x : Fin d → ℂ, B *ᵥ x = 0 → A *ᵥ x = 0

/-- The orthogonal projection onto the support of a self-adjoint matrix. -/
def CuQuantumRenyi.isSupportProjection {d : ℕ} (A P : CuQuantumRenyi.Mat d) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ ∀ x : Fin d → ℂ, P *ᵥ x = 0 ↔ A *ᵥ x = 0

/-- Definition 3 on the support domain. P compresses the logarithm difference
to the support of A, as in the functional calculus in Section IV. -/
noncomputable def CuQuantumRenyi.value {d : ℕ} (α : ℝ) (A B P : CuQuantumRenyi.Mat d) : ℝ :=
  1 / (α - 1) * Real.log (Matrix.trace
    (A * NormedSpace.exp ((α - 1) • (P * (CFC.log A - CFC.log B) * P)))).re

/-- Does any order greater than one obey quantum data processing on the domain
of Definition 3 of Meunson and Deesuwan, arXiv:2606.31205v1? -/
def wishpool_target_prop : Prop :=
  ∃ α : ℝ, 1 < α ∧
    ∀ (d : ℕ) (ρ σ : CuQuantumRenyi.Mat d) (N : CuQuantumRenyi.Channel d)
      (P Pout : CuQuantumRenyi.Mat d),
      CuQuantumRenyi.isDensity ρ → CuQuantumRenyi.isDensity σ →
      CuQuantumRenyi.supportLE ρ σ → CuQuantumRenyi.isCPTP N →
      CuQuantumRenyi.supportLE (N ρ) (N σ) →
      CuQuantumRenyi.isSupportProjection ρ P →
      CuQuantumRenyi.isSupportProjection (N ρ) Pout →
      CuQuantumRenyi.value α (N ρ) (N σ) Pout ≤ CuQuantumRenyi.value α ρ σ P
