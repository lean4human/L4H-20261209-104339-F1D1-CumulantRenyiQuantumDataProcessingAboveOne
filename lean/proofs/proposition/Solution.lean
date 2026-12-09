-- trureturing-ref: 535a61d9363636db5c5fc9d172ae6101e76f057a
import Target
import D5.S3.QuantumChannels.CumulantRenyiDataProcessingRefutation

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open D5.S3.QuantumChannels.CumulantRenyiDataProcessingRefutation (cuRenyi result)

private theorem cuQ_kernel_eq_zero {d : ℕ} {A : CuQuantumRenyi.Mat d}
    (hA : A.PosDef) {x : Fin d → ℂ} (hx : A *ᵥ x = 0) : x = 0 :=
  (Matrix.mulVec_injective_iff_isUnit.mpr hA.isUnit) (by simpa using hx)

private theorem cuQ_supportLE_of_posDef {d : ℕ} {A B : CuQuantumRenyi.Mat d}
    (hB : B.PosDef) : CuQuantumRenyi.supportLE A B := by
  intro x hx
  rw [cuQ_kernel_eq_zero hB hx, Matrix.mulVec_zero]

private theorem cuQ_identity_supportProjection {d : ℕ} {A : CuQuantumRenyi.Mat d}
    (hA : A.PosDef) : CuQuantumRenyi.isSupportProjection A 1 := by
  refine ⟨Matrix.isHermitian_one, one_mul _, ?_⟩
  intro x
  rw [Matrix.one_mulVec]
  constructor
  · rintro rfl
    exact Matrix.mulVec_zero A
  · exact cuQ_kernel_eq_zero hA

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨α, hα, h⟩
  refine result ⟨α, hα, ?_⟩
  intro d ρ σ N hρ hσ hpρ hpσ hN hpNρ hpNσ
  change CuQuantumRenyi.isDensity ρ at hρ
  change CuQuantumRenyi.isDensity σ at hσ
  change CuQuantumRenyi.isCPTP N at hN
  have hle := h d ρ σ N 1 1 hρ hσ (cuQ_supportLE_of_posDef hpσ) hN
    (cuQ_supportLE_of_posDef hpNσ) (cuQ_identity_supportProjection hpρ)
    (cuQ_identity_supportProjection hpNρ)
  simpa only [CuQuantumRenyi.value, one_mul, mul_one, cuRenyi] using hle
