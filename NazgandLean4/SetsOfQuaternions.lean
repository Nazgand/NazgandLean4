import Mathlib
set_option maxHeartbeats 0
open Quaternion Classical

theorem InvQuaternionOfReal (x : ℝ) : (x : ℍ)⁻¹ = ↑(x⁻¹ : ℝ) := Eq.symm (coe_inv x)

theorem InvTwo : (2 : ℍ)⁻¹ = ↑(1/2 : ℝ) := by
  rw [(show (2 : ℍ) = ↑(2 : ℝ) by rfl), InvQuaternionOfReal 2]
  norm_num

macro "quat_simp" : tactic => `(tactic| simp only [inv_def, normSq_def, re_mul,
  re_star, imI_star, neg_zero, mul_zero, sub_zero,
  imJ_star, imK_star, mul_inv_rev, re_smul, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero,
  not_false_eq_true, inv_mul_cancel_right₀, div_eq_mul_inv, Algebra.mul_smul_comm, re_coe,
  zero_mul, imI_coe, sub_self, imJ_coe, imK_coe, imI_mul, Nat.ofNat_nonneg,
  Real.sqrt_eq_zero, zero_add, add_zero, imJ_mul, imK_mul, imI_smul, imJ_smul,
  imK_smul, one_div, re_sub, imI_sub, imJ_sub, imK_sub, re_add, imI_add, imJ_add, imK_add,
  re_neg, imI_neg, imJ_neg, imK_neg, re_one, imI_one, imJ_one, imK_one, Quaternion.ext_iff])

-- Declare a Set Of Quaternions That Square To Negative 1
def Soqtstn1₀ : Set ℍ[ℝ] := {q₀ : ℍ[ℝ] | -1 = q₀ * q₀}
def Soqtstn1₁ : Set ℍ[ℝ] := {q₁ : ℍ[ℝ] | ∃ (rx ry rz : ℝ),
  (q₁ = ⟨0, rx, ry, rz⟩ ∧ rx * rx + ry * ry + rz * rz = 1)}
def Soqtstn1₂ : Set ℍ[ℝ] := {q₂ : ℍ[ℝ] | ‖q₂‖ = 1 ∧ q₂.re = 0}

theorem EqualSetsSoqtstn1₀AndSoqtstn1₁ : Soqtstn1₀ = Soqtstn1₁ := by
  ext ⟨r, x, y, z⟩
  dsimp only [Soqtstn1₀, Set.mem_ofPred_eq, Soqtstn1₁]
  quat_simp
  constructor
  · intros ha
    use x
    use y
    use z
    -- simp? [and_self, and_true]
    rcases ha with ⟨hSphere3, h0x, h0y, h0z⟩
    ring_nf at h0x h0y h0z
    simp only [zero_eq_mul, mul_eq_zero, OfNat.ofNat_ne_zero, or_false] at h0x h0y h0z
    have hr₀ : (¬ r = 0) → False := by
      intros hrn0
      simp only [hrn0, false_or] at h0x h0y h0z
      simp_rw [h0x, h0y, h0z] at hSphere3
      simp only [mul_zero, sub_zero] at hSphere3
      have hrnn := mul_self_nonneg r
      rw [← hSphere3] at hrnn
      linarith
    have hr : r = 0 := by_contra hr₀
    constructor
    · simp only [hr, and_self]
    · rw [hr] at hSphere3
      let hSphere4 := congrArg (λ (xk : ℝ) => -xk) hSphere3
      simp only [neg_neg, mul_zero, zero_sub, neg_sub] at hSphere4
      rw [hSphere4]
      ring_nf
  · intros h₀
    ring_nf
    rcases h₀ with ⟨rx, ry, rz, hx⟩
    rcases hx with ⟨hx₀, hSphere⟩
    grind only

theorem EqualSetsSoqtstn1₁AndSoqtstn1₂ : Soqtstn1₁ = Soqtstn1₂ := by
  ext ⟨r, x, y, z⟩
  dsimp only [Soqtstn1₁, Set.mem_ofPred_eq, Soqtstn1₂, Quaternion.ext_iff]
  constructor
  · intros h
    rcases h with ⟨rx, ry, rz, hx, hSphere⟩
    rcases hx with ⟨hr0, hxrx, hyry, hzrz⟩
    let hNorm1 := congrArg Real.sqrt hSphere
    simp only [Real.sqrt_one] at hNorm1
    simp_rw [← hNorm1]
    let hSqrtNormSquare :=
      congrArg Real.sqrt (Quaternion.normSq_eq_norm_mul_self (QuaternionAlgebra.mk 0 x y z))
    rw [Real.sqrt_mul_self] at hSqrtNormSquare
    · refine Set.mem_ofPred.mpr ?_
      simp only [and_true]
      rw [← hSqrtNormSquare, normSq]
      congr
      simp only [re_mul, re_star, imI_star, mul_neg, sub_neg_eq_add, imJ_star, imK_star,
        MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, mul_zero, zero_add]
    · grind only [norm_nonneg]
  · intros h₀
    rcases h₀ with ⟨hNorm1, hr0⟩
    use x
    use y
    use z
    simp only [hr0, true_and] at *
    let hNormSquare1 := congrArg (λ (r₀ : ℝ) => r₀ * r₀) hNorm1
    simp only [mul_one] at hNormSquare1
    rw [← hNormSquare1, ← Quaternion.normSq_eq_norm_mul_self ⟨0, x, y, z⟩,
      Quaternion.normSq_def' ⟨0, x, y, z⟩]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    ring

-- Declare a Set Of Quaternions q That Square To q Minus 1
def Soqqtstqm1₀ : Set ℍ[ℝ] := {q₀ : ℍ[ℝ] | q₀ - 1 = q₀ * q₀}
def Soqqtstqm1₁ : Set ℍ[ℝ] := {q₁ : ℍ[ℝ] | ∃ (rx ry rz : ℝ),
  (q₁ = ⟨1 / 2, rx, ry, rz⟩ ∧ rx * rx + ry * ry + rz * rz = 3 / 4)}
def Soqqtstqm1₂ : Set ℍ[ℝ] := {q₂ : ℍ[ℝ] | ‖q₂‖ = 1 ∧ q₂.re = 1 / 2}
def Soqqtstqm1₃ : Set ℍ[ℝ] := {q₃ : ℍ[ℝ] | ∃ (qim : ℍ[ℝ]),
  (qim ∈ Soqtstn1₁ ∧ q₃ = 1/2 + qim * (Real.sqrt 3) / 2)}

theorem EqualSetsSoqqtstqm1₀AndSoqqtstqm1₁ : Soqqtstqm1₀ = Soqqtstqm1₁ := by
  ext ⟨r, x, y, z⟩
  dsimp only [Soqqtstqm1₀, Set.mem_ofPred_eq, Soqqtstqm1₁]
  quat_simp
  ring_nf
  simp only [one_div]
  constructor
  · intros h₀
    use x
    use y
    use z
    rcases h₀ with ⟨h₁, hx, hy, hz⟩
    simp at *
    have EqSplit : ∀ (x₀ : ℝ), x₀ = r * x₀ * 2 → (x₀ = 0 ∨ r = 1 / 2) := by
      intro x₀ h
      have hFactored : x₀ * (1 - r * 2) = 0 := by linarith
      simp only [mul_eq_zero] at hFactored
      apply hFactored.imp_right
      intro h
      field_simp
      linarith
    let hx₂ := EqSplit x hx
    let hy₂ := EqSplit y hy
    let hz₂ := EqSplit z hz
    have hr₀ : (¬ r = 1/2) → False := by
      intros hrn0
      simp only [one_div] at hrn0
      simp only [one_div, hrn0, or_false] at hx₂ hy₂ hz₂
      simp only [hx₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, hy₂,
        hz₂] at h₁
      let h₂ := congrArg (λ (x₀ : ℝ) => x₀ - r + 1) h₁
      simp only [add_sub_cancel_right, neg_add_cancel] at h₂
      have hSquareNn := mul_self_nonneg (r - 1 / 2)
      linarith
    have hr₁ : r = 1/2 := by_contra hr₀
    rw [hr₁]
    simp only [one_div]
    rw [hr₁] at h₁
    let hSphere := congrArg (λ (x₀ : ℝ) => 1 / 4 - x₀) h₁
    ring_nf at hSphere
    rw [← hSphere]
    simp only [and_true]
  · intros h₀
    rcases h₀ with ⟨rx, ry, rz, hx, hSphere⟩
    rcases hx with ⟨hr, hx, hy, hz⟩
    grind only

proof_wanted EqualSetsSoqqtstqm1₁AndSoqqtstqm1₂ : Soqqtstqm1₁ = Soqqtstqm1₂

proof_wanted EqualSetsSoqqtstqm1₁AndSoqqtstqm1₃ : Soqqtstqm1₁ = Soqqtstqm1₃

-- Declare a Set Of Quaternions Whose 4th Power Is Negative 1
def Soqw4pin1₀ : Set ℍ[ℝ] := {q₀ : ℍ[ℝ] | -1 = q₀ ^ 4}
def Soqw4pin1₁ : Set ℍ[ℝ] := {q₁ : ℍ[ℝ] | ∃ (rx ry rz Pm1 : ℝ),
  ((Pm1 ^ 2 = 1) ∧ q₁ * (Real.sqrt 2) = ⟨Pm1, rx, ry, rz⟩ ∧
  rx * rx + ry * ry + rz * rz = 1)}
def Soqw4pin1₂ : Set ℍ[ℝ] := {q₂ : ℍ[ℝ] | ‖q₂‖ = 1 ∧ (q₂.re ^ 2 = 1 / 2)}
def Soqw4pin1₃ : Set ℍ[ℝ] := {q₃ : ℍ[ℝ] | ∃ (qim : ℍ[ℝ]) (Pm1 : ℝ),
  ((Pm1 ^ 2 = 1) ∧ qim ∈ Soqtstn1₁ ∧ q₃ * (Real.sqrt 2) = Pm1 + qim)}

proof_wanted EqualSetsSoqw4pin1₀AndSoqw4pin1₂ : Soqw4pin1₀ = Soqw4pin1₂

proof_wanted EqualSetsSoqw4pin1₀AndSoqw4pin1₁ : Soqw4pin1₀ = Soqw4pin1₁

proof_wanted EqualSetsSoqw4pin1₁AndSoqw4pin1₃ : Soqw4pin1₁ = Soqw4pin1₃
