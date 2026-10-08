module

public import Mathlib

@[expose] public section

open Quaternion Classical

-- Declare a Set Of Quaternions That Square To Negative 1
def Soqtstn1₀ : Set ℍ[ℝ] := {q₀ : ℍ[ℝ] | -1 = q₀ * q₀}
def Soqtstn1₁ : Set ℍ[ℝ] := {q₁ : ℍ[ℝ] | ∃ (rx ry rz : ℝ),
  (q₁ = ⟨0, rx, ry, rz⟩ ∧ rx * rx + ry * ry + rz * rz = 1)}
def Soqtstn1₂ : Set ℍ[ℝ] := {q₂ : ℍ[ℝ] | ‖q₂‖ = 1 ∧ q₂.re = 0}

theorem EqualSetsSoqtstn1₀AndSoqtstn1₁ : Soqtstn1₀ = Soqtstn1₁ := by
  ext ⟨r, x, y, z⟩
  simp only [Soqtstn1₀, Soqtstn1₁, Set.mem_ofPred_eq, Quaternion.ext_iff,
    QuaternionAlgebra.re_neg, QuaternionAlgebra.re_one, re_mul,
    QuaternionAlgebra.imI_neg, QuaternionAlgebra.imI_one, neg_zero, imI_mul,
    QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imJ_one, imJ_mul,
    QuaternionAlgebra.imK_neg, QuaternionAlgebra.imK_one, imK_mul, existsAndEq, and_true]
  constructor
  · rintro ⟨hr, hx, hy, hz⟩
    have hprod (t : ℝ) (ht : 0 = r * t + t * r) : r = 0 ∨ t = 0 := by
      apply mul_eq_zero.mp
      linear_combination -ht / 2
    have hr0 : r = 0 := by
      by_contra h
      have hx0 := (hprod x (by linear_combination hx)).resolve_left h
      have hy0 := (hprod y (by linear_combination hy)).resolve_left h
      have hz0 := (hprod z (by linear_combination hz)).resolve_left h
      rw [hx0, hy0, hz0] at hr
      linarith only [hr, mul_self_nonneg r]
    refine ⟨hr0, ?_⟩
    rw [hr0] at hr
    linear_combination hr
  · rintro ⟨rfl, h⟩
    exact ⟨by linear_combination h, by ring, by ring, by ring⟩

theorem EqualSetsSoqtstn1₁AndSoqtstn1₂ : Soqtstn1₁ = Soqtstn1₂ := by
  ext ⟨r, x, y, z⟩
  simp only [Soqtstn1₁, Soqtstn1₂, Set.mem_ofPred_eq, Quaternion.ext_iff,
    existsAndEq, and_true, norm_eq_sqrt_real_inner, inner_self, Real.sqrt_eq_one,
    normSq_def', pow_two]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨by simpa only [mul_zero, zero_add] using h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, by simpa only [mul_zero, zero_add] using h⟩

-- Declare a Set Of Quaternions q That Square To q Minus 1
def Soqqtstqm1₀ : Set ℍ[ℝ] := {q₀ : ℍ[ℝ] | q₀ - 1 = q₀ * q₀}
def Soqqtstqm1₁ : Set ℍ[ℝ] := {q₁ : ℍ[ℝ] | ∃ (rx ry rz : ℝ),
  (q₁ = ⟨1 / 2, rx, ry, rz⟩ ∧ rx * rx + ry * ry + rz * rz = 3 / 4)}
def Soqqtstqm1₂ : Set ℍ[ℝ] := {q₂ : ℍ[ℝ] | ‖q₂‖ = 1 ∧ q₂.re = 1 / 2}
def Soqqtstqm1₃ : Set ℍ[ℝ] := {q₃ : ℍ[ℝ] | ∃ (qim : ℍ[ℝ]),
  (qim ∈ Soqtstn1₁ ∧ q₃ = 1/2 + qim * (Real.sqrt 3) / 2)}

theorem EqualSetsSoqqtstqm1₀AndSoqqtstqm1₁ : Soqqtstqm1₀ = Soqqtstqm1₁ := by
  ext ⟨r, x, y, z⟩
  simp only [Soqqtstqm1₀, Soqqtstqm1₁, Set.mem_ofPred_eq, Quaternion.ext_iff,
    QuaternionAlgebra.re_sub, QuaternionAlgebra.re_one, re_mul,
    QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_one, sub_zero, imI_mul,
    QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_one, imJ_mul,
    QuaternionAlgebra.imK_sub, QuaternionAlgebra.imK_one, imK_mul, existsAndEq, and_true]
  constructor
  · rintro ⟨hr, hx, hy, hz⟩
    have hprod (t : ℝ) (ht : t = r * t + t * r) : r = 1 / 2 ∨ t = 0 := by
      have h : (r - 1 / 2) * t = 0 := by linear_combination -ht / 2
      exact (mul_eq_zero.mp h).imp_left sub_eq_zero.mp
    have hrhalf : r = 1 / 2 := by
      by_contra h
      have hx0 := (hprod x (by linear_combination hx)).resolve_left h
      have hy0 := (hprod y (by linear_combination hy)).resolve_left h
      have hz0 := (hprod z (by linear_combination hz)).resolve_left h
      rw [hx0, hy0, hz0] at hr
      linarith only [hr, sq_nonneg (r - 1 / 2)]
    refine ⟨hrhalf, ?_⟩
    rw [hrhalf] at hr
    linear_combination hr
  · rintro ⟨rfl, h⟩
    exact ⟨by linear_combination h, by ring, by ring, by ring⟩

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

-- General comparison of sets of solutions to polynomials of type ℂ and ℍ[ℝ]

noncomputable def PolynomialℂFromℝCoeffs {k : ℕ} (c : Fin k → ℝ) : Polynomial ℂ :=
  ∑ (k₀ : Fin k), Polynomial.monomial k₀.val (c k₀)

noncomputable def PolynomialℍFromℝCoeffs {k : ℕ} (c : Fin k → ℝ) : Polynomial (ℍ[ℝ]) :=
  ∑ (k₀ : Fin k), Polynomial.monomial k₀.val (c k₀)

noncomputable def ℂRootsFromℝCoeffs {k : ℕ} (c : Fin k → ℝ) : Set ℂ :=
  {z : ℂ | (PolynomialℂFromℝCoeffs c).eval z = 0}

noncomputable def ℍRootsFromℝCoeffs {k : ℕ} (c : Fin k → ℝ) : Set ℍ[ℝ] :=
  {q : ℍ[ℝ] | (PolynomialℍFromℝCoeffs c).eval q = 0}

private theorem evalPolynomialFromCoeffs_map {k : ℕ} (c : Fin k → ℝ)
  (f : ℂ →ₐ[ℝ] ℍ[ℝ]) (z : ℂ) :
    f ((PolynomialℂFromℝCoeffs c).eval z) =
      (PolynomialℍFromℝCoeffs c).eval (f z) := by
  have hreal (r : ℝ) : f (r : ℂ) = (r : ℍ[ℝ]) := f.commutes r
  simp [PolynomialℂFromℝCoeffs, PolynomialℍFromℝCoeffs,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_sum, hreal]

private theorem existsComplexEmbedding {z : ℂ} {q : ℍ[ℝ]}
    (hre : z.re = q.re) (him : ‖z.im‖ = ‖q.im‖) :
    ∃ f : ℂ →ₐ[ℝ] ℍ[ℝ], f z = q := by
  by_cases hz : z.im = 0
  · have hqi : q.im = 0 := by
      apply norm_eq_zero.mp
      rw [← him, hz, norm_zero]
    refine ⟨ofComplex, ?_⟩
    rw [← re_add_im q, hqi, add_zero, ← hre]
    change (z : ℍ[ℝ]) = (z.re : ℍ[ℝ])
    ext
    · simp only [re_coeComplex, re_coe]
    · simp only [imI_coeComplex, hz, imI_coe]
    · simp only [imJ_coeComplex, imJ_coe]
    · simp only [imK_coeComplex, imK_coe]
  · have hs : normSq q.im = z.im ^ 2 := by
      rw [normSq_eq_norm_mul_self, ← him, Real.norm_eq_abs, ← sq, sq_abs]
    have hi : (z.im⁻¹ • q.im) * (z.im⁻¹ • q.im) = -1 := by
      rw [smul_mul_smul_comm, ← pow_two q.im, im_sq, hs]
      simp only [smul_neg, ← coe_smul, smul_eq_mul]
      field_simp
      simp only [coe_one]
    refine ⟨Complex.liftAux (z.im⁻¹ • q.im) hi, ?_⟩
    simp only [Complex.liftAux_apply, hre, algebraMap_def, smul_smul, ne_eq, hz, not_false_eq_true,
      mul_inv_cancel₀, one_smul, re_add_im]

theorem CompareRootsℂℍ {k : ℕ} (c : Fin k → ℝ) :
  ℂRootsFromℝCoeffs c = {z : ℂ | ∃ q ∈ (ℍRootsFromℝCoeffs c), (z.re = q.re ∧ ‖z.im‖ = ‖q.im‖)} := by
  ext z
  constructor
  · intro hz
    refine ⟨ofComplex z, ?_, rfl, ?_⟩
    · change (PolynomialℍFromℝCoeffs c).eval (ofComplex z) = 0
      rw [← evalPolynomialFromCoeffs_map c, show (PolynomialℂFromℝCoeffs c).eval z = 0 from hz, map_zero]
    · have h : normSq (ofComplex z).im = z.im ^ 2 := by
        change normSq (z : ℍ[ℝ]).im = z.im ^ 2
        simp only [normSq_def', re_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          imI_im, imI_coeComplex, zero_add, imJ_im, imJ_coeComplex, add_zero, imK_im,
          imK_coeComplex]
      rw [normSq_eq_norm_mul_self] at h
      nlinarith [sq_abs z.im, norm_nonneg (ofComplex z).im, abs_nonneg z.im,
        Real.norm_eq_abs z.im]
  · rintro ⟨q, hq, hre, him⟩
    obtain ⟨f, hf⟩ := existsComplexEmbedding hre him
    change (PolynomialℂFromℝCoeffs c).eval z = 0
    apply f.injective
    change f ((PolynomialℂFromℝCoeffs c).eval z) = f 0
    rw [map_zero, evalPolynomialFromCoeffs_map c, hf]
    exact hq

theorem CompareRootsℍℂ₀ {k : ℕ} (c : Fin k → ℝ) :
  ℍRootsFromℝCoeffs c = {q : ℍ[ℝ] | ∃ z ∈ (ℂRootsFromℝCoeffs c), (z.re = q.re ∧ ‖z.im‖ = ‖q.im‖)} := by
  ext q
  constructor
  · intro hq
    let z : ℂ := ⟨q.re, ‖q.im‖⟩
    have him : ‖z.im‖ = ‖q.im‖ := norm_norm q.im
    refine ⟨z, ?_, rfl, him⟩
    rw [CompareRootsℂℍ c]
    exact ⟨q, hq, rfl, him⟩
  · rintro ⟨z, hz, hre, him⟩
    obtain ⟨f, hf⟩ := existsComplexEmbedding hre him
    change (PolynomialℍFromℝCoeffs c).eval q = 0
    rw [← hf, ← evalPolynomialFromCoeffs_map c,
      show (PolynomialℂFromℝCoeffs c).eval z = 0 from hz, map_zero]

theorem CompareRootsℍℂ₁ {k : ℕ} (c : Fin k → ℝ) :
  ℍRootsFromℝCoeffs c = {q : ℍ[ℝ] | ∃ z ∈ (ℂRootsFromℝCoeffs c),
    ∃ sno ∈ Soqtstn1₀, (z.re = q.re ∧ z.im • sno = q.im)} := by
  rw [CompareRootsℍℂ₀ c]
  ext q
  constructor
  · rintro ⟨z, hz, hre, him⟩
    obtain ⟨f, hf⟩ := existsComplexEmbedding hre him
    refine ⟨z, hz, f Complex.I, ?_, hre, ?_⟩
    · change -1 = f Complex.I * f Complex.I
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    · have hreal (r : ℝ) : f (r : ℂ) = (r : ℍ[ℝ]) := f.commutes r
      have h := congrArg f (Complex.re_add_im z)
      rw [map_add, map_mul, hreal, hreal, hf, coe_mul_eq_smul, hre] at h
      exact add_left_cancel (h.trans (re_add_im q).symm)
  · rintro ⟨z, hz, sno, hsno, hre, him⟩
    rw [EqualSetsSoqtstn1₀AndSoqtstn1₁, EqualSetsSoqtstn1₁AndSoqtstn1₂] at hsno
    have hn : ‖sno‖ = 1 := hsno.1
    refine ⟨z, hz, hre, ?_⟩
    rw [← him, norm_smul, hn, mul_one]

-- Evaluation of PolynomialℍFromℝCoeffs
theorem EvalPolynomialℍFromℝCoeffs {k : ℕ} (c : Fin k → ℝ) (q : ℍ[ℝ]) :
  let qImI := q.im / ‖q.im‖
  let qℂeval := (PolynomialℂFromℝCoeffs c).eval (q.re + ‖q.im‖ * Complex.I)
  (PolynomialℍFromℝCoeffs c).eval q = qℂeval.re + qℂeval.im * qImI := by
  dsimp only
  let z : ℂ := q.re + ‖q.im‖ * Complex.I
  obtain ⟨f, hf⟩ := existsComplexEmbedding (z := z) (q := q)
    (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, z]) (by simp only [Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re,
        mul_zero, add_zero, zero_add, norm_norm, z])
  rw [← hf, ← evalPolynomialFromCoeffs_map c]
  rw [hf]
  have hreal (r : ℝ) : f (r : ℂ) = (r : ℍ[ℝ]) := f.commutes r
  have hmap (w : ℂ) : f w = (w.re : ℍ[ℝ]) + w.im • f Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [map_add, map_mul, hreal, hreal, coe_mul_eq_smul]
  rw [hmap]
  by_cases hzero : q.im = 0
  · have heval : ((PolynomialℂFromℝCoeffs c).eval z).im = 0 := by
      simp only [hzero, norm_zero, Complex.ofReal_zero, zero_mul, add_zero, PolynomialℂFromℝCoeffs,
        Polynomial.eval_finsetSum, Polynomial.eval_monomial, ← Complex.ofReal_pow, Complex.im_sum,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Finset.sum_const_zero, z]
    change _ = _ + _ * _
    simp only [show q.re + ‖q.im‖ * Complex.I = z from rfl, heval,
      zero_smul, coe_zero, zero_mul, add_zero]
  · have hn : ‖q.im‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
    have hi : ‖q.im‖ • f Complex.I = q.im := by
      have h := hmap z
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        sub_self, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add, hf] at h
      exact add_left_cancel (h.symm.trans (re_add_im q).symm)
    have hunit : q.im / (‖q.im‖ : ℍ[ℝ]) = f Complex.I := by
      rw [div_eq_mul_inv, ← coe_inv, Quaternion.mul_coe_eq_smul]
      have h := congrArg (fun x : ℍ[ℝ] => ‖q.im‖⁻¹ • x) hi
      simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using h.symm
    rw [hunit, coe_mul_eq_smul]
