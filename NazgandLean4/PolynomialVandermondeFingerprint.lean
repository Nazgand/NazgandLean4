import Mathlib
set_option maxHeartbeats 0

noncomputable def PolynomialFromRoots {k : ℕ} (r : Fin k → ℂ) : Polynomial ℂ :=
  ∏ (k₀ : Fin k), (Polynomial.monomial 1 1 - Polynomial.monomial 0 (r k₀))

noncomputable def PolynomialFromCoeffs {k : ℕ} (c : Fin k → ℂ) : Polynomial ℂ :=
  ∑ (k₀ : Fin k), Polynomial.monomial k₀.val (c k₀)

def PolynomialFingerprintFromRoots {k : ℕ} (r : Fin k → ℂ) (p : Polynomial ℂ) :=
  Matrix.of (λ (y : Fin k) (_ : Fin 1) ↦ p.eval (r y))

theorem ModPolynomialFingerprintEqPolynomialFingerprint {k : ℕ} (r : Fin k → ℂ)
  (p : Polynomial ℂ) : PolynomialFingerprintFromRoots r (p.mod (PolynomialFromRoots r)) =
  PolynomialFingerprintFromRoots r p := by
  have hroot (i : Fin k) : (PolynomialFromRoots r).eval (r i) = 0 := by
    simp only [PolynomialFromRoots, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_monomial, pow_one, one_mul, pow_zero, mul_one]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  ext i j
  change (p % PolynomialFromRoots r).eval (r i) = p.eval (r i)
  rw [Polynomial.mod_def, Polynomial.modByMonic_eq_sub_mul_div]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, hroot, Polynomial.eval_C, zero_mul, sub_zero]

theorem ModPolynomialFromFingerprint {k : ℕ} (r : Fin k → ℂ) (h1 : r.Injective)
  (p : Polynomial ℂ) : p.mod (PolynomialFromRoots r) = PolynomialFromCoeffs (λ (k₀ : Fin k) ↦
    ((Matrix.vandermonde r)⁻¹ * PolynomialFingerprintFromRoots r p) k₀ (0 : Fin 1)) := by
  have hmonic : (PolynomialFromRoots r).Monic := by
    apply Polynomial.monic_prod_of_monic
    intro i hi
    simpa only [Polynomial.monomial_one_one_eq_X, Polynomial.monomial_zero_left] using
      Polynomial.monic_X_sub_C (r i)
  have hdegree : (PolynomialFromRoots r).degree = (k : WithBot ℕ) := by
    unfold PolynomialFromRoots
    rw [Polynomial.degree_prod_of_monic _ _ (by
      intro i hi
      simpa only [Polynomial.monomial_one_one_eq_X, Polynomial.monomial_zero_left] using
        Polynomial.monic_X_sub_C (r i))]
    simp only [Polynomial.monomial_one_one_eq_X, Polynomial.monomial_zero_left,
      Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  let q := p % PolynomialFromRoots r
  have hq : q.degree < (k : WithBot ℕ) := by
    simpa only [hdegree] using Polynomial.degree_mod_lt p hmonic.ne_zero
  have hcoeff : PolynomialFromCoeffs (fun i : Fin k => q.coeff i) = q := by
    exact (Polynomial.sum_fin (fun n a => Polynomial.monomial n a)
      (fun n => Polynomial.monomial_zero_right n) hq).trans
      (Polynomial.sum_monomial_eq q)
  let c : Matrix (Fin k) (Fin 1) ℂ := Matrix.of (fun i _ => q.coeff i)
  have heval : Matrix.vandermonde r * c = PolynomialFingerprintFromRoots r p := by
    rw [← ModPolynomialFingerprintEqPolynomialFingerprint r p]
    change Matrix.vandermonde r * c = PolynomialFingerprintFromRoots r q
    rw [← hcoeff]
    ext i j
    simp only [Matrix.vandermonde, Matrix.mul_apply, Matrix.of_apply,
      PolynomialFingerprintFromRoots, PolynomialFromCoeffs, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, mul_comm, c]
  have hinv : (Matrix.vandermonde r)⁻¹ * PolynomialFingerprintFromRoots r p = c := by
    rw [← heval]
    exact Matrix.nonsing_inv_mul_cancel_left _ _
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr h1))
  rw [hinv]
  exact hcoeff.symm
