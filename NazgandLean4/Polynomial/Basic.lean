module

public import Mathlib

@[expose] public section

noncomputable def PolynomialFromRoots {k : ℕ} (r : Fin k → ℂ) : Polynomial ℂ :=
  ∏ (k₀ : Fin k), (Polynomial.monomial 1 1 - Polynomial.monomial 0 (r k₀))

noncomputable def PolynomialFromCoeffs {k : ℕ} {T: Type} [Semiring T] (c : Fin k → T) : Polynomial T :=
  ∑ (k₀ : Fin k), Polynomial.monomial k₀.val (c k₀)
