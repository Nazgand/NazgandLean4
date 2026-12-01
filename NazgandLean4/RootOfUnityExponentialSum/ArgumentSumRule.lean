module

public import NazgandLean4.RootOfUnityExponentialSum.Basic
public import NazgandLean4.HomogeneousLinearDifferentialEquationsOfConstantCoefficients.Basic
public import NazgandLean4.HomogeneousLinearDifferentialEquationsOfConstantCoefficients.StandardBasis

@[expose] public section

def RuesDiffDiffEq (n : ℕ+) : DiffEq :=
  { Degree := n
    Coeff := fun k => if k = Fin.last n then 1 else if k = 0 then -1 else 0
    LeadCoeffNonZero := by simp only [Fin.ofNat_eq_cast, Fin.natCast_eq_last, ↓reduceIte, ne_eq,
      one_ne_zero, not_false_eq_true] }

theorem RuesDiffDiffEqSpec (n : ℕ+) (m : ℤ) : (RuesDiffDiffEq n).IsSolution (RuesDiff n m) := by
  constructor
  · exact fun z ↦ (RuesDiffHasDeriv n m z).differentiableAt
  · ext z
    classical
    change (∑ i : Fin (n + 1),
      (if i = Fin.last n then 1 else if i = 0 then -1 else 0) *
        iteratedDeriv i (RuesDiff n m) z) = 0
    have hc (i : Fin (n + 1)) :
        (if i = Fin.last n then (1 : ℂ) else if i = 0 then -1 else 0) =
          (if i = Fin.last n then 1 else 0) - (if i = 0 then 1 else 0) := by
      by_cases hi : i = Fin.last n
      · subst i
        simp only [↓reduceIte, Fin.last_eq_zero_iff, PNat.ne_zero, sub_zero]
      · by_cases hi0 : i = 0
        · simp only [hi0, Fin.zero_eq_last_iff, PNat.ne_zero, ↓reduceIte, zero_sub]
        · simp only [hi, ↓reduceIte, hi0, sub_self]
    simp_rw [hc, sub_mul, Finset.sum_sub_distrib]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fin.val_last, RuesDiffNthIteratedDeriv, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      iteratedDeriv_zero, sub_self]

theorem RuesDiffStandardBasis (n : ℕ+) : (RuesDiffDiffEq n).StandardBasis =
  λ k ↦ RuesDiff n (- k.val) := by
  funext k
  have hr := RuesDiffDiffEqSpec n (-k.val)
  have hs := StandardBasisIsSolution (RuesDiffDiffEq n) k
  have hd : (RuesDiffDiffEq n).IsSolution
      ((RuesDiffDiffEq n).StandardBasis k - RuesDiff n (-k.val)) := by
    simpa only [sub_eq_add_neg, neg_smul, one_smul] using
      DiffEq.IsSolution.Add hs (DiffEq.IsSolution.ConstMul (-1) hr)
  apply sub_eq_zero.mp
  apply DiffEq_Zero_IC_Implies_Zero hd
  intro j
  rw [iteratedDeriv_sub (n := j) (f := (RuesDiffDiffEq n).StandardBasis k)
    (g := RuesDiff n (-k.val))
    (hs.1.contDiff.contDiffAt.of_le le_top)
    (hr.1.contDiff.contDiffAt.of_le le_top)]
  rw [StandardBasisInitialConditions, RuesDiffIteratedDeriv, RuesDiffZ0EqualsIte]
  have hdiv : (n : ℤ) ∣ (j : ℤ) + -(k : ℤ) ↔ j = k := by
    rw [show (j : ℤ) + -(k : ℤ) = (j : ℤ) - (k : ℤ) by ring,
      ← Int.modEq_iff_dvd]
    have hj : (j : ℤ) % (n : ℤ) = j := Int.emod_eq_of_lt (by simp only [Nat.cast_nonneg]) (by exact_mod_cast j.isLt)
    have hk : (k : ℤ) % (n : ℤ) = k := Int.emod_eq_of_lt (by simp only [Nat.cast_nonneg]) (by exact_mod_cast k.isLt)
    rw [Int.ModEq, hj, hk]
    constructor
    · intro h
      apply Fin.ext
      exact_mod_cast h.symm
    · intro h
      subst j
      rfl
  simp only [hdiv]
  split_ifs <;> simp_all only [sub_self]

theorem RuesDiffStandardBasisArgumentSumRuleTensorSimp (n : ℕ+) (Dim : ℕ) (k : Fin (RuesDiffDiffEq n).Degree) :
  StandardBasisArgumentSumRuleTensor Dim k =
  (fun position => if (∑ j : Fin Dim, (position j).val) % (n : ℕ) = k.val then 1 else 0) := by
  rw [StandardBasisArgumentSumRuleTensorSimp]
  funext position
  rw [← SummablePowerSeriesIteratedDerivAt0
    (f := (RuesDiffDiffEq n).StandardBasis k) _
    (StandardBasisSummable (RuesDiffDiffEq n) k) rfl]
  rw [RuesDiffStandardBasis, RuesDiffIteratedDeriv, RuesDiffZ0EqualsIte]
  have hk : (k.val : ℤ) % (n : ℤ) = k.val :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.isLt)
  have hd : (n : ℤ) ∣ ((∑ j : Fin Dim, (position j).val : ℕ) : ℤ) + -k.val ↔
      (∑ j : Fin Dim, (position j).val) % (n : ℕ) = k.val := by
    rw [← sub_eq_add_neg, ← Int.modEq_iff_dvd, Int.ModEq, hk, ← Int.natCast_emod]
    norm_cast
    exact eq_comm
  simp only [hd]
