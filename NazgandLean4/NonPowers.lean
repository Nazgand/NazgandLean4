module

public import Mathlib

@[expose] public section

set_option maxHeartbeats 0

def PosNat : Set ℕ := {k : ℕ | k > 0}
def OverUnityNat : Set ℕ := {k : ℕ | k > 1}
def NonPowerNat : Set ℕ := {k : ℕ | ¬(∃ a b : ℕ, k = a ^ b ∧ b > 1)}

-- the greatest common divisor of the prime exponents in the factorization of k
def PrimeExponentsGcd (k : ℕ) : ℕ := k.factorization.support.gcd k.factorization

theorem PrimeExponentsGcdOfPower (a b : ℕ) :
  PrimeExponentsGcd (a ^ b) = b * PrimeExponentsGcd a := by
  unfold PrimeExponentsGcd
  by_cases hb : b = 0
  · rw [hb, pow_zero, Nat.zero_mul, Nat.factorization_one, Finsupp.support_zero, Finset.gcd_empty]
  · have h_supp : (b • a.factorization).support = a.factorization.support := by
      ext x
      simp only [Finsupp.mem_support_iff, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [mul_ne_zero_iff, and_iff_right hb]
    have h_coe : ⇑(b • a.factorization) = fun x => b * a.factorization x := by
      ext
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Nat.factorization_pow, h_coe, Finset.gcd_mul_left, h_supp, normalize_eq,
      Nat.support_factorization]

theorem NonPowerNatPrimeExponentsGcdEq1 :
  NonPowerNat = {k : ℕ | 1 = PrimeExponentsGcd k} := by
  ext k
  simp only [NonPowerNat, Set.mem_ofPred_eq]
  constructor
  · intro h_np
    by_contra h_g
    let g := PrimeExponentsGcd k
    have hg_ne_1 : g ≠ 1 := by exact Ne.symm (Ne.intro h_g)
    by_cases hg0 : g = 0
    · have hk : k = 0 ∨ k = 1 := by
        simp only [g, PrimeExponentsGcd] at hg0
        by_cases hk : k = 0; · left; exact hk
        right
        rw [← Nat.prod_factorization_pow_eq_self hk]
        rw [Finset.gcd_eq_zero_iff] at hg0
        apply Finset.prod_eq_one
        intro p hp
        exfalso
        exact (Finsupp.mem_support_iff.mp hp) (hg0 p hp)
      rcases hk with rfl | rfl
      · apply h_np; use 0, 2; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        gt_iff_lt, Nat.one_lt_ofNat, and_self]
      · apply h_np; use 1, 2; simp only [one_pow, gt_iff_lt, Nat.one_lt_ofNat, and_self]
    · have hk0 : k ≠ 0 := by
        intro hk
        simp only [PrimeExponentsGcd, hk, Nat.factorization_zero, Finsupp.support_zero,
          Finsupp.coe_zero, Finset.gcd_empty, not_true_eq_false, g] at hg0
      have hg_gt_1 : g > 1 :=
        Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hg0) hg_ne_1.symm
      let root := k.factorization.support.prod (λ p => p ^ (k.factorization p / g))
      have hk : k = root ^ g := by
        rw [← Finset.prod_pow]
        nth_rw 1 [← Nat.prod_factorization_pow_eq_self hk0]
        refine Finset.prod_congr rfl (λ p hp => ?_)
        rw [← Nat.pow_mul]
        congr 1
        have h_div : g ∣ k.factorization p := Finset.gcd_dvd hp
        exact (Nat.div_mul_cancel h_div).symm
      apply h_np
      use root, g
  · intro h_gcd ⟨a, b, hk, hb⟩
    rw [hk, PrimeExponentsGcdOfPower] at h_gcd
    have hb_eq_1 : b = 1 := Nat.eq_one_of_dvd_one (Dvd.intro _ h_gcd.symm)
    linarith

theorem OverUnityNatUniqueNonPowerNatBase (k : ℕ) (h : k ∈ OverUnityNat) :
  ∃! (a : ℕ), (a ∈ NonPowerNat ∧ ∃ (b : ℕ), k = a ^ b) := by
  have hk0 : k ≠ 0 := by
    intro hk
    rw [OverUnityNat, hk] at h
    simp only [gt_iff_lt, Set.mem_ofPred_eq, not_lt_zero] at h
  let g := PrimeExponentsGcd k
  have hg_pos : g > 0 := by
    rw [gt_iff_lt, Nat.pos_iff_ne_zero, Ne]
    intro hg0
    simp only [g, PrimeExponentsGcd] at hg0
    rw [Finset.gcd_eq_zero_iff] at hg0
    have h9 : k = 1 := by
       rw [← Nat.prod_factorization_pow_eq_self hk0]
       apply Finset.prod_eq_one
       intro p hp
       simp only [hg0 p hp, pow_zero]
    subst h9
    simp only [OverUnityNat, gt_iff_lt, Set.mem_ofPred_eq, lt_self_iff_false] at h
  let a := k.factorization.support.prod (λ p => p ^ (k.factorization p / g))
  have hk_eq : k = a ^ g := by
    rw [← Finset.prod_pow]
    nth_rw 1 [← Nat.prod_factorization_pow_eq_self hk0]
    refine Finset.prod_congr rfl (λ p hp => ?_)
    rw [← Nat.pow_mul]
    congr 1
    exact (Nat.div_mul_cancel (Finset.gcd_dvd hp)).symm
  use a
  constructor
  · constructor
    · rw [NonPowerNatPrimeExponentsGcdEq1]
      simp only [Set.mem_ofPred_eq]
      have hg : g = g * PrimeExponentsGcd a := by
         conv_lhs => simp only [g]
         rw [hk_eq, PrimeExponentsGcdOfPower]
      nth_rw 1 [← mul_one g] at hg
      exact Nat.mul_left_cancel hg_pos hg
    · use g
  · intro a' ⟨ha', ⟨b', h_eq⟩⟩
    rw [NonPowerNatPrimeExponentsGcdEq1] at ha'
    simp only [Set.mem_ofPred_eq] at ha'
    have hb' : b' = g := by
      simp only [g]
      rw [h_eq, PrimeExponentsGcdOfPower, ha'.symm, mul_one]
    subst hb'
    rw [h_eq] at hk_eq
    have h_ne_zero : g ≠ 0 := Nat.pos_iff_ne_zero.mp hg_pos
    exact (Nat.pow_left_inj h_ne_zero).mp hk_eq

theorem OverUnityNatEqNonPowerNatToThePowerOfPosNat :
  OverUnityNat = {k : ℕ | ∃ a b : ℕ, a ∈ NonPowerNat ∧ b ∈ PosNat ∧ k = a ^ b} := by
  ext k
  constructor
  · intro hk
    obtain ⟨a, ha, b, rfl⟩ := (OverUnityNatUniqueNonPowerNatBase k hk).exists
    use a, b
    refine ⟨ha, ?_, rfl⟩
    by_contra hb
    simp only [PosNat, Set.mem_ofPred_eq, not_lt, Nat.le_zero_eq] at hb
    rw [hb, pow_zero] at hk
    simp only [OverUnityNat, gt_iff_lt, Set.mem_ofPred_eq, lt_self_iff_false] at hk
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp only [OverUnityNat, gt_iff_lt, Set.mem_ofPred_eq]
    simp only [PosNat, gt_iff_lt, Set.mem_ofPred_eq] at hb
    simp only [NonPowerNat, gt_iff_lt, not_exists, not_and, not_lt, Set.mem_ofPred_eq] at ha
    have ha_gt_1 : a > 1 := by
      by_contra ha_le
      simp only [not_lt] at ha_le
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with rfl | rfl
      · specialize ha 0 2 (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]); linarith
      · specialize ha 1 2 (by simp only [one_pow]); linarith
    exact Nat.one_lt_pow (Nat.ne_zero_of_lt hb) ha_gt_1

theorem NonPowerNatToThePowerOfPosNatUniqueRepresentation (a₀ b₀ a₁ b₁ : ℕ)
  (h0 : a₀ ∈ NonPowerNat) (h1 : b₀ ∈ PosNat)
  (h2 : a₁ ∈ NonPowerNat) (h4 : a₀ ^ b₀ = a₁ ^ b₁) : a₀ = a₁ ∧ b₀ = b₁ := by
  have ha0_gt_1 : a₀ > 1 := by
    by_contra ha
    simp only [not_lt] at ha
    simp only [NonPowerNat, gt_iff_lt, not_exists, not_and, not_lt, Set.mem_ofPred_eq] at h0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · specialize h0 0 2 (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])
      linarith
    · specialize h0 1 2 (by simp only [one_pow]); linarith
  have hk_gt_1 : a₀ ^ b₀ > 1 := Nat.one_lt_pow (Nat.ne_of_gt h1) ha0_gt_1
  have h_unique := OverUnityNatUniqueNonPowerNatBase (a₀ ^ b₀) hk_gt_1
  obtain ⟨a, _, h_uniq⟩ := h_unique
  have ha0_eq : a₀ = a := h_uniq a₀ ⟨h0, b₀, rfl⟩
  have ha1_eq : a₁ = a := h_uniq a₁ ⟨h2, b₁, h4⟩
  subst ha0_eq ha1_eq
  refine ⟨rfl, ?_⟩
  apply Nat.pow_right_injective ha0_gt_1 h4

def PowerTower (list : List ℕ) : ℕ :=
  match list with
  | [] => 1
  | h :: t => h ^ PowerTower t

def ListOfNonPowers (list : List ℕ) : Prop :=
  match list with
  | [] => true
  | h :: t => (h ∈ NonPowerNat) ∧ ListOfNonPowers t

theorem PosNatExistsUniqueNonPowerPowerTower (k : ℕ) (h0 : k ∈ PosNat) :
  ∃! (list : List ℕ), ListOfNonPowers list ∧ PowerTower list = k := by
  have PosNonPowerPowerTower : ∀ (l : List ℕ), ListOfNonPowers l → 0 < PowerTower l := by
    intro l hl
    induction l with
    | nil => simp only [PowerTower, zero_lt_one]
    | cons h t ih =>
      rw [ListOfNonPowers] at hl
      simp only [PowerTower]
      have h_gt_0 : h > 0 := by
        have h9 := hl.1
        simp only [NonPowerNat, gt_iff_lt, not_exists, not_and, not_lt, Set.mem_ofPred_eq] at h9
        by_contra hz
        simp only [gt_iff_lt, not_lt, nonpos_iff_eq_zero] at hz
        subst hz
        specialize h9 0 2 (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])
        linarith
      apply Nat.pow_pos h_gt_0
  induction k using Nat.strong_induction_on with | ind k ih =>
  by_cases h1 : k = 1
  · subst h1
    use []
    simp only [ListOfNonPowers, PowerTower, true_and]
    rintro list ⟨hl, hp⟩
    match list with
    | [] => rfl
    | h :: t =>
      exfalso
      have h_np : h ∈ NonPowerNat := hl.1
      have h_gt_1 : h > 1 := by
        by_contra h_le
        simp only [not_lt] at h_le
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h_le with rfl | rfl
        · simp only [NonPowerNat, gt_iff_lt, not_exists, not_and, not_lt, Set.mem_ofPred_eq] at h_np
          specialize h_np 0 2 (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]); linarith
        · simp only [NonPowerNat, gt_iff_lt, not_exists, not_and, not_lt, Set.mem_ofPred_eq] at h_np
          specialize h_np 1 2 (by simp only [one_pow]); linarith
      simp only [PowerTower, pow_eq_one_iff] at hp
      have : PowerTower t = 0 := by
        by_contra h_nz
        have t_pos : PowerTower t > 0 := Nat.pos_of_ne_zero h_nz
        have h_pow_gt : h ^ PowerTower t > 1 := Nat.one_lt_pow (ne_of_gt t_pos) h_gt_1
        grind only
      have pt_pos : PowerTower t > 0 := PosNonPowerPowerTower t hl.2
      linarith
  · have k_gt_1 : k > 1 := Nat.lt_of_le_of_ne (h0) (Ne.symm h1)
    have h_unique := OverUnityNatUniqueNonPowerNatBase k k_gt_1
    obtain ⟨a, ⟨ha, b, rfl⟩, h_uniq_base⟩ := h_unique
    have b_pos : b ∈ PosNat := by
       by_contra hb
       simp only [PosNat, gt_iff_lt, Set.mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hb
       subst hb
       rw [pow_zero] at h1
       exact h1 rfl
    have b_lt_k : b < a ^ b := by
       apply Nat.lt_pow_self
       by_contra ha_le
       simp only [not_lt] at ha_le
       rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with rfl | rfl
       · simp only [NonPowerNat, gt_iff_lt, not_exists, not_and, not_lt, Set.mem_ofPred_eq] at ha
         specialize ha 0 2 (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow])
         linarith
       · simp only [NonPowerNat, gt_iff_lt, not_exists, not_and, not_lt, Set.mem_ofPred_eq] at ha
         specialize ha 1 2 (by simp only [one_pow]); linarith
    obtain ⟨tl, htl_prop, htl_uniq⟩ := ih b b_lt_k b_pos
    use a :: tl
    constructor
    · simp only [ListOfNonPowers, PowerTower]
      constructor
      · simp only [ha, htl_prop, and_self]
      · simp only [htl_prop]
    · intro l' ⟨hl', hp'⟩
      match l' with
      | [] =>
        simp only [PowerTower] at hp'
        rw [hp'] at k_gt_1
        linarith
      | h' :: t' =>
        simp only [ListOfNonPowers, PowerTower] at hl' hp'
        have pt_pos : PowerTower t' ∈ PosNat := PosNonPowerPowerTower t' hl'.2
        have h4 : a ^ b = h' ^ PowerTower t' := by rw [hp']
        have h_base_eq : a = h' ∧ b = PowerTower t' :=
           NonPowerNatToThePowerOfPosNatUniqueRepresentation a b h' (PowerTower t') ha b_pos hl'.1 h4
        rcases h_base_eq with ⟨rfl, rfl⟩
        congr
        apply htl_uniq t'
        exact ⟨hl'.2, rfl⟩

theorem RiemannZetaNonpowerSum {s : ℂ} (hs : 1 < s.re) :
  ∑' n : NonPowerNat, (1 / ((n : ℂ) ^ s - 1)) = riemannZeta s - 1 := by
  classical
  have hbase (n : NonPowerNat) : 1 < (n : ℕ) := by
    by_contra! hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with h | h
    · exact n.property ⟨0, 2, by simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow], by decide⟩
    · exact n.property ⟨1, 2, by simp only [h, one_pow], by decide⟩
  have hcpow (a b : ℕ) : ((a ^ b : ℕ) : ℂ) ^ s = ((a : ℂ) ^ s) ^ b := by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  -- Group integers greater than one by their unique nonpower base and positive exponent.
  let power : NonPowerNat × ℕ → OverUnityNat := fun p =>
    ⟨(p.1 : ℕ) ^ (p.2 + 1), Nat.one_lt_pow (by omega) (hbase p.1)⟩
  have hpower : Function.Bijective power := by
    constructor
    · intro x y hxy
      have hp := NonPowerNatToThePowerOfPosNatUniqueRepresentation
        x.1 (x.2 + 1) y.1 (y.2 + 1) x.1.property (by simp only [PosNat, gt_iff_lt,
          Set.mem_ofPred_eq, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]) y.1.property
        (congrArg Subtype.val hxy)
      apply Prod.ext
      · exact Subtype.ext hp.1
      · omega
    · intro k
      have hk := (Set.ext_iff.mp OverUnityNatEqNonPowerNatToThePowerOfPosNat
        (k : ℕ)).mp k.property
      obtain ⟨a, b, ha, hb, hk⟩ := hk
      refine ⟨(⟨a, ha⟩, b - 1), ?_⟩
      apply Subtype.ext
      change a ^ (b - 1 + 1) = k
      rw [Nat.sub_add_cancel (show 1 ≤ b from hb), ← hk]
  let e := Equiv.ofBijective power hpower
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) :=
    Complex.summable_one_div_nat_cpow.mpr hs
  have hdouble : Summable (fun p : NonPowerNat × ℕ =>
      1 / ((p.1 : ℂ) ^ s) ^ (p.2 + 1)) := by
    have h := (hsum.subtype (· ∈ OverUnityNat)).comp_injective e.injective
    simpa only [Function.comp_def, e, Equiv.ofBijective_apply, power, hcpow] using h
  have hgeom (n : NonPowerNat) :
      ∑' k : ℕ, 1 / ((n : ℂ) ^ s) ^ (k + 1) = 1 / ((n : ℂ) ^ s - 1) := by
    have hn : 1 < ‖(n : ℂ) ^ s‖ := by
      rw [Complex.norm_natCast_cpow_of_pos (lt_trans Nat.zero_lt_one (hbase n))]
      exact Real.one_lt_rpow (by exact_mod_cast hbase n) (lt_trans zero_lt_one hs)
    have hn0 : (n : ℂ) ^ s ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hn)
    have hn1 : (n : ℂ) ^ s ≠ 1 := by
      intro h
      simp only [h, norm_one, lt_self_iff_false] at hn
    have hnorm : ‖((n : ℂ) ^ s)⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hn
    calc
      (∑' k : ℕ, 1 / ((n : ℂ) ^ s) ^ (k + 1)) =
          ((n : ℂ) ^ s)⁻¹ * (1 - ((n : ℂ) ^ s)⁻¹)⁻¹ := by
        simpa only [one_div, pow_succ', mul_inv, inv_pow] using
          ((hasSum_geometric_of_norm_lt_one hnorm).mul_left ((n : ℂ) ^ s)⁻¹).tsum_eq
      _ = 1 / ((n : ℂ) ^ s - 1) := by
        field_simp
  have hreindex : (∑' p : NonPowerNat × ℕ, 1 / ((p.1 : ℂ) ^ s) ^ (p.2 + 1)) =
      ∑' k : OverUnityNat, 1 / (k : ℂ) ^ s := by
    simpa only [e, Equiv.ofBijective_apply, power, hcpow] using
      e.tsum_eq (fun k : OverUnityNat => 1 / (k : ℂ) ^ s)
  have htail : (∑' k : OverUnityNat, 1 / (k : ℂ) ^ s) = riemannZeta s - 1 := by
    have hpred : (fun k : ℕ => k ∉ Finset.range 2) = (· ∈ OverUnityNat) := by
      funext k
      apply propext
      simp only [Finset.mem_range, OverUnityNat, Set.mem_ofPred_eq, not_lt]
      omega
    have ht := hsum.sum_add_tsum_subtype_compl (Finset.range 2)
    rw [hpred, ← zeta_eq_tsum_one_div_nat_cpow hs] at ht
    apply eq_sub_iff_add_eq.mpr
    simpa only [one_div, add_comm, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      CharP.cast_eq_zero, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs), inv_zero,
      Nat.cast_one, Complex.one_cpow, inv_one, zero_add] using ht
  rw [← htail, ← hreindex, hdouble.tsum_prod]
  exact tsum_congr fun n => (hgeom n).symm
