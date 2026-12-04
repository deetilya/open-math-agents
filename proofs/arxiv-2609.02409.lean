import OMAStatements.S_arxiv_2609_02409

-- Credit: @deetilya

open scoped BigOperators
open OMA.S_arxiv_2609_02409 PowerSeries

private noncomputable def expSub (a : PowerSeries Coeff) : PowerSeries Coeff :=
  (PowerSeries.exp Coeff).subst a

private theorem expSub_const {a : PowerSeries Coeff} (ha : constantCoeff a = 0) :
    constantCoeff (expSub a) = 1 := by
  change MvPowerSeries.constantCoeff ((PowerSeries.exp Coeff).subst a) = 1
  rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero ha)]
  rw [finsum_eq_single _ 0]
  · simp [coeff_exp]
  · intro k hk
    have ha' : MvPowerSeries.constantCoeff a = 0 := ha
    simp [map_pow, ha', zero_pow hk]

private theorem expSub_zero : expSub 0 = 1 := by
  simp [expSub, subst_zero_eq_C_constantCoeff]

private theorem expSub_add {a b : PowerSeries Coeff} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) : expSub (a + b) = expSub a * expSub b := by
  let e := PowerSeries.exp Coeff
  let X₀ : MvPowerSeries (Fin 2) Coeff := MvPowerSeries.X 0
  let X₁ : MvPowerSeries (Fin 2) Coeff := MvPowerSeries.X 1
  have universal : e.subst (X₀ + X₁) = e.subst X₀ * e.subst X₁ := by
    apply MvPowerSeries.ext
    intro d
    rw [coeff_subst_X_zero_add_X_one, coeff_subst_X_zero_subst_mul_X_one]
    simp only [e, coeff_exp]
    rw [← map_natCast (algebraMap ℚ Coeff), ← map_mul, ← map_mul]
    apply congrArg (algebraMap ℚ Coeff)
    have hchoose :
        ((d 0 + d 1).choose (d 0) : ℚ) * (d 0).factorial * (d 1).factorial =
          (d 0 + d 1).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show d 0 ≤ d 0 + d 1 by omega)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    field_simp [Nat.factorial_ne_zero] <;> linarith
  let v : Fin 2 → PowerSeries Coeff := ![a, b]
  have hv : MvPowerSeries.HasSubst v := MvPowerSeries.hasSubst_of_constantCoeff_zero (by
    intro i
    fin_cases i
    · exact ha
    · exact hb)
  have specialize (p : MvPowerSeries (Fin 2) Coeff) (hp : HasSubst p) :
      MvPowerSeries.subst v (e.subst p) = e.subst (MvPowerSeries.subst v p) :=
    MvPowerSeries.subst_comp_subst_apply hp.const hv e
  have h := congrArg (MvPowerSeries.subst v) universal
  rw [MvPowerSeries.subst_mul hv, specialize _ ((HasSubst.X 0).add (HasSubst.X 1)),
    specialize _ (HasSubst.X 0), specialize _ (HasSubst.X 1),
    MvPowerSeries.subst_add hv, MvPowerSeries.subst_X hv, MvPowerSeries.subst_X hv] at h
  exact h

private theorem gammaLog_const (x : Coeff) : constantCoeff (gammaLog x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [gammaLog]

private theorem sLog_const (x : Coeff) : constantCoeff (sLog x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [sLog]

private theorem reflectLog (x : Coeff) : gammaLog (-x) = -gammaLog (x + 1) := by
  ext n
  by_cases hn : 0 < n ∧ n % 2 = 0
  · have hodd : Odd (n + 1) := Nat.odd_iff.mpr (by omega)
    have h := congrArg (Polynomial.aeval (x + 1))
      (Polynomial.bernoulli_comp_one_sub_X (n + 1))
    have harg : Polynomial.aeval (x + 1) ((1 : Coeff) - Polynomial.X) = -x := by
      simp <;> ring
    rw [Polynomial.aeval_comp, harg, hodd.neg_one_pow, map_mul, map_neg, map_one, neg_one_mul] at h
    simp [gammaLog, hn, h]
  · simp [gammaLog, hn]

private theorem shiftLog (x : Coeff) : gammaLog (x + 1) = gammaLog x + sLog x := by
  ext n
  by_cases hn : 0 < n ∧ n % 2 = 0
  · have h := congrArg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_add_X (n + 1))
    have harg : Polynomial.aeval x ((1 : Coeff) + Polynomial.X) = x + 1 := by simp [add_comm]
    rw [Polynomial.aeval_comp, harg, map_add, map_nsmul, map_pow, Polynomial.aeval_X,
      Nat.add_sub_cancel] at h
    have hc : (bernoulli n / ((n : ℚ) * (n + 1).factorial)) * (↑(n + 1) : ℚ) =
        bernoulli n / ((n : ℚ) * n.factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [Nat.factorial_ne_zero] <;> ring
    simp only [gammaLog, sLog, map_add, coeff_mk, if_pos hn, h, smul_add,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hc]
  · simp [gammaLog, sLog, hn]

private theorem inverse_eq {f g : PowerSeries Coeff} (hc : constantCoeff f = 1)
    (h : f * g = 1) : g = f.invOfUnit 1 := by
  calc
    g = (f.invOfUnit 1 * f) * g := by rw [invOfUnit_mul f 1 hc, one_mul]
    _ = f.invOfUnit 1 := by rw [mul_assoc, h, mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02409.main := by
  intro x d _
  have gammaConst (y : Coeff) : constantCoeff (gamma y) = 1 :=
    expSub_const (gammaLog_const y)
  have seriesConst (y : Coeff) : constantCoeff (seriesS y) = 1 :=
    expSub_const (sLog_const y)
  have reflect (y : Coeff) : gamma (-y) = (gamma (y + 1)).invOfUnit 1 := by
    apply inverse_eq (gammaConst (y + 1))
    change expSub (gammaLog (y + 1)) * expSub (gammaLog (-y)) = 1
    rw [← expSub_add (gammaLog_const _) (gammaLog_const _),
      reflectLog, add_neg_cancel, expSub_zero]
  have shift (y : Coeff) : gamma (y + 1) = gamma y * seriesS y := by
    change expSub (gammaLog (y + 1)) = expSub (gammaLog y) * expSub (sLog y)
    rw [shiftLog, expSub_add (gammaLog_const _) (sLog_const _)]
  have invShift (y : Coeff) :
      (gamma (y + 1)).invOfUnit 1 = (gamma y).invOfUnit 1 * (seriesS y).invOfUnit 1 := by
    symm
    apply inverse_eq (gammaConst (y + 1))
    rw [shift]
    calc
      (gamma y * seriesS y) * ((gamma y).invOfUnit 1 * (seriesS y).invOfUnit 1) =
          (gamma y * (gamma y).invOfUnit 1) * (seriesS y * (seriesS y).invOfUnit 1) := by ac_rfl
      _ = 1 := by rw [mul_invOfUnit _ 1 (gammaConst y), mul_invOfUnit _ 1 (seriesConst y), mul_one]
  have telescope (k : ℕ) :
      gamma x * (gamma (x + k)).invOfUnit 1 =
        ∏ i ∈ Finset.range k, (seriesS (x + i)).invOfUnit 1 := by
    induction k with
    | zero => simp [mul_invOfUnit _ 1 (gammaConst x)]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, invShift, ← mul_assoc, ih, Finset.prod_range_succ]
  refine ⟨reflect x, ?_⟩
  rw [show -x - (d : Coeff) = -(x + d) by ring, reflect]
  simpa only [Nat.cast_succ, add_assoc] using telescope (d + 1)
