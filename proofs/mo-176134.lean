import OMAStatements.S_mo_176134

open OMA.S_mo_176134

private lemma E_const (N : ℕ) (c : ℝ) : E N (fun _ => c) = c := by
  rw [E, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [h2]

private lemma E_sq_self (N : ℕ) : E N (fun ω => S N ω N ^ 2) = N := by
  have hS : ∀ ω : Fin N → Bool, S N ω N = ∑ i : Fin N, X (ω i) := fun ω => by simp [S]
  have hpair : ∀ i j : Fin N,
      (∑ ω : Fin N → Bool, X (ω i) * X (ω j)) = if i = j then (2 : ℝ) ^ N else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have h1 : ∀ ω : Fin N → Bool, X (ω i) * X (ω i) = 1 := fun ω => by
        cases ω i <;> norm_num [X]
      simp [h1, Fintype.card_bool, Fintype.card_fin]
    · let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
        { toFun := fun ω k => if k = i then !(ω k) else ω k
          invFun := fun ω k => if k = i then !(ω k) else ω k
          left_inv := fun ω => funext fun k => by by_cases h : k = i <;> simp [h]
          right_inv := fun ω => funext fun k => by by_cases h : k = i <;> simp [h] }
      have hneg : ∀ ω : Fin N → Bool, X (e ω i) * X (e ω j) = -(X (ω i) * X (ω j)) := fun ω => by
        have hei : e ω i = !(ω i) := by simp [e]
        have hej : e ω j = ω j := by simp [e, Ne.symm hij]
        rw [hei, hej]
        cases ω i <;> cases ω j <;> norm_num [X]
      have hsum : ∑ ω : Fin N → Bool, X (ω i) * X (ω j) =
          ∑ ω : Fin N → Bool, -(X (ω i) * X (ω j)) :=
        (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun ω _ => hneg ω)
      rw [Finset.sum_neg_distrib] at hsum; linarith
  have htot : (∑ ω : Fin N → Bool, S N ω N ^ 2) = (N : ℝ) * 2 ^ N := by
    calc ∑ ω : Fin N → Bool, S N ω N ^ 2
        = ∑ ω : Fin N → Bool, ∑ i : Fin N, ∑ j : Fin N, X (ω i) * X (ω j) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hS, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin N, ∑ ω : Fin N → Bool, ∑ j : Fin N, X (ω i) * X (ω j) := Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ ω : Fin N → Bool, X (ω i) * X (ω j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin N, (if i = j then (2 : ℝ) ^ N else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair i j
      _ = ∑ _i : Fin N, (2 : ℝ) ^ N := by simp
      _ = (N : ℝ) * 2 ^ N := by simp
  rw [E, htot]
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [h2]

private lemma E_cos_self (N : ℕ) (t : ℝ) :
    E N (fun ω => Real.cos (t * S N ω N)) = Real.cos t ^ N := by
  have hS : ∀ ω : Fin N → Bool, S N ω N = ∑ i : Fin N, X (ω i) := fun ω => by simp [S]
  have hprod := Fintype.prod_sum (fun (_ : Fin N) (b : Bool) =>
    Complex.exp (Complex.I * (t : ℂ) * (X b : ℂ)))
  have hpair : (∑ b : Bool, Complex.exp (Complex.I * (t : ℂ) * (X b : ℂ))) =
      ((2 * Real.cos t : ℝ) : ℂ) := by
    rw [Fintype.sum_bool]
    have h1 : Complex.I * (t : ℂ) * (X true : ℂ) = (t : ℂ) * Complex.I := by simp [X]; ring
    have h2 : Complex.I * (t : ℂ) * (X false : ℂ) = -(t : ℂ) * Complex.I := by simp [X]; ring
    rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]; ring
  have hlhs : (∏ _i : Fin N, ∑ b : Bool, Complex.exp (Complex.I * (t : ℂ) * (X b : ℂ))) =
      (((2 * Real.cos t) ^ N : ℝ) : ℂ) := by
    simp only [hpair, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; push_cast; rfl
  have hrhs : (∑ ω : Fin N → Bool, ∏ i : Fin N, Complex.exp (Complex.I * (t : ℂ) * (X (ω i) : ℂ))) =
      ∑ ω : Fin N → Bool, Complex.exp (((t * S N ω N : ℝ) : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Complex.exp_sum]; congr 1; rw [hS, ← Finset.mul_sum]; push_cast; ring
  have hre := congrArg Complex.re (hlhs.symm.trans (hprod.trans hrhs))
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.exp_ofReal_mul_I_re] at hre
  rw [E, ← hre, mul_pow]
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [h2]

private lemma cos_pi_add_one_le (x : ℝ) : 1 + Real.cos (Real.pi * x) ≤ 5 * |x ^ 2 - 1| := by
  set y := |x|
  have hy0 : 0 ≤ y := abs_nonneg x
  have hcos_abs : Real.cos (Real.pi * x) = Real.cos (Real.pi * y) := by
    by_cases hx : 0 ≤ x
    · simp [y, abs_of_nonneg hx]
    · simp [y, abs_of_neg (lt_of_not_ge hx), mul_neg, Real.cos_neg]
  have htrig : 1 + Real.cos (Real.pi * y) = 2 * Real.sin (Real.pi * (1 - y) / 2) ^ 2 := by
    have h1 : Real.cos (Real.pi * y) = 2 * Real.cos (Real.pi * y / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * y / 2); ring_nf at this ⊢; linarith
    have h2 : Real.cos (Real.pi * y / 2) = Real.sin (Real.pi * (1 - y) / 2) := by
      rw [← Real.sin_pi_div_two_sub]; congr 1; ring
    rw [h1, h2]; ring
  have hsin : Real.sin (Real.pi * (1 - y) / 2) ^ 2 ≤ (Real.pi * (1 - y) / 2) ^ 2 := by
    have hs : |Real.sin (Real.pi * (1 - y) / 2)| ≤ |Real.pi * (1 - y) / 2| := Real.abs_sin_le_abs
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (Real.sin (Real.pi * (1 - y) / 2))]) hs
  have hpi : Real.pi ^ 2 / 2 ≤ 5 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have h5 : (1 - y) ^ 2 ≤ |x ^ 2 - 1| := by
    have h1y : |1 - y| ≤ 1 + y := abs_le.mpr ⟨by linarith, by linarith⟩
    have hpos : |1 + y| = 1 + y := abs_of_nonneg (by linarith)
    calc (1 - y) ^ 2 = |1 - y| * |1 - y| := by rw [← sq, sq_abs]
      _ ≤ |1 - y| * (1 + y) := mul_le_mul_of_nonneg_left h1y (abs_nonneg _)
      _ = |1 - y| * |1 + y| := by rw [hpos]
      _ = |(1 - y) * (1 + y)| := (abs_mul _ _).symm
      _ = |y ^ 2 - 1| := by rw [← abs_neg ((1 - y) * (1 + y))]; congr 1; ring
      _ = |x ^ 2 - 1| := by simp [y, sq_abs]
  calc 1 + Real.cos (Real.pi * x)
      = 2 * Real.sin (Real.pi * (1 - y) / 2) ^ 2 := by rw [hcos_abs, htrig]
    _ ≤ 2 * (Real.pi * (1 - y) / 2) ^ 2 := by linarith
    _ = (Real.pi ^ 2 / 2) * (1 - y) ^ 2 := by ring
    _ ≤ 5 * (1 - y) ^ 2 := mul_le_mul_of_nonneg_right hpi (sq_nonneg _)
    _ ≤ 5 * |x ^ 2 - 1| := by linarith

private lemma M_lower {N : ℕ} (hN : 4 ≤ N) : (N : ℝ) / 5 ≤ M N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hNpos.le
  have hsq2 : 2 ≤ Real.sqrt N := by
    have : (2 : ℝ) ^ 2 ≤ (N : ℝ) := by norm_num; exact_mod_cast hN
    nlinarith [Real.sqrt_nonneg (N : ℝ), hsq]
  set t := Real.pi / Real.sqrt N
  have ht0 : 0 ≤ t := div_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)
  have htpi : t ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hsq2
  have hcos_nonneg : 0 ≤ Real.cos t ^ N :=
    pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], htpi⟩) N
  have hpt : ∀ ω : Fin N → Bool,
      (N : ℝ) / 5 * (1 + Real.cos (t * S N ω N)) ≤
        (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|) := by
    intro ω
    have h1 := cos_pi_add_one_le (S N ω N / Real.sqrt N)
    have harg : Real.pi * (S N ω N / Real.sqrt N) = t * S N ω N := by ring
    have hdiv : (S N ω N / Real.sqrt N) ^ 2 - 1 = (S N ω N ^ 2 - N) / N := by
      rw [div_pow, hsq]; field_simp [hNpos.ne']
    rw [harg, hdiv, abs_div, abs_of_pos hNpos] at h1
    have h2 : (N : ℝ) / 5 * (1 + Real.cos (t * S N ω N)) ≤ |S N ω N ^ 2 - N| := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (N : ℝ) / 5)
      calc (N : ℝ) / 5 * (1 + Real.cos (t * S N ω N))
          ≤ (N : ℝ) / 5 * (5 * (|S N ω N ^ 2 - N| / N)) := hmul
        _ = |S N ω N ^ 2 - N| := by field_simp [hNpos.ne']
    have h3 : |S N ω N ^ 2 - N| ≤
        (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|) := by
      rw [← E_sq_self N]
      exact Finset.le_sup' (fun n => |S N ω n ^ 2 - E N (fun ω' => S N ω' n ^ 2)|)
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
    exact h2.trans h3
  have hEmono : E N (fun ω => (N : ℝ) / 5 * (1 + Real.cos (t * S N ω N))) ≤ M N :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hpt ω) (by positivity)
  have hEeval : E N (fun ω => (N : ℝ) / 5 * (1 + Real.cos (t * S N ω N))) =
      (N : ℝ) / 5 * (1 + Real.cos t ^ N) := by
    have hsum : (∑ ω : Fin N → Bool, (N : ℝ) / 5 * (1 + Real.cos (t * S N ω N))) =
        (N : ℝ) / 5 * ((∑ _ω : Fin N → Bool, (1 : ℝ)) +
          ∑ ω : Fin N → Bool, Real.cos (t * S N ω N)) := by
      rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [E, hsum, mul_div_assoc, add_div]
    have h1 : (∑ _ω : Fin N → Bool, (1 : ℝ)) / 2 ^ N = 1 := E_const N 1
    rw [h1, ← E, E_cos_self]
  rw [hEeval] at hEmono
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_176134.main := by
  refine ⟨fun N hN => M_lower hN, ?_⟩
  rintro ⟨C, hC⟩
  let N : ℕ := max 4 (Nat.ceil (25 * C ^ 2) + 1)
  have hNgt : 25 * C ^ 2 < (N : ℝ) := by
    have hc : 25 * C ^ 2 ≤ (Nat.ceil (25 * C ^ 2) : ℝ) := Nat.le_ceil _
    have hn : (Nat.ceil (25 * C ^ 2) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_max_right 4 _
    linarith
  have hM : (N : ℝ) / 5 ≤ C * Real.sqrt N := (M_lower (le_max_left 4 _)).trans (hC N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq2 : (N : ℝ) ^ 2 ≤ (5 * C * Real.sqrt N) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  rw [mul_pow, mul_pow, Real.sq_sqrt hNpos.le] at hsq2
  nlinarith
