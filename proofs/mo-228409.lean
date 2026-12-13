import OMAStatements.S_mo_228409

namespace Mo228409Proof

open MvPowerSeries OMA.S_mo_228409

abbrev R : Type := MvPowerSeries (Fin 3) ℚ

noncomputable abbrev x : R := X 0
noncomputable abbrev y : R := X 1
noncomputable abbrev z : R := X 2

noncomputable abbrev maxId : Ideal R := IsLocalRing.maximalIdeal R

noncomputable def I : Ideal R :=
  Ideal.span ({x ^ 2, x * y, x * z, y ^ 2, y * z, z ^ 2} : Set R)

/-! ### Section 1: Power series coefficient and divisibility helpers -/

lemma mem_maxId_iff (f : R) : f ∈ maxId ↔ constantCoeff f = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]

lemma coeff_X_mul_eq (i : Fin 3) (f : R) (n : Fin 3 →₀ ℕ) :
    coeff n (X i * f) = if 1 ≤ n i then coeff (n - Finsupp.single i 1) f else 0 := by
  have hX : (X i : R) = monomial (Finsupp.single i 1) 1 := rfl
  rw [hX, coeff_monomial_mul, one_mul]
  simp only [Finsupp.single_le_iff]

lemma coeff_X_pow_mul_eq (i : Fin 3) (k : ℕ) (f : R) (n : Fin 3 →₀ ℕ) :
    coeff n (X i ^ k * f) = if k ≤ n i then coeff (n - Finsupp.single i k) f else 0 := by
  have hX : (X i : R) ^ k = monomial (Finsupp.single i k) 1 := by
    induction k with
    | zero =>
      ext n
      simp [MvPowerSeries.coeff_one]
    | succ k ih =>
      rw [pow_succ, ih]
      have h1 : (X i : R) = monomial (Finsupp.single i 1) 1 := rfl
      rw [h1, monomial_mul_monomial, mul_one, ← Finsupp.single_add]
  rw [hX, coeff_monomial_mul, one_mul]
  simp only [Finsupp.single_le_iff]

lemma X_mul_cancel (i : Fin 3) {f g : R} (h : X i * f = X i * g) : f = g := by
  ext n
  have h1 := congr_arg (coeff (n + Finsupp.single i 1)) h
  simp only [coeff_X_mul_eq] at h1
  have hle : 1 ≤ (n + Finsupp.single i (1 : ℕ)) i := by simp
  rw [if_pos hle, if_pos hle, add_tsub_cancel_right] at h1
  exact h1

lemma X_pow_mul_cancel (i : Fin 3) (k : ℕ) {f g : R} (h : X i ^ k * f = X i ^ k * g) : f = g := by
  ext n
  have h1 := congr_arg (coeff (n + Finsupp.single i k)) h
  simp only [coeff_X_pow_mul_eq] at h1
  have hle : k ≤ (n + Finsupp.single i k) i := by simp
  rw [if_pos hle, if_pos hle, add_tsub_cancel_right] at h1
  exact h1

noncomputable def shift (i : Fin 3) (f : R) : R :=
  fun n => coeff (n + Finsupp.single i 1) f

noncomputable def evalZero (i : Fin 3) (f : R) : R :=
  fun n => if n i = 0 then coeff n f else 0

lemma coeff_shift (i : Fin 3) (f : R) (n : Fin 3 →₀ ℕ) :
    coeff n (shift i f) = coeff (n + Finsupp.single i 1) f := rfl

lemma coeff_evalZero (i : Fin 3) (f : R) (n : Fin 3 →₀ ℕ) :
    coeff n (evalZero i f) = if n i = 0 then coeff n f else 0 := rfl

lemma evalZero_add_X_mul_shift (i : Fin 3) (f : R) :
    evalZero i f + X i * shift i f = f := by
  ext n
  rw [map_add, coeff_evalZero, coeff_X_mul_eq, coeff_shift]
  by_cases h0 : n i = 0
  · simp [h0]
  · have h1 : 1 ≤ n i := Nat.pos_of_ne_zero h0
    have hadd : n - Finsupp.single i 1 + Finsupp.single i 1 = n :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
    simp [h0, h1, hadd]

lemma dvd_X_iff (i : Fin 3) (f : R) :
    (∃ g : R, f = X i * g) ↔ ∀ n : Fin 3 →₀ ℕ, n i = 0 → coeff n f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ n hn
    rw [coeff_X_mul_eq]
    simp [hn]
  · intro h
    refine ⟨shift i f, ?_⟩
    have hz : evalZero i f = 0 := by
      ext n
      rw [coeff_evalZero, coeff_zero]
      split_ifs with hn
      · exact h n hn
      · rfl
    have := evalZero_add_X_mul_shift i f
    rw [hz, zero_add] at this
    exact this.symm

lemma dvd_X_of_mul_X_eq {i j : Fin 3} (hij : i ≠ j) {f g : R} (h : X i * f = X j * g) :
    ∃ q : R, f = X j * q ∧ g = X i * q := by
  have hf : ∀ n : Fin 3 →₀ ℕ, n j = 0 → coeff n f = 0 := by
    intro n hnj
    have h1 := congr_arg (coeff (n + Finsupp.single i 1)) h
    simp only [coeff_X_mul_eq] at h1
    have hi : 1 ≤ (n + Finsupp.single i (1 : ℕ)) i := by simp
    have hj : ¬ 1 ≤ (n + Finsupp.single i (1 : ℕ)) j := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hij.symm, add_zero, hnj]
      omega
    rw [if_pos hi, if_neg hj, add_tsub_cancel_right] at h1
    exact h1
  obtain ⟨q, hq⟩ := (dvd_X_iff j f).mpr hf
  refine ⟨q, hq, ?_⟩
  apply X_mul_cancel j
  rw [← h, hq]
  ring

lemma X_mul_eq_of_evalZero_eq (i : Fin 3) {f g : R} (hf : evalZero i f = f) (h : f = X i * g) :
    f = 0 ∧ g = 0 := by
  have hf0 : f = 0 := by
    ext n
    rw [← hf, coeff_evalZero, coeff_zero]
    split_ifs with hn
    · rw [h, coeff_X_mul_eq]; simp [hn]
    · rfl
  refine ⟨hf0, ?_⟩
  apply X_mul_cancel i
  rw [mul_zero, ← h, hf0]

/-! ### Section 2: Ideal `I` membership and quadratic vanishing -/

lemma coeff_zero_of_mem_I {f : R} (hf : f ∈ I) : constantCoeff f = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [pow_two, map_mul, constantCoeff_X]
  · simp
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro r a _ ha; simp [ha]

lemma coeff_single_of_mem_I {f : R} (hf : f ∈ I) (i : Fin 3) :
    coeff (Finsupp.single i 1) f = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    have hmul : ∀ a b : Fin 3, coeff (Finsupp.single i 1) (X a * X b : R) = 0 := by
      intro a b
      rw [coeff_X_mul_eq]
      split_ifs with h1
      · have hia : a = i := by
          by_contra hne
          simp [Finsupp.single_eq_of_ne hne] at h1
        subst hia
        rw [tsub_self]
        exact coeff_zero_X b
      · rfl
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [pow_two]; exact hmul 0 0
    · exact hmul 0 1
    · exact hmul 0 2
    · rw [pow_two]; exact hmul 1 1
    · exact hmul 1 2
    · rw [pow_two]; exact hmul 2 2
  · simp
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro r a ha hrec
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hp_eq : p.1 + p.2 = Finsupp.single i 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hle : p.2 ≤ Finsupp.single i 1 := by rw [← hp_eq]; exact le_add_left le_rfl
    by_cases hpi : p.2 i = 0
    · have hp0 : p.2 = 0 := by
        ext j
        by_cases hji : j = i
        · subst hji; exact hpi
        · have hj := hle j
          rw [Finsupp.single_eq_of_ne hji, Nat.le_zero] at hj
          exact hj
      rw [hp0, coeff_zero_eq_constantCoeff_apply, coeff_zero_of_mem_I ha, mul_zero]
    · have hp1 : p.2 = Finsupp.single i 1 := by
        have hpi1 : p.2 i = 1 := by
          have := hle i; simp only [Finsupp.single_eq_same] at this; omega
        ext j
        by_cases hji : j = i
        · subst hji; simp [hpi1]
        · have hj := hle j
          rw [Finsupp.single_eq_of_ne hji, Nat.le_zero] at hj
          rw [hj, Finsupp.single_eq_of_ne hji]
      rw [hp1, hrec, mul_zero]

lemma mem_I_of_X_mul_mem_maxId (i : Fin 3) {f : R} (hf : f ∈ maxId) : X i * f ∈ I := by
  have hc : constantCoeff f = 0 := (mem_maxId_iff f).mp hf
  have h0 : evalZero 0 f + x * shift 0 f = f := evalZero_add_X_mul_shift 0 f
  have h1 : evalZero 1 (evalZero 0 f) + y * shift 1 (evalZero 0 f) = evalZero 0 f :=
    evalZero_add_X_mul_shift 1 (evalZero 0 f)
  have h2 : evalZero 2 (evalZero 1 (evalZero 0 f)) + z * shift 2 (evalZero 1 (evalZero 0 f)) =
      evalZero 1 (evalZero 0 f) := evalZero_add_X_mul_shift 2 _
  have hz : evalZero 2 (evalZero 1 (evalZero 0 f)) = 0 := by
    ext n
    simp only [coeff_evalZero, coeff_zero]
    split_ifs with h2n h1n h0n
    · have hn0 : n = 0 := by
        ext j; fin_cases j <;> assumption
      rw [hn0, coeff_zero_eq_constantCoeff_apply, hc]
    · rfl
    · rfl
    · rfl
  have hf_eq : f = x * shift 0 f + y * shift 1 (evalZero 0 f) +
      z * shift 2 (evalZero 1 (evalZero 0 f)) := by
    rw [hz, zero_add] at h2
    linear_combination -h0 - h1 - h2
  rw [hf_eq, mul_add, mul_add]
  have hmem : ∀ a b : Fin 3, X a * X b ∈ I := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact Ideal.subset_span (by simp [pow_two])
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    · rw [mul_comm]; exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp [pow_two])
    · exact Ideal.subset_span (by simp)
    · rw [mul_comm]; exact Ideal.subset_span (by simp)
    · rw [mul_comm]; exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp [pow_two])
  refine Ideal.add_mem I (Ideal.add_mem I ?_ ?_) ?_
  · rw [← mul_assoc]; exact Ideal.mul_mem_right _ I (hmem i 0)
  · rw [← mul_assoc]; exact Ideal.mul_mem_right _ I (hmem i 1)
  · rw [← mul_assoc]; exact Ideal.mul_mem_right _ I (hmem i 2)

/-! ### Section 3: Explicit minimal free resolution of `R / I` -/

noncomputable def d1 : (Fin 6 → R) →ₗ[R] R where
  toFun v := v 0 * x ^ 2 + v 1 * (x * y) + v 2 * (x * z) +
             v 3 * y ^ 2 + v 4 * (y * z) + v 5 * z ^ 2
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

noncomputable def d2 : (Fin 8 → R) →ₗ[R] (Fin 6 → R) where
  toFun w := ![
    y * w 0 + z * w 1,
    -x * w 0 + z * w 2 + y * w 3 + z * w 4,
    -x * w 1 - y * w 2 + z * w 5,
    -x * w 3 + z * w 6,
    -x * w 4 - y * w 6 + z * w 7,
    -x * w 5 - y * w 7
  ]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by funext i; fin_cases i <;> simp <;> ring

noncomputable def d3 : (Fin 3 → R) →ₗ[R] (Fin 8 → R) where
  toFun a := ![
    z * a 0,
    -y * a 0,
    x * a 0 + z * a 2,
    z * a 1,
    -y * a 1 - z * a 2,
    y * a 2,
    x * a 1,
    -x * a 2
  ]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by funext i; fin_cases i <;> simp <;> ring

lemma range_d1_eq_I : LinearMap.range d1 = I := by
  ext f
  simp only [LinearMap.mem_range, I]
  constructor
  · rintro ⟨v, rfl⟩
    change v 0 * x ^ 2 + v 1 * (x * y) + v 2 * (x * z) +
           v 3 * y ^ 2 + v 4 * (y * z) + v 5 * z ^ 2 ∈ _
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨![1, 0, 0, 0, 0, 0], by simp [d1]⟩
      · exact ⟨![0, 1, 0, 0, 0, 0], by simp [d1]⟩
      · exact ⟨![0, 0, 1, 0, 0, 0], by simp [d1]⟩
      · exact ⟨![0, 0, 0, 1, 0, 0], by simp [d1]⟩
      · exact ⟨![0, 0, 0, 0, 1, 0], by simp [d1]⟩
      · exact ⟨![0, 0, 0, 0, 0, 1], by simp [d1]⟩
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, map_add d1 u v⟩
    · rintro r _ _ ⟨u, rfl⟩; exact ⟨r • u, map_smul d1 r u⟩

lemma d1_d2 (w : Fin 8 → R) : d1 (d2 w) = 0 := by
  change (y * w 0 + z * w 1) * x ^ 2 +
    (-x * w 0 + z * w 2 + y * w 3 + z * w 4) * (x * y) +
    (-x * w 1 - y * w 2 + z * w 5) * (x * z) +
    (-x * w 3 + z * w 6) * y ^ 2 +
    (-x * w 4 - y * w 6 + z * w 7) * (y * z) +
    (-x * w 5 - y * w 7) * z ^ 2 = 0
  ring

lemma d2_d3 (a : Fin 3 → R) : d2 (d3 a) = 0 := by
  funext i
  fin_cases i <;> simp [d2, d3] <;> ring

lemma d3_injective : Function.Injective d3 := by
  intro a b hab
  have h0 : z * a 0 = z * b 0 := congr_fun hab 0
  have h3 : z * a 1 = z * b 1 := congr_fun hab 3
  have h5 : y * a 2 = y * b 2 := congr_fun hab 5
  funext i
  fin_cases i
  · exact X_mul_cancel 2 h0
  · exact X_mul_cancel 2 h3
  · exact X_mul_cancel 1 h5

lemma range_d3_eq_ker_d2 : LinearMap.range d3 = LinearMap.ker d2 := by
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨a, rfl⟩; exact d2_d3 a
  · intro hw
    have h0 : y * w 0 + z * w 1 = 0 := congr_fun hw 0
    have h2 : -x * w 1 - y * w 2 + z * w 5 = 0 := congr_fun hw 2
    have h3 : -x * w 3 + z * w 6 = 0 := congr_fun hw 3
    have h4 : -x * w 4 - y * w 6 + z * w 7 = 0 := congr_fun hw 4
    have h5 : -x * w 5 - y * w 7 = 0 := congr_fun hw 5
    have eq0 : y * w 0 = z * (-w 1) := by linear_combination h0
    obtain ⟨a0, hw0, hw1'⟩ := dvd_X_of_mul_X_eq (by decide : (1 : Fin 3) ≠ 2) eq0
    have hw1 : w 1 = -y * a0 := by linear_combination -hw1'
    have eq3 : x * w 3 = z * w 6 := by linear_combination -h3
    obtain ⟨a1, hw3, hw6⟩ := dvd_X_of_mul_X_eq (by decide : (0 : Fin 3) ≠ 2) eq3
    have eq5 : x * w 5 = y * (-w 7) := by linear_combination -h5
    obtain ⟨a2, hw5, hw7'⟩ := dvd_X_of_mul_X_eq (by decide : (0 : Fin 3) ≠ 1) eq5
    have hw7 : w 7 = -x * a2 := by linear_combination -hw7'
    have hw2 : w 2 = x * a0 + z * a2 := by
      apply X_mul_cancel 1
      linear_combination -h2 - x * hw1 + z * hw5
    have hw4 : w 4 = -y * a1 - z * a2 := by
      apply X_mul_cancel 0
      linear_combination -h4 - y * hw6 + z * hw7
    refine ⟨![a0, a1, a2], ?_⟩
    funext i
    fin_cases i
    · exact hw0.symm
    · exact hw1.symm
    · exact hw2.symm
    · exact hw3.symm
    · exact hw4.symm
    · exact hw5.symm
    · exact hw6.symm
    · exact hw7.symm

lemma range_d2_eq_ker_d1 : LinearMap.range d2 = LinearMap.ker d1 := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, rfl⟩; exact d1_d2 w
  · intro hv
    let q3 := shift 0 (v 3)
    let q4 := shift 0 (v 4)
    let q5 := shift 0 (v 5)
    let r3 := evalZero 0 (v 3)
    let r4 := evalZero 0 (v 4)
    let r5 := evalZero 0 (v 5)
    have hv3 : r3 + x * q3 = v 3 := evalZero_add_X_mul_shift 0 (v 3)
    have hv4 : r4 + x * q4 = v 4 := evalZero_add_X_mul_shift 0 (v 4)
    have hv5 : r5 + x * q5 = v 5 := evalZero_add_X_mul_shift 0 (v 5)
    have h_ev0 : evalZero 0 (r3 * y ^ 2 + r4 * (y * z) + r5 * z ^ 2) =
        r3 * y ^ 2 + r4 * (y * z) + r5 * z ^ 2 := by
      ext n
      rw [coeff_evalZero]
      split_ifs with hn
      · rfl
      · symm
        have hzero : ∀ (r : R) (a b : Fin 3), a ≠ 0 → b ≠ 0 →
            coeff n (evalZero 0 r * (X a * X b)) = 0 := by
          intro r a b ha hb
          rw [mul_comm, mul_assoc, coeff_X_mul_eq]
          split_ifs with h1
          · rw [coeff_X_mul_eq]
            split_ifs with h2
            · rw [coeff_evalZero]
              have hne0 : (n - Finsupp.single a (1 : ℕ) - Finsupp.single b (1 : ℕ)) 0 ≠ 0 := by
                rw [Finsupp.tsub_apply, Finsupp.tsub_apply,
                  Finsupp.single_eq_of_ne ha.symm, Finsupp.single_eq_of_ne hb.symm, Nat.sub_zero, Nat.sub_zero]
                exact hn
              rw [if_neg hne0]
            · rfl
          · rfl
        rw [map_add, map_add, pow_two, pow_two]
        rw [hzero (v 3) 1 1 (by decide) (by decide),
            hzero (v 4) 1 2 (by decide) (by decide),
            hzero (v 5) 2 2 (by decide) (by decide), add_zero, add_zero]
    have h_dvd_x : r3 * y ^ 2 + r4 * (y * z) + r5 * z ^ 2 =
        x * (-(v 0 * x + v 1 * y + v 2 * z + q3 * y ^ 2 + q4 * (y * z) + q5 * z ^ 2)) := by
      change v 0 * x ^ 2 + v 1 * (x * y) + v 2 * (x * z) +
             v 3 * y ^ 2 + v 4 * (y * z) + v 5 * z ^ 2 = 0 at hv
      linear_combination hv + hv3 * y ^ 2 + hv4 * (y * z) + hv5 * z ^ 2
    have ⟨hr_zero, hx_zero⟩ := X_mul_eq_of_evalZero_eq 0 h_ev0 h_dvd_x
    have hz_dvd_r3 : ∃ w6 : R, r3 = z * w6 := by
      have : y * (r3 * y) = z * (-(r4 * y + r5 * z)) := by linear_combination hr_zero
      obtain ⟨t, ht, _⟩ := dvd_X_of_mul_X_eq (by decide : (1 : Fin 3) ≠ 2) this
      have : y * r3 = z * t := by linear_combination ht
      obtain ⟨w6, hw6, _⟩ := dvd_X_of_mul_X_eq (by decide : (1 : Fin 3) ≠ 2) this
      exact ⟨w6, hw6⟩
    obtain ⟨w6, hw6⟩ := hz_dvd_r3
    have hy_dvd_r5 : ∃ w7 : R, r5 = -y * w7 := by
      have : z * (r5 * z) = y * (-(r3 * y + r4 * z)) := by linear_combination hr_zero
      obtain ⟨t, ht, _⟩ := dvd_X_of_mul_X_eq (by decide : (2 : Fin 3) ≠ 1) this
      have : z * r5 = y * t := by linear_combination ht
      obtain ⟨u, hu, _⟩ := dvd_X_of_mul_X_eq (by decide : (2 : Fin 3) ≠ 1) this
      exact ⟨-u, by linear_combination hu⟩
    obtain ⟨w7, hw7⟩ := hy_dvd_r5
    have hr4 : r4 = -y * w6 + z * w7 := by
      apply X_mul_cancel 1
      apply X_mul_cancel 2
      linear_combination hr_zero - hw6 * y ^ 2 - hw7 * z ^ 2
    let u1 := v 1 + y * q3 + z * q4
    let u2 := v 2 + z * q5
    have hu_eq : v 0 * x + u1 * y + u2 * z = 0 := by
      have h1 : v 0 * x + v 1 * y + v 2 * z + q3 * y ^ 2 + q4 * (y * z) + q5 * z ^ 2 = 0 := by
        linear_combination -hx_zero
      change v 0 * x + (v 1 + y * q3 + z * q4) * y + (v 2 + z * q5) * z = 0
      linear_combination h1
    let p1 := shift 0 u1
    let p2 := shift 0 u2
    let s1 := evalZero 0 u1
    let s2 := evalZero 0 u2
    have hu1 : s1 + x * p1 = u1 := evalZero_add_X_mul_shift 0 u1
    have hu2 : s2 + x * p2 = u2 := evalZero_add_X_mul_shift 0 u2
    have hs_ev0 : evalZero 0 (s1 * y + s2 * z) = s1 * y + s2 * z := by
      ext n
      rw [coeff_evalZero]
      split_ifs with hn
      · rfl
      · symm
        have hzero : ∀ (r : R) (a : Fin 3), a ≠ 0 → coeff n (evalZero 0 r * X a) = 0 := by
          intro r a ha
          rw [mul_comm, coeff_X_mul_eq]
          split_ifs with h1
          · rw [coeff_evalZero]
            have hne0 : (n - Finsupp.single a (1 : ℕ)) 0 ≠ 0 := by
              rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne ha.symm, Nat.sub_zero]
              exact hn
            rw [if_neg hne0]
          · rfl
        rw [map_add, hzero u1 1 (by decide), hzero u2 2 (by decide), add_zero]
    have hs_dvd : s1 * y + s2 * z = x * (-(v 0 + p1 * y + p2 * z)) := by
      linear_combination hu_eq + hu1 * y + hu2 * z
    have ⟨hs_zero, hp_zero⟩ := X_mul_eq_of_evalZero_eq 0 hs_ev0 hs_dvd
    have eqs : y * s1 = z * (-s2) := by linear_combination hs_zero
    obtain ⟨w2, hw2, hs2'⟩ := dvd_X_of_mul_X_eq (by decide : (1 : Fin 3) ≠ 2) eqs
    have hs2 : s2 = -y * w2 := by linear_combination -hs2'
    refine ⟨![-p1, -p2, w2, -q3, -q4, -q5, w6, w7], ?_⟩
    funext i
    fin_cases i
    · change y * (-p1) + z * (-p2) = v 0
      linear_combination hp_zero
    · change -x * (-p1) + z * w2 + y * (-q3) + z * (-q4) = v 1
      linear_combination hu1 - hw2
    · change -x * (-p2) - y * w2 + z * (-q5) = v 2
      linear_combination hu2 - hs2
    · change -x * (-q3) + z * w6 = v 3
      linear_combination hv3 - hw6
    · change -x * (-q4) - y * w6 + z * w7 = v 4
      linear_combination hv4 - hr4
    · change -x * (-q5) - y * w7 = v 5
      linear_combination hv5 - hw7

lemma d1_mem_maxId (v : Fin 6 → R) : d1 v ∈ maxId := by
  rw [mem_maxId_iff]
  exact coeff_zero_of_mem_I (range_d1_eq_I ▸ ⟨v, rfl⟩)

lemma d2_mem_maxId (w : Fin 8 → R) (i : Fin 6) : d2 w i ∈ maxId := by
  rw [mem_maxId_iff]
  fin_cases i <;> simp [d2, constantCoeff_X]

lemma d3_mem_maxId (a : Fin 3 → R) (i : Fin 8) : d3 a i ∈ maxId := by
  rw [mem_maxId_iff]
  fin_cases i <;> simp [d3, constantCoeff_X]

lemma I_hasMinimalFreeResolution3OfType3 : HasMinimalFreeResolution3OfType R I 3 :=
  ⟨6, 8, d1, d2, d3, d3_injective, range_d3_eq_ker_d2, range_d2_eq_ker_d1,
    range_d1_eq_I, d1_mem_maxId, d2_mem_maxId, d3_mem_maxId⟩

/-! ### Section 4: Regular sequences and `HasGrade3 R I` -/

lemma isSMulRegular_quot_iff (K : Ideal R) (r : R) :
    IsSMulRegular (R ⧸ (K • (⊤ : Submodule R R))) r ↔ ∀ u : R, r * u ∈ K → u ∈ K := by
  have hK : (K • (⊤ : Submodule R R)) = K := Ideal.mul_top K
  rw [hK]
  constructor
  · intro hreg u hu
    have h0 : r • (Ideal.Quotient.mk K u) = r • (0 : R ⧸ K) := by
      rw [smul_zero]
      change Ideal.Quotient.mk K (r * u) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
    have h1 := hreg h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · intro h x1 x2 h12
    obtain ⟨u1, rfl⟩ := Ideal.Quotient.mk_surjective x1
    obtain ⟨u2, rfl⟩ := Ideal.Quotient.mk_surjective x2
    have hsub : Ideal.Quotient.mk K (r * (u1 - u2)) = 0 := by
      rw [mul_sub, map_sub]
      exact sub_eq_zero.mpr h12
    have hmem : u1 - u2 ∈ K := h (u1 - u2) (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
    exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)

lemma mem_span_x2_iff (f : R) :
    f ∈ Ideal.span ({x ^ 2} : Set R) ↔ ∀ n : Fin 3 →₀ ℕ, n 0 < 2 → coeff n f = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ n hn
    rw [coeff_X_pow_mul_eq]
    have : ¬ 2 ≤ n 0 := by omega
    simp [this]
  · intro h
    let g : R := fun n => coeff (n + Finsupp.single 0 2) f
    refine ⟨g, ?_⟩
    ext n
    rw [coeff_X_pow_mul_eq]
    by_cases h2 : 2 ≤ n 0
    · rw [if_pos h2]
      have hadd : n - Finsupp.single 0 2 + Finsupp.single 0 2 = n :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)
      change coeff n f = coeff (n - Finsupp.single 0 2 + Finsupp.single 0 2) f
      rw [hadd]
    · rw [if_neg h2]
      exact h n (by omega)

lemma mem_span_x2_y2_iff (f : R) :
    f ∈ Ideal.span ({x ^ 2, y ^ 2} : Set R) ↔
      ∀ n : Fin 3 →₀ ℕ, n 0 < 2 → n 1 < 2 → coeff n f = 0 := by
  constructor
  · intro hf n h0 h1
    rw [Ideal.mem_span_pair] at hf
    obtain ⟨a, b, rfl⟩ := hf
    rw [map_add, mul_comm a (x ^ 2), mul_comm b (y ^ 2),
      coeff_X_pow_mul_eq, coeff_X_pow_mul_eq]
    have hn0 : ¬ 2 ≤ n 0 := by omega
    have hn1 : ¬ 2 ≤ n 1 := by omega
    simp [hn0, hn1]
  · intro h
    let g0 : R := fun n => coeff (n + Finsupp.single 0 2) f
    let r := f - x ^ 2 * g0
    have hr0 : ∀ n : Fin 3 →₀ ℕ, 2 ≤ n 0 → coeff n r = 0 := by
      intro n hn
      simp only [r, map_sub, coeff_X_pow_mul_eq, if_pos hn]
      have hadd : n - Finsupp.single 0 2 + Finsupp.single 0 2 = n :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hn)
      change coeff n f - coeff (n - Finsupp.single 0 2 + Finsupp.single 0 2) f = 0
      rw [hadd, sub_self]
    have hr1 : ∀ n : Fin 3 →₀ ℕ, n 1 < 2 → coeff n r = 0 := by
      intro n hn1
      by_cases hn0 : 2 ≤ n 0
      · exact hr0 n hn0
      · simp only [r, map_sub, coeff_X_pow_mul_eq, if_neg hn0, sub_zero]
        exact h n (by omega) hn1
    let g1 : R := fun n => coeff (n + Finsupp.single 1 2) r
    have hrg1 : r = y ^ 2 * g1 := by
      ext n
      rw [coeff_X_pow_mul_eq]
      by_cases h2 : 2 ≤ n 1
      · rw [if_pos h2]
        have hadd : n - Finsupp.single 1 2 + Finsupp.single 1 2 = n :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h2)
        change coeff n r = coeff (n - Finsupp.single 1 2 + Finsupp.single 1 2) r
        rw [hadd]
      · rw [if_neg h2]
        exact hr1 n (by omega)
    have hf_eq : f = x ^ 2 * g0 + y ^ 2 * g1 := by linear_combination hrg1
    rw [hf_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

lemma isRegular_x2_y2_z2 : RingTheory.Sequence.IsRegular R [x ^ 2, y ^ 2, z ^ 2] := by
  refine ⟨⟨?_⟩, ?_⟩
  · intro i hi
    have hi3 : i < 3 := hi
    interval_cases i
    · rw [isSMulRegular_quot_iff]
      intro u hu
      simp only [List.take_zero, Ideal.ofList_nil, Submodule.mem_bot] at hu ⊢
      change x ^ 2 * u = 0 at hu
      exact X_pow_mul_cancel 0 2 (by rw [mul_zero]; exact hu)
    · rw [isSMulRegular_quot_iff]
      intro u hu
      have hof : Ideal.ofList ([x ^ 2, y ^ 2, z ^ 2].take 1) = Ideal.span ({x ^ 2} : Set R) := by
        simp [Ideal.ofList]
      rw [hof, mem_span_x2_iff] at hu ⊢
      intro n hn0
      have h1 : coeff (n + Finsupp.single 1 2) (y ^ 2 * u) = 0 :=
        hu (n + Finsupp.single 1 2) (by simp [hn0])
      rw [coeff_X_pow_mul_eq] at h1
      have hle : 2 ≤ (n + Finsupp.single (1 : Fin 3) (2 : ℕ)) 1 := by simp
      rw [if_pos hle, add_tsub_cancel_right] at h1
      exact h1
    · rw [isSMulRegular_quot_iff]
      intro u hu
      have hof : Ideal.ofList ([x ^ 2, y ^ 2, z ^ 2].take 2) = Ideal.span ({x ^ 2, y ^ 2} : Set R) := by
        dsimp; rw [Ideal.ofList]; congr 1; ext r; simp
      rw [hof, mem_span_x2_y2_iff] at hu ⊢
      intro n hn0 hn1
      have h1 : coeff (n + Finsupp.single 2 2) (z ^ 2 * u) = 0 :=
        hu (n + Finsupp.single 2 2) (by simp [hn0]) (by simp [hn1])
      rw [coeff_X_pow_mul_eq] at h1
      have hle : 2 ≤ (n + Finsupp.single (2 : Fin 3) (2 : ℕ)) 2 := by simp
      rw [if_pos hle, add_tsub_cancel_right] at h1
      exact h1
  · intro htop
    have h1 : (1 : R) ∈ Ideal.ofList [x ^ 2, y ^ 2, z ^ 2] • (⊤ : Submodule R R) := by
      rw [← htop]; trivial
    change (1 : R) ∈ Ideal.ofList [x ^ 2, y ^ 2, z ^ 2] * (⊤ : Ideal R) at h1
    rw [Ideal.mul_top] at h1
    have hle : Ideal.ofList [x ^ 2, y ^ 2, z ^ 2] ≤ I := by
      rw [Ideal.ofList, Ideal.span_le]
      intro r hr
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact Ideal.subset_span (by simp)
    have hc := coeff_zero_of_mem_I (hle h1)
    rw [constantCoeff_one] at hc
    exact one_ne_zero hc

/-- Build a chain homotopy on the resolution `F` for multiplication by `g ∈ I`. -/
lemma F_mul_homotopy {g : R} (hg : g ∈ I) :
    ∃ (s0 : R →ₗ[R] (Fin 6 → R))
      (s1 : (Fin 6 → R) →ₗ[R] (Fin 8 → R))
      (s2 : (Fin 8 → R) →ₗ[R] (Fin 3 → R)),
      (∀ r, d1 (s0 r) = g * r) ∧
      (∀ v, d2 (s1 v) + s0 (d1 v) = g • v) ∧
      (∀ w, d3 (s2 w) + s1 (d2 w) = g • w) ∧
      (∀ a, s2 (d3 a) = g • a) := by
  have h0 : ∃ v0 : Fin 6 → R, d1 v0 = g := by
    rw [← range_d1_eq_I] at hg; exact hg
  obtain ⟨v0, hv0⟩ := h0
  let s0 : R →ₗ[R] (Fin 6 → R) :=
    { toFun := fun r => r • v0
      map_add' := fun r1 r2 => add_smul r1 r2 v0
      map_smul' := fun c r => by simp [mul_smul] }
  have hs0 : ∀ r, d1 (s0 r) = g * r := fun r => by
    change d1 (r • v0) = g * r
    rw [map_smul, hv0, smul_eq_mul, mul_comm]
  have h1_ex : ∀ i : Fin 6, ∃ w : Fin 8 → R, d2 w = g • Pi.single i 1 - s0 (d1 (Pi.single i 1)) := by
    intro i
    have hker : g • Pi.single i 1 - s0 (d1 (Pi.single i 1)) ∈ LinearMap.ker d1 := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hs0, smul_eq_mul, sub_self]
    rw [← range_d2_eq_ker_d1] at hker
    exact hker
  choose w1 hw1 using h1_ex
  let s1 : (Fin 6 → R) →ₗ[R] (Fin 8 → R) :=
    { toFun := fun v => ∑ i : Fin 6, v i • w1 i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [mul_smul, Finset.smul_sum] }
  have hs1_basis : ∀ i : Fin 6, s1 (Pi.single i 1) = w1 i := by
    intro i
    change ∑ k : Fin 6, (Pi.single i (1 : R) : Fin 6 → R) k • w1 k = w1 i
    simp [Pi.single_apply]
  have hs1 : ∀ v, d2 (s1 v) + s0 (d1 v) = g • v := by
    intro v
    have hv_dec : v = ∑ i : Fin 6, v i • Pi.single i (1 : R) :=
      funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_dec]
    conv_rhs => rw [hv_dec]
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs1_basis i, ← smul_add, hw1 i, sub_add_cancel, smul_comm]
  have h2_ex : ∀ i : Fin 8, ∃ a : Fin 3 → R, d3 a = g • Pi.single i 1 - s1 (d2 (Pi.single i 1)) := by
    intro i
    have hker : g • Pi.single i 1 - s1 (d2 (Pi.single i 1)) ∈ LinearMap.ker d2 := by
      rw [LinearMap.mem_ker, map_sub, map_smul]
      have h1i := hs1 (d2 (Pi.single i 1))
      rw [d1_d2, map_zero, add_zero] at h1i
      rw [h1i, sub_self]
    rw [← range_d3_eq_ker_d2] at hker
    exact hker
  choose a2 ha2 using h2_ex
  let s2 : (Fin 8 → R) →ₗ[R] (Fin 3 → R) :=
    { toFun := fun w => ∑ i : Fin 8, w i • a2 i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_smul, Finset.smul_sum] }
  have hs2_basis : ∀ i : Fin 8, s2 (Pi.single i 1) = a2 i := by
    intro i
    change ∑ k : Fin 8, (Pi.single i (1 : R) : Fin 8 → R) k • a2 k = a2 i
    simp [Pi.single_apply]
  have hs2 : ∀ w, d3 (s2 w) + s1 (d2 w) = g • w := by
    intro w
    have hw_dec : w = ∑ i : Fin 8, w i • Pi.single i (1 : R) :=
      funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw_dec]
    conv_rhs => rw [hw_dec]
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs2_basis i, ← smul_add, ha2 i, sub_add_cancel, smul_comm]
  have hs23 : ∀ a, s2 (d3 a) = g • a := by
    intro a
    apply d3_injective
    have h := hs2 (d3 a)
    rw [d2_d3, map_zero, add_zero] at h
    rw [map_smul]
    exact h
  exact ⟨s0, s1, s2, hs0, hs1, hs2, hs23⟩

/-- Linear map factorization helper: if every basis image lies in `(a, b)`, decompose as `a • p + b • q`. -/
lemma linearMap_factor_pair {n : ℕ} (a b : R) (g : (Fin n → R) →ₗ[R] R)
    (hg : ∀ i : Fin n, g (Pi.single i 1) ∈ Ideal.span ({a, b} : Set R)) :
    ∃ (p q : (Fin n → R) →ₗ[R] R), ∀ v, g v = a * p v + b * q v := by
  have hex : ∀ i : Fin n, ∃ c d : R, g (Pi.single i 1) = a * c + b * d := by
    intro i
    have hi := hg i
    rw [Ideal.mem_span_pair] at hi
    obtain ⟨c, d, hcd⟩ := hi
    exact ⟨c, d, by linear_combination -hcd⟩
  choose c d hcd using hex
  let p : (Fin n → R) →ₗ[R] R :=
    { toFun := fun v => ∑ i : Fin n, v i * c i
      map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_assoc, Finset.mul_sum] }
  let q : (Fin n → R) →ₗ[R] R :=
    { toFun := fun v => ∑ i : Fin n, v i * d i
      map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_assoc, Finset.mul_sum] }
  refine ⟨p, q, fun v => ?_⟩
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) :=
    funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, p, q, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcd i]; ring

lemma linearMap_factor_single {n : ℕ} (a : R) (g : (Fin n → R) →ₗ[R] R)
    (hg : ∀ i : Fin n, g (Pi.single i 1) ∈ Ideal.span ({a} : Set R)) :
    ∃ (p : (Fin n → R) →ₗ[R] R), ∀ v, g v = a * p v := by
  have hex : ∀ i : Fin n, ∃ c : R, g (Pi.single i 1) = a * c := by
    intro i
    exact Ideal.mem_span_singleton.mp (hg i)
  choose c hc using hex
  let p : (Fin n → R) →ₗ[R] R :=
    { toFun := fun v => ∑ i : Fin n, v i * c i
      map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_assoc, Finset.mul_sum] }
  refine ⟨p, fun v => ?_⟩
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : R) :=
    funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, p, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc i]; ring

lemma mem_span_triple_iff (a b c r : R) :
    r ∈ Ideal.span ({a, b, c} : Set R) ↔ ∃ u v w : R, r = a * u + b * v + c * w := by
  constructor
  · intro hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by ring⟩
      · exact ⟨0, 1, 0, by ring⟩
      · exact ⟨0, 0, 1, by ring⟩
    · exact ⟨0, 0, 0, by ring⟩
    · rintro _ _ _ _ ⟨u1, v1, w1, rfl⟩ ⟨u2, v2, w2, rfl⟩
      exact ⟨u1 + u2, v1 + v2, w1 + w2, by ring⟩
    · rintro t _ _ ⟨u, v, w, rfl⟩
      exact ⟨t * u, t * v, t * w, by ring⟩
  · rintro ⟨u, v, w, rfl⟩
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

lemma no_regular_seq4_in_I (rs : List R) (hlen : rs.length = 4)
    (hmem : ∀ r ∈ rs, r ∈ I) (hreg : RingTheory.Sequence.IsRegular R rs) : False := by
  rcases rs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have haI : a ∈ I := hmem a (by simp)
  have hbI : b ∈ I := hmem b (by simp)
  have hcI : c ∈ I := hmem c (by simp)
  have hdI : d ∈ I := hmem d (by simp)
  -- Extract regularity conditions
  have ha_reg : ∀ u : R, a * u = 0 → u = 0 := by
    have h0 := (isSMulRegular_quot_iff _ _).mp (hreg.regular_mod_prev 0 (by simp))
    intro u hu
    simpa [Ideal.ofList_nil] using h0 u (by simpa [Ideal.ofList_nil] using hu)
  have hb_reg : ∀ u : R, b * u ∈ Ideal.span ({a} : Set R) → u ∈ Ideal.span ({a} : Set R) := by
    have h1 := (isSMulRegular_quot_iff _ _).mp (hreg.regular_mod_prev 1 (by simp))
    have hof : Ideal.ofList ([a, b, c, d].take 1) = Ideal.span ({a} : Set R) := by simp [Ideal.ofList]
    rw [hof] at h1; exact h1
  have hc_reg : ∀ u : R, c * u ∈ Ideal.span ({a, b} : Set R) → u ∈ Ideal.span ({a, b} : Set R) := by
    have h2 := (isSMulRegular_quot_iff _ _).mp (hreg.regular_mod_prev 2 (by simp))
    have hof : Ideal.ofList ([a, b, c, d].take 2) = Ideal.span ({a, b} : Set R) := by
      dsimp; rw [Ideal.ofList]; congr 1; ext r; simp
    rw [hof] at h2; exact h2
  have hd_reg : ∀ u : R, d * u ∈ Ideal.span ({a, b, c} : Set R) → u ∈ Ideal.span ({a, b, c} : Set R) := by
    have h3 := (isSMulRegular_quot_iff _ _).mp (hreg.regular_mod_prev 3 (by simp))
    have hof : Ideal.ofList ([a, b, c, d].take 3) = Ideal.span ({a, b, c} : Set R) := by
      dsimp; rw [Ideal.ofList]; congr 1; ext r; simp
    rw [hof] at h3; exact h3
  -- Build chain homotopies for a, b, c, d on F
  obtain ⟨_, _, s2a, _, _, _, hs23a⟩ := F_mul_homotopy haI
  obtain ⟨_, s1b, s2b, _, _, hs2b, _⟩ := F_mul_homotopy hbI
  obtain ⟨s0c, s1c, _, _, hs1c, _, _⟩ := F_mul_homotopy hcI
  obtain ⟨s0d, _, _, hs0d, _, _, _⟩ := F_mul_homotopy hdI
  -- 4-step Rees cancellation on f = (· 0) : (Fin 3 → R) →ₗ[R] R
  let f : (Fin 3 → R) →ₗ[R] R := LinearMap.proj 0
  let g1 : (Fin 8 → R) →ₗ[R] R := f.comp s2a
  have hg1 : ∀ u, a * f u = g1 (d3 u) := fun u => by
    change a * f u = f (s2a (d3 u))
    rw [hs23a, map_smul, smul_eq_mul]
  let g2 : (Fin 6 → R) →ₗ[R] R := g1.comp s1b
  have hg2 : ∀ w, b * g1 w - g2 (d2 w) = a * f (s2b w) := fun w => by
    have h := congr_arg g1 (hs2b w)
    rw [map_add, map_smul, smul_eq_mul, ← hg1 (s2b w)] at h
    change b * g1 w - g1 (s1b (d2 w)) = a * f (s2b w)
    linear_combination -h
  let g3 : R →ₗ[R] R := g2.comp s0c
  have hg3 : ∀ v, c * g2 v - g3 (d1 v) = b * g1 (s1c v) - a * f (s2b (s1c v)) := fun v => by
    have h := congr_arg g2 (hs1c v)
    rw [map_add, map_smul, smul_eq_mul] at h
    have h2 := hg2 (s1c v)
    change c * g2 v - g2 (s0c (d1 v)) = b * g1 (s1c v) - a * f (s2b (s1c v))
    linear_combination -h - h2
  -- Step d: d * g3 1 ∈ (a, b, c)
  have hd_mem : d * g3 1 ∈ Ideal.span ({a, b, c} : Set R) := by
    have h1 := hg3 (s0d 1)
    rw [hs0d 1, mul_one] at h1
    have h_eq : d * g3 1 = a * f (s2b (s1c (s0d 1))) + b * (-g1 (s1c (s0d 1))) + c * g2 (s0d 1) := by
      have hd3 : g3 d = d * g3 1 := by
        have := map_smul g3 d (1 : R)
        simpa [smul_eq_mul] using this
      linear_combination -h1 - hd3
    exact (mem_span_triple_iff a b c (d * g3 1)).mpr ⟨_, _, _, h_eq⟩
  obtain ⟨pa, pb, pc, hp⟩ := (mem_span_triple_iff a b c (g3 1)).mp (hd_reg _ hd_mem)
  -- Unwind c: (g2 - pc • d1) maps into (a, b)
  let g2' : (Fin 6 → R) →ₗ[R] R := g2 - pc • d1
  have hg2'_mem : ∀ i : Fin 6, g2' (Pi.single i 1) ∈ Ideal.span ({a, b} : Set R) := by
    intro i
    apply hc_reg
    have h1 := hg3 (Pi.single i 1)
    have hg3_val : g3 (d1 (Pi.single i 1)) = d1 (Pi.single i 1) * g3 1 := by
      have := map_smul g3 (d1 (Pi.single i 1)) (1 : R)
      simpa [smul_eq_mul] using this
    have h_eq : c * g2' (Pi.single i 1) =
        a * (pa * d1 (Pi.single i 1) - f (s2b (s1c (Pi.single i 1)))) +
        b * (pb * d1 (Pi.single i 1) + g1 (s1c (Pi.single i 1))) := by
      change c * (g2 (Pi.single i 1) - pc * d1 (Pi.single i 1)) = _
      linear_combination h1 + hg3_val + d1 (Pi.single i 1) * hp
    rw [h_eq, Ideal.mem_span_pair]
    exact ⟨pa * d1 (Pi.single i 1) - f (s2b (s1c (Pi.single i 1))),
           pb * d1 (Pi.single i 1) + g1 (s1c (Pi.single i 1)), by ring⟩
  obtain ⟨qa, qb, hq⟩ := linearMap_factor_pair a b g2' hg2'_mem
  -- Unwind b: (g1 - qb ∘ d2) maps into (a)
  let g1' : (Fin 8 → R) →ₗ[R] R := g1 - qb.comp d2
  have hg1'_mem : ∀ i : Fin 8, g1' (Pi.single i 1) ∈ Ideal.span ({a} : Set R) := by
    intro i
    apply hb_reg
    have h1 := hg2 (Pi.single i 1)
    have h2 := hq (d2 (Pi.single i 1))
    change g2 (d2 (Pi.single i 1)) - pc * d1 (d2 (Pi.single i 1)) =
      a * qa (d2 (Pi.single i 1)) + b * qb (d2 (Pi.single i 1)) at h2
    rw [d1_d2, mul_zero, sub_zero] at h2
    have h_eq : b * g1' (Pi.single i 1) =
        a * (f (s2b (Pi.single i 1)) + qa (d2 (Pi.single i 1))) := by
      change b * (g1 (Pi.single i 1) - qb (d2 (Pi.single i 1))) = _
      linear_combination h1 + h2
    rw [h_eq]
    exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := linearMap_factor_single a g1' hg1'_mem
  -- Unwind a: f = r ∘ d3
  have hf_eq : ∀ u, f u = r (d3 u) := by
    intro u
    have h1 := hg1 u
    have h2 := hr (d3 u)
    change g1 (d3 u) - qb (d2 (d3 u)) = a * r (d3 u) at h2
    rw [d2_d3, map_zero, sub_zero] at h2
    have h3 : a * (f u - r (d3 u)) = 0 := by linear_combination h1 + h2
    exact sub_eq_zero.mp (ha_reg _ h3)
  -- Contradiction at u = ![1, 0, 0]
  have h1 := hf_eq ![1, 0, 0]
  have hf1 : f ![1, 0, 0] = 1 := rfl
  rw [hf1] at h1
  -- Every coordinate of d3 ![1, 0, 0] is in maxId, so r (d3 ![1, 0, 0]) ∈ maxId
  have hmem_m : r (d3 ![1, 0, 0]) ∈ maxId := by
    have hdec : d3 ![1, 0, 0] = ∑ i : Fin 8, (d3 ![1, 0, 0] i) • Pi.single i (1 : R) :=
      funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
    rw [hdec, map_sum]
    refine Submodule.sum_mem maxId fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ maxId (d3_mem_maxId ![1, 0, 0] i)
  rw [← h1, mem_maxId_iff, constantCoeff_one] at hmem_m
  exact one_ne_zero hmem_m

lemma I_hasGrade3 : HasGrade3 R I := by
  refine ⟨?_, ?_, no_regular_seq4_in_I⟩
  · intro htop
    have h1 : (1 : R) ∈ I := by rw [htop]; trivial
    have hc := coeff_zero_of_mem_I h1
    rw [constantCoeff_one] at hc
    exact one_ne_zero hc
  · refine ⟨[x ^ 2, y ^ 2, z ^ 2], rfl, ?_, isRegular_x2_y2_z2⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Ideal.subset_span (by simp)

/-! ### Section 5: Koszul complex on `[a, b, c]`, mapping cone, and `ker π ⊆ maxId` -/

noncomputable def dK1 (a b c : R) : (Fin 3 → R) →ₗ[R] R where
  toFun v := a * v 0 + b * v 1 + c * v 2
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

noncomputable def dK2 (a b c : R) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun w := ![b * w 0 + c * w 1, -a * w 0 + c * w 2, -a * w 1 - b * w 2]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by funext i; fin_cases i <;> simp <;> ring

noncomputable def dK3 (a b c : R) : R →ₗ[R] (Fin 3 → R) where
  toFun t := ![c * t, -b * t, a * t]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by funext i; fin_cases i <;> simp <;> ring

lemma dK1_dK2 (a b c : R) (w : Fin 3 → R) : dK1 a b c (dK2 a b c w) = 0 := by
  change a * (b * w 0 + c * w 1) + b * (-a * w 0 + c * w 2) + c * (-a * w 1 - b * w 2) = 0
  ring

lemma dK2_dK3 (a b c : R) (t : R) : dK2 a b c (dK3 a b c t) = 0 := by
  funext i
  fin_cases i <;> simp [dK2, dK3] <;> ring

lemma range_dK1_eq (a b c : R) : LinearMap.range (dK1 a b c) = Ideal.span ({a, b, c} : Set R) := by
  ext r
  rw [LinearMap.mem_range, mem_span_triple_iff]
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v 0, v 1, v 2, rfl⟩
  · rintro ⟨u, v, w, rfl⟩; exact ⟨![u, v, w], by simp [dK1]⟩

lemma koszul_exact (a b c : R)
    (ha : ∀ u : R, a * u = 0 → u = 0)
    (hb : ∀ u : R, b * u ∈ Ideal.span ({a} : Set R) → u ∈ Ideal.span ({a} : Set R))
    (hc : ∀ u : R, c * u ∈ Ideal.span ({a, b} : Set R) → u ∈ Ideal.span ({a, b} : Set R)) :
    Function.Injective (dK3 a b c) ∧
    LinearMap.range (dK3 a b c) = LinearMap.ker (dK2 a b c) ∧
    LinearMap.range (dK2 a b c) = LinearMap.ker (dK1 a b c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t1 t2 h
    have h2 : a * t1 = a * t2 := congr_fun h 2
    exact sub_eq_zero.mp (ha (t1 - t2) (by linear_combination h2))
  · ext w
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨t, rfl⟩; exact dK2_dK3 a b c t
    · intro hw
      have h0 : b * w 0 + c * w 1 = 0 := congr_fun hw 0
      have h1 : -a * w 0 + c * w 2 = 0 := congr_fun hw 1
      have h2 : -a * w 1 - b * w 2 = 0 := congr_fun hw 2
      have hcw2 : c * w 2 ∈ Ideal.span ({a, b} : Set R) := by
        rw [Ideal.mem_span_pair]
        exact ⟨w 0, 0, by linear_combination -h1⟩
      obtain ⟨t, u, htu⟩ := Ideal.mem_span_pair.mp (hc (w 2) hcw2)
      -- w 2 = t * a + u * b
      have hbu : b * (b * u) ∈ Ideal.span ({a} : Set R) := by
        rw [Ideal.mem_span_singleton]
        exact ⟨-(w 1 + b * t), by linear_combination -h2 + b * htu⟩
      have hu1 : b * u ∈ Ideal.span ({a} : Set R) := hb (b * u) hbu
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hb u hu1)
      -- u = a * v, so w 2 = a * (t + b * v)
      let t' := t + b * v
      have hw2 : w 2 = a * t' := by linear_combination -htu + b * hv
      have hw0 : w 0 = c * t' := by
        have : a * (w 0 - c * t') = 0 := by linear_combination -h1 + c * hw2
        exact sub_eq_zero.mp (ha _ this)
      have hw1 : w 1 = -b * t' := by
        have : a * (w 1 + b * t') = 0 := by linear_combination -h2 - b * hw2
        linear_combination ha _ this
      refine ⟨t', ?_⟩
      funext i
      fin_cases i
      · exact hw0.symm
      · exact hw1.symm
      · exact hw2.symm
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, rfl⟩; exact dK1_dK2 a b c w
    · intro hv
      change a * v 0 + b * v 1 + c * v 2 = 0 at hv
      have hcv2 : c * v 2 ∈ Ideal.span ({a, b} : Set R) := by
        rw [Ideal.mem_span_pair]
        exact ⟨-v 0, -v 1, by linear_combination -hv⟩
      obtain ⟨u1, u2, hu⟩ := Ideal.mem_span_pair.mp (hc (v 2) hcv2)
      -- v 2 = u1 * a + u2 * b; set w1 = -u1, w2 = -u2
      have hbv : b * (v 1 + c * u2) ∈ Ideal.span ({a} : Set R) := by
        rw [Ideal.mem_span_singleton]
        exact ⟨-(v 0 + c * u1), by linear_combination hv + c * hu⟩
      obtain ⟨w0, hw0⟩ := Ideal.mem_span_singleton.mp (hb _ hbv)
      -- v 1 + c * u2 = a * w0, so take w0' = -w0
      have hv0 : v 0 = b * (-w0) + c * (-u1) := by
        have : a * (v 0 + b * w0 + c * u1) = 0 := by linear_combination hv + c * hu - b * hw0
        linear_combination ha _ this
      refine ⟨![-w0, -u1, -u2], ?_⟩
      funext i
      fin_cases i
      · change b * (-w0) + c * (-u1) = v 0; exact hv0.symm
      · change -a * (-w0) + c * (-u2) = v 1; linear_combination -hw0
      · change -a * (-u1) - b * (-u2) = v 2; linear_combination hu

/-- Key vanishing lemma: for any `w : Fin 8 → R`, if `d2 w` has all coordinates in `I`,
then every coordinate of `w` lies in `maxId`. -/
lemma mem_maxId_of_d2_mem_I (w : Fin 8 → R) (hw : ∀ j : Fin 6, d2 w j ∈ I) :
    ∀ i : Fin 8, w i ∈ maxId := by
  let w0 : Fin 8 → R := fun i => C (constantCoeff (w i))
  let wm : Fin 8 → R := fun i => w i - w0 i
  have hwm : ∀ i : Fin 8, wm i ∈ maxId := fun i => by
    rw [mem_maxId_iff]
    simp [wm, w0]
  have hd2_wm : ∀ j : Fin 6, d2 wm j ∈ I := by
    intro j
    fin_cases j
    · change y * wm 0 + z * wm 1 ∈ I
      exact Ideal.add_mem I (mem_I_of_X_mul_mem_maxId 1 (hwm 0))
        (mem_I_of_X_mul_mem_maxId 2 (hwm 1))
    · change -x * wm 0 + z * wm 2 + y * wm 3 + z * wm 4 ∈ I
      refine Ideal.add_mem I (Ideal.add_mem I (Ideal.add_mem I ?_ ?_) ?_) ?_
      · rw [neg_mul]; exact Submodule.neg_mem I (mem_I_of_X_mul_mem_maxId 0 (hwm 0))
      · exact mem_I_of_X_mul_mem_maxId 2 (hwm 2)
      · exact mem_I_of_X_mul_mem_maxId 1 (hwm 3)
      · exact mem_I_of_X_mul_mem_maxId 2 (hwm 4)
    · change -x * wm 1 - y * wm 2 + z * wm 5 ∈ I
      refine Ideal.add_mem I (Ideal.sub_mem I ?_ (mem_I_of_X_mul_mem_maxId 1 (hwm 2)))
        (mem_I_of_X_mul_mem_maxId 2 (hwm 5))
      rw [neg_mul]; exact Submodule.neg_mem I (mem_I_of_X_mul_mem_maxId 0 (hwm 1))
    · change -x * wm 3 + z * wm 6 ∈ I
      refine Ideal.add_mem I ?_ (mem_I_of_X_mul_mem_maxId 2 (hwm 6))
      rw [neg_mul]; exact Submodule.neg_mem I (mem_I_of_X_mul_mem_maxId 0 (hwm 3))
    · change -x * wm 4 - y * wm 6 + z * wm 7 ∈ I
      refine Ideal.add_mem I (Ideal.sub_mem I ?_ (mem_I_of_X_mul_mem_maxId 1 (hwm 6)))
        (mem_I_of_X_mul_mem_maxId 2 (hwm 7))
      rw [neg_mul]; exact Submodule.neg_mem I (mem_I_of_X_mul_mem_maxId 0 (hwm 4))
    · change -x * wm 5 - y * wm 7 ∈ I
      refine Ideal.sub_mem I ?_ (mem_I_of_X_mul_mem_maxId 1 (hwm 7))
      rw [neg_mul]; exact Submodule.neg_mem I (mem_I_of_X_mul_mem_maxId 0 (hwm 5))
  have hd2_w0_mem : ∀ j : Fin 6, d2 w0 j ∈ I := by
    intro j
    have heq : w0 = w - wm := funext fun i => by simp [wm]
    rw [heq, map_sub, Pi.sub_apply]
    exact Ideal.sub_mem I (hw j) (hd2_wm j)
  -- Since w0 is constant and d2 has degree-1 homogeneous entries, d2 w0 ∈ I implies d2 w0 = 0
  have hd2_w0_zero : d2 w0 = 0 := by
    have hlin : ∀ (c0 c1 c2 : ℚ),
        x * C c0 + y * C c1 + z * C c2 ∈ I → c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
      intro c0 c1 c2 hmem
      have h0 := coeff_single_of_mem_I hmem 0
      have h1 := coeff_single_of_mem_I hmem 1
      have h2 := coeff_single_of_mem_I hmem 2
      have hx_c : ∀ (i j : Fin 3) (c : ℚ),
          coeff (Finsupp.single i 1) (X j * C c : R) = if i = j then c else 0 := by
        intro i j c
        rw [coeff_X_mul_eq]
        by_cases hij : i = j
        · subst hij; simp [coeff_zero_C]
        · simp [Finsupp.single_eq_of_ne (Ne.symm hij), hij]
      simp only [map_add, hx_c] at h0 h1 h2
      exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
    have hc_eq : ∀ (a0 a1 a2 : ℚ),
        x * C a0 + y * C a1 + z * C a2 ∈ I → x * C a0 + y * C a1 + z * C a2 = 0 := by
      intro a0 a1 a2 hmem
      obtain ⟨h0, h1, h2⟩ := hlin a0 a1 a2 hmem
      simp [h0, h1, h2]
    funext j
    have hj := hd2_w0_mem j
    fin_cases j
    · change y * w0 0 + z * w0 1 ∈ I at hj
      change y * w0 0 + z * w0 1 = 0
      have h' : x * C 0 + y * C (constantCoeff (w 0)) + z * C (constantCoeff (w 1)) ∈ I := by
        convert hj using 1; simp only [w0, map_zero]; ring
      have hz := hc_eq _ _ _ h'
      convert hz using 1; simp only [w0, map_zero]; ring
    · change -x * w0 0 + z * w0 2 + y * w0 3 + z * w0 4 ∈ I at hj
      change -x * w0 0 + z * w0 2 + y * w0 3 + z * w0 4 = 0
      have h' : x * C (-constantCoeff (w 0)) + y * C (constantCoeff (w 3)) +
          z * C (constantCoeff (w 2) + constantCoeff (w 4)) ∈ I := by
        convert hj using 1; simp only [w0, map_neg, map_add]; ring
      have hz := hc_eq _ _ _ h'
      convert hz using 1; simp only [w0, map_neg, map_add]; ring
    · change -x * w0 1 - y * w0 2 + z * w0 5 ∈ I at hj
      change -x * w0 1 - y * w0 2 + z * w0 5 = 0
      have h' : x * C (-constantCoeff (w 1)) + y * C (-constantCoeff (w 2)) +
          z * C (constantCoeff (w 5)) ∈ I := by
        convert hj using 1; simp only [w0, map_neg]; ring
      have hz := hc_eq _ _ _ h'
      convert hz using 1; simp only [w0, map_neg]; ring
    · change -x * w0 3 + z * w0 6 ∈ I at hj
      change -x * w0 3 + z * w0 6 = 0
      have h' : x * C (-constantCoeff (w 3)) + y * C 0 + z * C (constantCoeff (w 6)) ∈ I := by
        convert hj using 1; simp only [w0, map_neg, map_zero]; ring
      have hz := hc_eq _ _ _ h'
      convert hz using 1; simp only [w0, map_neg, map_zero]; ring
    · change -x * w0 4 - y * w0 6 + z * w0 7 ∈ I at hj
      change -x * w0 4 - y * w0 6 + z * w0 7 = 0
      have h' : x * C (-constantCoeff (w 4)) + y * C (-constantCoeff (w 6)) +
          z * C (constantCoeff (w 7)) ∈ I := by
        convert hj using 1; simp only [w0, map_neg]; ring
      have hz := hc_eq _ _ _ h'
      convert hz using 1; simp only [w0, map_neg]; ring
    · change -x * w0 5 - y * w0 7 ∈ I at hj
      change -x * w0 5 - y * w0 7 = 0
      have h' : x * C (-constantCoeff (w 5)) + y * C (-constantCoeff (w 7)) + z * C 0 ∈ I := by
        convert hj using 1; simp only [w0, map_neg, map_zero]; ring
      have hz := hc_eq _ _ _ h'
      convert hz using 1; simp only [w0, map_neg, map_zero]; ring
  have hker : w0 ∈ LinearMap.ker d2 := hd2_w0_zero
  rw [← range_d3_eq_ker_d2] at hker
  obtain ⟨u, hu⟩ := hker
  intro i
  rw [mem_maxId_iff]
  have hci : constantCoeff (w0 i) = constantCoeff (w i) := constantCoeff_C _
  rw [← hci, ← hu]
  exact (mem_maxId_iff _).mp (d3_mem_maxId u i)

/-- Step 1 & 2: Lift `id : R → R` to a chain map `φ : K(a, b, c) → F` and show every
entry of `φ2` lies in `maxId`. -/
lemma chain_map_K_to_F (a b c : R) (haI : a ∈ I) (hbI : b ∈ I) (hcI : c ∈ I) :
    ∃ (φ1 : (Fin 3 → R) →ₗ[R] (Fin 6 → R))
      (φ2 : (Fin 3 → R) →ₗ[R] (Fin 8 → R))
      (φ3 : R →ₗ[R] (Fin 3 → R)),
      (∀ p, d1 (φ1 p) = dK1 a b c p) ∧
      (∀ q, d2 (φ2 q) = φ1 (dK2 a b c q)) ∧
      (∀ t, d3 (φ3 t) = φ2 (dK3 a b c t)) ∧
      (∀ (q : Fin 3 → R) (j : Fin 8), φ2 q j ∈ maxId) := by
  have hphi1_ex : ∀ i : Fin 3, ∃ v : Fin 6 → R, d1 v = dK1 a b c (Pi.single i 1) := by
    intro i
    rw [← LinearMap.mem_range, range_d1_eq_I]
    fin_cases i
    · simpa [dK1] using haI
    · simpa [dK1] using hbI
    · simpa [dK1] using hcI
  choose v_phi1 hv_phi1 using hphi1_ex
  let φ1 : (Fin 3 → R) →ₗ[R] (Fin 6 → R) :=
    { toFun := fun p => ∑ i : Fin 3, p i • v_phi1 i
      map_add' := fun p q => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r p => by simp [mul_smul, Finset.smul_sum] }
  have hφ1_basis : ∀ i : Fin 3, φ1 (Pi.single i 1) = v_phi1 i := by
    intro i
    change ∑ k : Fin 3, (Pi.single i (1 : R) : Fin 3 → R) k • v_phi1 k = v_phi1 i
    simp [Pi.single_apply]
  have hφ1 : ∀ p, d1 (φ1 p) = dK1 a b c p := by
    intro p
    have hp : p = ∑ i : Fin 3, p i • Pi.single i (1 : R) :=
      funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hp]
    conv_rhs => rw [hp]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hφ1_basis i, hv_phi1 i]
  have hphi2_ex : ∀ i : Fin 3, ∃ w : Fin 8 → R, d2 w = φ1 (dK2 a b c (Pi.single i 1)) := by
    intro i
    have hker : φ1 (dK2 a b c (Pi.single i 1)) ∈ LinearMap.ker d1 := by
      rw [LinearMap.mem_ker, hφ1, dK1_dK2]
    rw [← range_d2_eq_ker_d1] at hker
    exact hker
  choose w_phi2 hw_phi2 using hphi2_ex
  let φ2 : (Fin 3 → R) →ₗ[R] (Fin 8 → R) :=
    { toFun := fun q => ∑ i : Fin 3, q i • w_phi2 i
      map_add' := fun p q => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r p => by simp [mul_smul, Finset.smul_sum] }
  have hφ2_basis : ∀ i : Fin 3, φ2 (Pi.single i 1) = w_phi2 i := by
    intro i
    change ∑ k : Fin 3, (Pi.single i (1 : R) : Fin 3 → R) k • w_phi2 k = w_phi2 i
    simp [Pi.single_apply]
  have hφ2 : ∀ q, d2 (φ2 q) = φ1 (dK2 a b c q) := by
    intro q
    have hq : q = ∑ i : Fin 3, q i • Pi.single i (1 : R) :=
      funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hq]
    conv_rhs => rw [hq]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hφ2_basis i, hw_phi2 i]
  have hphi3_ex : ∃ u : Fin 3 → R, d3 u = φ2 (dK3 a b c 1) := by
    have hker : φ2 (dK3 a b c 1) ∈ LinearMap.ker d2 := by
      rw [LinearMap.mem_ker, hφ2, dK2_dK3, map_zero]
    rw [← range_d3_eq_ker_d2] at hker
    exact hker
  obtain ⟨u_phi3, hu_phi3⟩ := hphi3_ex
  let φ3 : R →ₗ[R] (Fin 3 → R) :=
    { toFun := fun t => t • u_phi3
      map_add' := fun t1 t2 => add_smul t1 t2 u_phi3
      map_smul' := fun r t => by simp [mul_smul] }
  have hφ3 : ∀ t, d3 (φ3 t) = φ2 (dK3 a b c t) := fun t => by
    change d3 (t • u_phi3) = φ2 (dK3 a b c t)
    have ht : dK3 a b c t = t • dK3 a b c 1 := by
      simpa using map_smul (dK3 a b c) t (1 : R)
    rw [ht, map_smul, map_smul, hu_phi3]
  have hφ2_mem_maxId : ∀ (q : Fin 3 → R) (j : Fin 8), φ2 q j ∈ maxId := by
    intro q
    apply mem_maxId_of_d2_mem_I
    intro k
    rw [hφ2]
    have hdec : dK2 a b c q = ∑ i : Fin 3, (dK2 a b c q i) • Pi.single i (1 : R) :=
      funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
    rw [hdec, map_sum, Finset.sum_apply]
    refine Submodule.sum_mem I fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hentry : dK2 a b c q i ∈ I := by
      fin_cases i
      · change b * q 0 + c * q 1 ∈ I
        exact Ideal.add_mem I (Ideal.mul_mem_right _ I hbI) (Ideal.mul_mem_right _ I hcI)
      · change -a * q 0 + c * q 2 ∈ I
        exact Ideal.add_mem I (Ideal.mul_mem_right _ I (Submodule.neg_mem I haI))
          (Ideal.mul_mem_right _ I hcI)
      · change -a * q 1 - b * q 2 ∈ I
        exact Ideal.sub_mem I (Ideal.mul_mem_right _ I (Submodule.neg_mem I haI))
          (Ideal.mul_mem_right _ I hbI)
    exact Ideal.mul_mem_right _ I hentry
  exact ⟨φ1, φ2, φ3, hφ1, hφ2, hφ3, hφ2_mem_maxId⟩

/-- The Ferrand–Peskine–Szpiro presentation map `π : R^3 × R^3 → R` onto `J = ((a, b, c) : I)`. -/
noncomputable def colonPi (a b c : R) (φ3 : R →ₗ[R] (Fin 3 → R)) :
    ((Fin 3 → R) × (Fin 3 → R)) →ₗ[R] R where
  toFun p := (∑ i : Fin 3, p.1 i * φ3 1 i) + (∑ j : Fin 3, p.2 j * dK3 a b c 1 j)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum, mul_assoc]

/-- Step 3: `colonPi` maps `R^3 × R^3` onto `J = ((a, b, c) : I)`. -/
lemma colonPi_mem_and_surj (a b c : R)
    (φ1 : (Fin 3 → R) →ₗ[R] (Fin 6 → R))
    (φ2 : (Fin 3 → R) →ₗ[R] (Fin 8 → R))
    (φ3 : R →ₗ[R] (Fin 3 → R))
    (hφ1 : ∀ p, d1 (φ1 p) = dK1 a b c p)
    (hφ2 : ∀ q, d2 (φ2 q) = φ1 (dK2 a b c q))
    (hφ3 : ∀ t, d3 (φ3 t) = φ2 (dK3 a b c t))
    (hK3_inj : Function.Injective (dK3 a b c))
    (hK_ex2 : LinearMap.range (dK3 a b c) = LinearMap.ker (dK2 a b c))
    (hK_ex1 : LinearMap.range (dK2 a b c) = LinearMap.ker (dK1 a b c))
    (J : Ideal R)
    (hJ : ∀ r : R, r ∈ J ↔ ∀ u ∈ I, r * u ∈ Ideal.span ({a, b, c} : Set R)) :
    (∀ p, colonPi a b c φ3 p ∈ J) ∧ (∀ r ∈ J, ∃ p, colonPi a b c φ3 p = r) := by
  constructor
  · intro p
    rw [hJ]
    intro g hg
    obtain ⟨_, _, s2g, _, _, _, hs23g⟩ := F_mul_homotopy hg
    have hterm1 : (∑ i : Fin 3, p.1 i * φ3 1 i) * g ∈ Ideal.span ({a, b, c} : Set R) := by
      have heq : (∑ i : Fin 3, p.1 i * φ3 1 i) * g =
          ∑ i : Fin 3, p.1 i * s2g (φ2 (dK3 a b c 1)) i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hgi : s2g (φ2 (dK3 a b c 1)) i = g * φ3 1 i := by
          rw [← hφ3 1, hs23g]; rfl
        rw [hgi]; ring
      rw [heq]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hdec : dK3 a b c 1 = ∑ j : Fin 3, (dK3 a b c 1 j) • Pi.single j (1 : R) :=
        funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
      rw [hdec, map_sum, map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      have hK3_mem : dK3 a b c 1 j ∈ Ideal.span ({a, b, c} : Set R) := by
        fin_cases j
        · change c * 1 ∈ _; rw [mul_one]; exact Ideal.subset_span (by simp)
        · change -b * 1 ∈ _; rw [mul_one]; exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
        · change a * 1 ∈ _; rw [mul_one]; exact Ideal.subset_span (by simp)
      rw [mul_left_comm]
      exact Ideal.mul_mem_right _ _ hK3_mem
    have hterm2 : (∑ j : Fin 3, p.2 j * dK3 a b c 1 j) * g ∈ Ideal.span ({a, b, c} : Set R) := by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hK3_mem : dK3 a b c 1 j ∈ Ideal.span ({a, b, c} : Set R) := by
        fin_cases j
        · change c * 1 ∈ _; rw [mul_one]; exact Ideal.subset_span (by simp)
        · change -b * 1 ∈ _; rw [mul_one]; exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
        · change a * 1 ∈ _; rw [mul_one]; exact Ideal.subset_span (by simp)
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hK3_mem)
    change ((∑ i : Fin 3, p.1 i * φ3 1 i) + (∑ j : Fin 3, p.2 j * dK3 a b c 1 j)) * g ∈ _
    rw [add_mul]
    exact Ideal.add_mem _ hterm1 hterm2
  · intro r hrJ
    have hr : ∀ g ∈ I, r * g ∈ Ideal.span ({a, b, c} : Set R) := (hJ r).mp hrJ
    have hpsi1_ex : ∀ i : Fin 6, ∃ p : Fin 3 → R, dK1 a b c p = r * d1 (Pi.single i 1) := by
      intro i
      rw [← LinearMap.mem_range, range_dK1_eq]
      exact hr _ (range_d1_eq_I ▸ ⟨Pi.single i 1, rfl⟩)
    choose p_psi1 hp_psi1 using hpsi1_ex
    let ψ1 : (Fin 6 → R) →ₗ[R] (Fin 3 → R) :=
      { toFun := fun v => ∑ i : Fin 6, v i • p_psi1 i
        map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c' v => by simp [mul_smul, Finset.smul_sum] }
    have hψ1_basis : ∀ i : Fin 6, ψ1 (Pi.single i 1) = p_psi1 i := by
      intro i
      change ∑ k : Fin 6, (Pi.single i (1 : R) : Fin 6 → R) k • p_psi1 k = p_psi1 i
      simp [Pi.single_apply]
    have hψ1 : ∀ v, dK1 a b c (ψ1 v) = r * d1 v := by
      intro v
      have hv : v = ∑ i : Fin 6, v i • Pi.single i (1 : R) :=
        funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp only [map_sum, map_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hψ1_basis i, hp_psi1 i, smul_eq_mul, smul_eq_mul]; ring
    have hpsi2_ex : ∀ i : Fin 8, ∃ w : Fin 3 → R, dK2 a b c w = ψ1 (d2 (Pi.single i 1)) := by
      intro i
      have hker : ψ1 (d2 (Pi.single i 1)) ∈ LinearMap.ker (dK1 a b c) := by
        rw [LinearMap.mem_ker, hψ1, d1_d2, mul_zero]
      rw [← hK_ex1] at hker; exact hker
    choose w_psi2 hw_psi2 using hpsi2_ex
    let ψ2 : (Fin 8 → R) →ₗ[R] (Fin 3 → R) :=
      { toFun := fun w => ∑ i : Fin 8, w i • w_psi2 i
        map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c' w => by simp [mul_smul, Finset.smul_sum] }
    have hψ2_basis : ∀ i : Fin 8, ψ2 (Pi.single i 1) = w_psi2 i := by
      intro i
      change ∑ k : Fin 8, (Pi.single i (1 : R) : Fin 8 → R) k • w_psi2 k = w_psi2 i
      simp [Pi.single_apply]
    have hψ2 : ∀ w, dK2 a b c (ψ2 w) = ψ1 (d2 w) := by
      intro w
      have hw : w = ∑ i : Fin 8, w i • Pi.single i (1 : R) :=
        funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      conv_rhs => rw [hw]
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [hψ2_basis i, hw_psi2 i]
    have hpsi3_ex : ∀ i : Fin 3, ∃ t : R, dK3 a b c t = ψ2 (d3 (Pi.single i 1)) := by
      intro i
      have hker : ψ2 (d3 (Pi.single i 1)) ∈ LinearMap.ker (dK2 a b c) := by
        rw [LinearMap.mem_ker, hψ2, d2_d3, map_zero]
      rw [← hK_ex2] at hker; exact hker
    choose t_psi3 ht_psi3 using hpsi3_ex
    let ψ3 : (Fin 3 → R) →ₗ[R] R :=
      { toFun := fun u => ∑ i : Fin 3, u i * t_psi3 i
        map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c' u => by simp [mul_assoc, Finset.mul_sum] }
    have hψ3_basis : ∀ i : Fin 3, ψ3 (Pi.single i 1) = t_psi3 i := by
      intro i
      change ∑ k : Fin 3, (Pi.single i (1 : R) : Fin 3 → R) k * t_psi3 k = t_psi3 i
      simp [Pi.single_apply]
    have hψ3 : ∀ u, dK3 a b c (ψ3 u) = ψ2 (d3 u) := by
      intro u
      have hu : u = ∑ i : Fin 3, u i • Pi.single i (1 : R) :=
        funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      conv_rhs => rw [hu]
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [hψ3_basis i, ht_psi3 i]
    have hh1_ex : ∀ i : Fin 3, ∃ w : Fin 3 → R,
        dK2 a b c w = ψ1 (φ1 (Pi.single i 1)) - r • Pi.single i 1 := by
      intro i
      have hker : ψ1 (φ1 (Pi.single i 1)) - r • Pi.single i 1 ∈ LinearMap.ker (dK1 a b c) := by
        rw [LinearMap.mem_ker, map_sub, hψ1, hφ1, map_smul, smul_eq_mul, sub_self]
      rw [← hK_ex1] at hker; exact hker
    choose w_h1 hw_h1 using hh1_ex
    let h1 : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
      { toFun := fun p => ∑ i : Fin 3, p i • w_h1 i
        map_add' := fun p q => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c' p => by simp [mul_smul, Finset.smul_sum] }
    have hh1_basis : ∀ i : Fin 3, h1 (Pi.single i 1) = w_h1 i := by
      intro i
      change ∑ k : Fin 3, (Pi.single i (1 : R) : Fin 3 → R) k • w_h1 k = w_h1 i
      simp [Pi.single_apply]
    have hh1 : ∀ p, dK2 a b c (h1 p) = ψ1 (φ1 p) - r • p := by
      intro p
      have hp : p = ∑ i : Fin 3, p i • Pi.single i (1 : R) :=
        funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hp]
      conv_rhs => rw [hp]
      simp only [map_sum, map_smul, Finset.smul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hh1_basis i, hw_h1 i, smul_sub, smul_comm]
    have hh2_ex : ∀ i : Fin 3, ∃ t : R,
        dK3 a b c t = ψ2 (φ2 (Pi.single i 1)) - r • Pi.single i 1 - h1 (dK2 a b c (Pi.single i 1)) := by
      intro i
      have hker : ψ2 (φ2 (Pi.single i 1)) - r • Pi.single i 1 - h1 (dK2 a b c (Pi.single i 1)) ∈
          LinearMap.ker (dK2 a b c) := by
        rw [LinearMap.mem_ker, map_sub, map_sub, hψ2, hφ2, map_smul, hh1, sub_self]
      rw [← hK_ex2] at hker; exact hker
    choose t_h2 ht_h2 using hh2_ex
    let h2 : (Fin 3 → R) →ₗ[R] R :=
      { toFun := fun q => ∑ i : Fin 3, q i * t_h2 i
        map_add' := fun p q => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c' q => by simp [mul_assoc, Finset.mul_sum] }
    have hh2_basis : ∀ i : Fin 3, h2 (Pi.single i 1) = t_h2 i := by
      intro i
      change ∑ k : Fin 3, (Pi.single i (1 : R) : Fin 3 → R) k * t_h2 k = t_h2 i
      simp [Pi.single_apply]
    have hh2 : ∀ q, dK3 a b c (h2 q) = ψ2 (φ2 q) - r • q - h1 (dK2 a b c q) := by
      intro q
      have hq : q = ∑ i : Fin 3, q i • Pi.single i (1 : R) :=
        funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hq]
      conv_rhs => rw [hq]
      simp only [map_sum, map_smul, Finset.smul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hh2_basis i, ht_h2 i, smul_sub, smul_sub, smul_comm]
    have htop : ψ3 (φ3 1) - r = h2 (dK3 a b c 1) := by
      apply hK3_inj
      rw [map_sub, hψ3, hφ3]
      have h21 := hh2 (dK3 a b c 1)
      rw [dK2_dK3, map_zero, sub_zero] at h21
      rw [h21]
      have hrm : dK3 a b c r = r • dK3 a b c 1 := by
        simpa using map_smul (dK3 a b c) r (1 : R)
      rw [hrm]
    refine ⟨(t_psi3, fun j => -t_h2 j), ?_⟩
    change (∑ i : Fin 3, t_psi3 i * φ3 1 i) + (∑ j : Fin 3, (-t_h2 j) * dK3 a b c 1 j) = r
    have hsum1 : ∑ i : Fin 3, t_psi3 i * φ3 1 i = ψ3 (φ3 1) := by
      change _ = ∑ i : Fin 3, φ3 1 i * t_psi3 i
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hsum2 : ∑ j : Fin 3, (-t_h2 j) * dK3 a b c 1 j = -h2 (dK3 a b c 1) := by
      change _ = -(∑ j : Fin 3, dK3 a b c 1 j * t_h2 j)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum1, hsum2]
    linear_combination htop

/-- Differentials of the mapping cone of `φ : K(a, b, c) → F`. -/
noncomputable def dc4 (a b c : R) (φ3 : R →ₗ[R] (Fin 3 → R)) :
    R →ₗ[R] ((Fin 3 → R) × (Fin 3 → R)) where
  toFun t := (φ3 t, dK3 a b c t)
  map_add' t1 t2 := Prod.ext (map_add φ3 t1 t2) (map_add (dK3 a b c) t1 t2)
  map_smul' r t := Prod.ext (map_smul φ3 r t) (map_smul (dK3 a b c) r t)

noncomputable def dc3 (a b c : R) (φ2 : (Fin 3 → R) →ₗ[R] (Fin 8 → R)) :
    ((Fin 3 → R) × (Fin 3 → R)) →ₗ[R] ((Fin 8 → R) × (Fin 3 → R)) where
  toFun p := (d3 p.1 - φ2 p.2, dK2 a b c p.2)
  map_add' p q := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    (map_add (dK2 a b c) p.2 q.2)
  map_smul' r p := Prod.ext
    (by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_sub])
    (map_smul (dK2 a b c) r p.2)

noncomputable def dc2 (φ1 : (Fin 3 → R) →ₗ[R] (Fin 6 → R)) :
    ((Fin 8 → R) × (Fin 3 → R)) →ₗ[R] (Fin 6 → R) where
  toFun q := d2 q.1 + φ1 q.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add]

lemma prod_fin_basis_decomp {m n : ℕ} (q : (Fin m → R) × (Fin n → R)) :
    q = (∑ i : Fin m, q.1 i • (Pi.single i (1 : R), (0 : Fin n → R))) +
        (∑ j : Fin n, q.2 j • ((0 : Fin m → R), Pi.single j (1 : R))) := by
  have h1 : ∑ i : Fin m, q.1 i • (Pi.single i (1 : R), (0 : Fin n → R)) = (q.1, 0) := by
    simp only [Prod.smul_mk, smul_zero, ← prod_mk_sum, Finset.sum_const_zero]
    refine Prod.ext (funext fun k => ?_) rfl
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : ∑ j : Fin n, q.2 j • ((0 : Fin m → R), Pi.single j (1 : R)) = (0, q.2) := by
    simp only [Prod.smul_mk, smul_zero, ← prod_mk_sum, Finset.sum_const_zero]
    refine Prod.ext rfl (funext fun k => ?_)
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h1, h2, Prod.mk_add_mk, add_zero, zero_add]

lemma dc2_dc3 (a b c : R)
    (φ1 : (Fin 3 → R) →ₗ[R] (Fin 6 → R))
    (φ2 : (Fin 3 → R) →ₗ[R] (Fin 8 → R))
    (hφ2 : ∀ q, d2 (φ2 q) = φ1 (dK2 a b c q))
    (p : (Fin 3 → R) × (Fin 3 → R)) :
    dc2 φ1 (dc3 a b c φ2 p) = 0 := by
  change d2 (d3 p.1 - φ2 p.2) + φ1 (dK2 a b c p.2) = 0
  rw [map_sub, d2_d3, zero_sub, hφ2, neg_add_cancel]

/-- Step 4a: Chain homotopy on the mapping cone for any `g ∈ (a, b, c)`. -/
lemma mapping_cone_homotopy (a b c : R)
    (φ1 : (Fin 3 → R) →ₗ[R] (Fin 6 → R))
    (φ2 : (Fin 3 → R) →ₗ[R] (Fin 8 → R))
    (φ3 : R →ₗ[R] (Fin 3 → R))
    (hφ1 : ∀ p, d1 (φ1 p) = dK1 a b c p)
    (hφ2 : ∀ q, d2 (φ2 q) = φ1 (dK2 a b c q))
    (hφ3 : ∀ t, d3 (φ3 t) = φ2 (dK3 a b c t))
    (hK_ex2 : LinearMap.range (dK3 a b c) = LinearMap.ker (dK2 a b c))
    (hK_ex1 : LinearMap.range (dK2 a b c) = LinearMap.ker (dK1 a b c))
    (g : R) (hg : g ∈ Ideal.span ({a, b, c} : Set R)) :
    ∃ (t1 : (Fin 6 → R) →ₗ[R] ((Fin 8 → R) × (Fin 3 → R)))
      (t2 : ((Fin 8 → R) × (Fin 3 → R)) →ₗ[R] ((Fin 3 → R) × (Fin 3 → R)))
      (t3 : ((Fin 3 → R) × (Fin 3 → R)) →ₗ[R] R),
      (∀ v, dc2 φ1 (t1 v) = g • v) ∧
      (∀ q, dc3 a b c φ2 (t2 q) + t1 (dc2 φ1 q) = g • q) ∧
      (∀ p, dc4 a b c φ3 (t3 p) + t2 (dc3 a b c φ2 p) = g • p) := by
  have hcone_ex3 : ∀ p, dc3 a b c φ2 p = 0 → ∃ t, dc4 a b c φ3 t = p := by
    intro p hp
    have hp1 : d3 p.1 - φ2 p.2 = 0 := congr_arg Prod.fst hp
    have hp2 : dK2 a b c p.2 = 0 := congr_arg Prod.snd hp
    have hk : p.2 ∈ LinearMap.ker (dK2 a b c) := hp2
    rw [← hK_ex2] at hk
    obtain ⟨t, ht⟩ := hk
    refine ⟨t, Prod.ext ?_ ht⟩
    apply d3_injective
    change d3 (φ3 t) = d3 p.1
    rw [hφ3, ht]
    exact (sub_eq_zero.mp hp1).symm
  have hcone_ex2 : ∀ q, dc2 φ1 q = 0 → ∃ p, dc3 a b c φ2 p = q := by
    intro q hq
    change d2 q.1 + φ1 q.2 = 0 at hq
    have hk : q.2 ∈ LinearMap.ker (dK1 a b c) := by
      rw [LinearMap.mem_ker, ← hφ1]
      have h1 := congr_arg d1 hq
      rw [map_add, d1_d2, zero_add, map_zero] at h1
      exact h1
    rw [← hK_ex1] at hk
    obtain ⟨y', hy'⟩ := hk
    have hf : q.1 + φ2 y' ∈ LinearMap.ker d2 := by
      rw [LinearMap.mem_ker, map_add, hφ2, hy', hq]
    rw [← range_d3_eq_ker_d2] at hf
    obtain ⟨v', hv'⟩ := hf
    refine ⟨(v', y'), Prod.ext ?_ hy'⟩
    change d3 v' - φ2 y' = q.1
    rw [hv', add_sub_cancel_right]
  have ht1_ex : ∀ i : Fin 6, ∃ q : (Fin 8 → R) × (Fin 3 → R), dc2 φ1 q = g • Pi.single i 1 := by
    intro i
    have hmem : d1 (g • Pi.single i 1) ∈ LinearMap.range (dK1 a b c) := by
      rw [range_dK1_eq, map_smul, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hg
    obtain ⟨p0, hp0⟩ := hmem
    have hker : g • Pi.single i 1 - φ1 p0 ∈ LinearMap.ker d1 := by
      rw [LinearMap.mem_ker, map_sub, hφ1, hp0, sub_self]
    rw [← range_d2_eq_ker_d1] at hker
    obtain ⟨w0, hw0⟩ := hker
    exact ⟨(w0, p0), by change d2 w0 + φ1 p0 = _; rw [hw0, sub_add_cancel]⟩
  choose q_t1 hq_t1 using ht1_ex
  let t1 : (Fin 6 → R) →ₗ[R] ((Fin 8 → R) × (Fin 3 → R)) :=
    { toFun := fun v => ∑ i : Fin 6, v i • q_t1 i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_smul, Finset.smul_sum] }
  have ht1_basis : ∀ i : Fin 6, t1 (Pi.single i 1) = q_t1 i := by
    intro i
    change ∑ k : Fin 6, (Pi.single i (1 : R) : Fin 6 → R) k • q_t1 k = q_t1 i
    simp [Pi.single_apply]
  have ht1 : ∀ v, dc2 φ1 (t1 v) = g • v := by
    intro v
    have hv : v = ∑ i : Fin 6, v i • Pi.single i (1 : R) :=
      funext fun j => by simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ht1_basis i, hq_t1 i, smul_comm]
  have ht2a_ex : ∀ i : Fin 8, ∃ p : (Fin 3 → R) × (Fin 3 → R),
      dc3 a b c φ2 p = g • (Pi.single i 1, 0) - t1 (dc2 φ1 (Pi.single i 1, 0)) := by
    intro i
    apply hcone_ex2
    rw [map_sub, map_smul, ht1, sub_self]
  have ht2b_ex : ∀ j : Fin 3, ∃ p : (Fin 3 → R) × (Fin 3 → R),
      dc3 a b c φ2 p = g • (0, Pi.single j 1) - t1 (dc2 φ1 (0, Pi.single j 1)) := by
    intro j
    apply hcone_ex2
    rw [map_sub, map_smul, ht1, sub_self]
  choose p_t2a hp_t2a using ht2a_ex
  choose p_t2b hp_t2b using ht2b_ex
  let t2 : ((Fin 8 → R) × (Fin 3 → R)) →ₗ[R] ((Fin 3 → R) × (Fin 3 → R)) :=
    { toFun := fun q => (∑ i : Fin 8, q.1 i • p_t2a i) + (∑ j : Fin 3, q.2 j • p_t2b j)
      map_add' := fun q1 q2 => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r q => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, Finset.smul_sum, mul_smul] }
  have ht2a : ∀ i : Fin 8, t2 (Pi.single i 1, 0) = p_t2a i := by
    intro i
    change (∑ k : Fin 8, (Pi.single i (1 : R) : Fin 8 → R) k • p_t2a k) +
      ∑ _ : Fin 3, (0 : R) • p_t2b _ = _
    simp [Pi.single_apply]
  have ht2b : ∀ j : Fin 3, t2 (0, Pi.single j 1) = p_t2b j := by
    intro j
    change (∑ _ : Fin 8, (0 : R) • p_t2a _) +
      ∑ k : Fin 3, (Pi.single j (1 : R) : Fin 3 → R) k • p_t2b k = _
    simp [Pi.single_apply]
  have ht2 : ∀ q, dc3 a b c φ2 (t2 q) + t1 (dc2 φ1 q) = g • q := by
    intro q
    have hq_dec := prod_fin_basis_decomp q
    conv_lhs => rw [hq_dec]
    conv_rhs => rw [hq_dec]
    simp only [map_add, map_sum, map_smul, Finset.smul_sum, smul_add]
    rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ht2a i, ← smul_add, hp_t2a i, sub_add_cancel, smul_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht2b j, ← smul_add, hp_t2b j, sub_add_cancel, smul_comm]
  have ht3a_ex : ∀ i : Fin 3, ∃ t : R,
      dc4 a b c φ3 t = g • (Pi.single i 1, 0) - t2 (dc3 a b c φ2 (Pi.single i 1, 0)) := by
    intro i
    apply hcone_ex3
    rw [map_sub, map_smul]
    have h := ht2 (dc3 a b c φ2 (Pi.single i 1, 0))
    rw [dc2_dc3 a b c φ1 φ2 hφ2, map_zero, add_zero] at h
    rw [h, sub_self]
  have ht3b_ex : ∀ j : Fin 3, ∃ t : R,
      dc4 a b c φ3 t = g • (0, Pi.single j 1) - t2 (dc3 a b c φ2 (0, Pi.single j 1)) := by
    intro j
    apply hcone_ex3
    rw [map_sub, map_smul]
    have h := ht2 (dc3 a b c φ2 (0, Pi.single j 1))
    rw [dc2_dc3 a b c φ1 φ2 hφ2, map_zero, add_zero] at h
    rw [h, sub_self]
  choose t_t3a ht_t3a using ht3a_ex
  choose t_t3b ht_t3b using ht3b_ex
  let t3 : ((Fin 3 → R) × (Fin 3 → R)) →ₗ[R] R :=
    { toFun := fun p => (∑ i : Fin 3, p.1 i * t_t3a i) + (∑ j : Fin 3, p.2 j * t_t3b j)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, Finset.mul_sum, mul_assoc] }
  have ht3a : ∀ i : Fin 3, t3 (Pi.single i 1, 0) = t_t3a i := by
    intro i
    change (∑ k : Fin 3, (Pi.single i (1 : R) : Fin 3 → R) k * t_t3a k) +
      ∑ _ : Fin 3, (0 : R) * t_t3b _ = _
    simp [Pi.single_apply]
  have ht3b : ∀ j : Fin 3, t3 (0, Pi.single j 1) = t_t3b j := by
    intro j
    change (∑ _ : Fin 3, (0 : R) * t_t3a _) +
      ∑ k : Fin 3, (Pi.single j (1 : R) : Fin 3 → R) k * t_t3b k = _
    simp [Pi.single_apply]
  have ht3 : ∀ p, dc4 a b c φ3 (t3 p) + t2 (dc3 a b c φ2 p) = g • p := by
    intro p
    have hp_dec := prod_fin_basis_decomp p
    conv_lhs => rw [hp_dec]
    conv_rhs => rw [hp_dec]
    simp only [map_add, map_sum, map_smul, Finset.smul_sum, smul_add]
    rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ht3a i, ← smul_add, ht_t3a i, sub_add_cancel, smul_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht3b j, ← smul_add, ht_t3b j, sub_add_cancel, smul_comm]
  exact ⟨t1, t2, t3, ht1, ht2, ht3⟩

/-- Step 4b: 3-step Rees cancellation proves `ker (colonPi) ⊆ maxId`. -/
lemma colonPi_ker_maxId (a b c : R)
    (haI : a ∈ I) (hbI : b ∈ I) (hcI : c ∈ I)
    (ha_reg : ∀ u : R, a * u = 0 → u = 0)
    (hb_reg : ∀ u : R, b * u ∈ Ideal.span ({a} : Set R) → u ∈ Ideal.span ({a} : Set R))
    (hc_reg : ∀ u : R, c * u ∈ Ideal.span ({a, b} : Set R) → u ∈ Ideal.span ({a, b} : Set R))
    (φ1 : (Fin 3 → R) →ₗ[R] (Fin 6 → R))
    (φ2 : (Fin 3 → R) →ₗ[R] (Fin 8 → R))
    (φ3 : R →ₗ[R] (Fin 3 → R))
    (hφ1 : ∀ p, d1 (φ1 p) = dK1 a b c p)
    (hφ2 : ∀ q, d2 (φ2 q) = φ1 (dK2 a b c q))
    (hφ3 : ∀ t, d3 (φ3 t) = φ2 (dK3 a b c t))
    (hφ2_mem_maxId : ∀ (q : Fin 3 → R) (j : Fin 8), φ2 q j ∈ maxId)
    (hK_ex2 : LinearMap.range (dK3 a b c) = LinearMap.ker (dK2 a b c))
    (hK_ex1 : LinearMap.range (dK2 a b c) = LinearMap.ker (dK1 a b c))
    (p : (Fin 3 → R) × (Fin 3 → R)) (hp0 : colonPi a b c φ3 p = 0) :
    (∀ i : Fin 3, p.1 i ∈ maxId) ∧ (∀ j : Fin 3, p.2 j ∈ maxId) := by
  let f : ((Fin 3 → R) × (Fin 3 → R)) →ₗ[R] R :=
    { toFun := fun q => (∑ i : Fin 3, p.1 i * q.1 i) + (∑ j : Fin 3, p.2 j * q.2 j)
      map_add' := fun q1 q2 => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r q => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring }
  have hfdc4 : ∀ t, f (dc4 a b c φ3 t) = 0 := fun t => by
    have ht : dc4 a b c φ3 t = t • dc4 a b c φ3 1 := by
      simpa using map_smul (dc4 a b c φ3) t (1 : R)
    rw [ht, map_smul, smul_eq_mul]
    have hf1 : f (dc4 a b c φ3 1) = colonPi a b c φ3 p := rfl
    rw [hf1, hp0, mul_zero]
  obtain ⟨_, t2a, t3a, _, _, ht3a⟩ :=
    mapping_cone_homotopy a b c φ1 φ2 φ3 hφ1 hφ2 hφ3 hK_ex2 hK_ex1 a (Ideal.subset_span (by simp))
  obtain ⟨s1b, s2b, _, _, hs2b, _⟩ :=
    mapping_cone_homotopy a b c φ1 φ2 φ3 hφ1 hφ2 hφ3 hK_ex2 hK_ex1 b (Ideal.subset_span (by simp))
  obtain ⟨r1c, _, _, hr1c, _, _⟩ :=
    mapping_cone_homotopy a b c φ1 φ2 φ3 hφ1 hφ2 hφ3 hK_ex2 hK_ex1 c (Ideal.subset_span (by simp))
  let g1 : ((Fin 8 → R) × (Fin 3 → R)) →ₗ[R] R := f.comp t2a
  have hg1 : ∀ q, a * f q = g1 (dc3 a b c φ2 q) := fun q => by
    have h := congr_arg f (ht3a q)
    rw [map_add, hfdc4, zero_add, map_smul, smul_eq_mul] at h
    exact h.symm
  let g2 : (Fin 6 → R) →ₗ[R] R := g1.comp s1b
  have hg2 : ∀ q, b * g1 q - g2 (dc2 φ1 q) = a * f (s2b q) := fun q => by
    have h := congr_arg g1 (hs2b q)
    rw [map_add, map_smul, smul_eq_mul, ← hg1 (s2b q)] at h
    change b * g1 q - g1 (s1b (dc2 φ1 q)) = a * f (s2b q)
    linear_combination -h
  have hg2_mem : ∀ i : Fin 6, g2 (Pi.single i 1) ∈ Ideal.span ({a, b} : Set R) := by
    intro i
    apply hc_reg
    have h1 := hg2 (r1c (Pi.single i 1))
    rw [hr1c, map_smul, smul_eq_mul] at h1
    have h_eq : c * g2 (Pi.single i 1) =
        a * (-f (s2b (r1c (Pi.single i 1)))) + b * g1 (r1c (Pi.single i 1)) := by
      linear_combination -h1
    rw [h_eq, Ideal.mem_span_pair]
    exact ⟨-f (s2b (r1c (Pi.single i 1))), g1 (r1c (Pi.single i 1)), by ring⟩
  obtain ⟨pa, pb, hp_fac⟩ := linearMap_factor_pair a b g2 hg2_mem
  let g1' : ((Fin 8 → R) × (Fin 3 → R)) →ₗ[R] R := g1 - pb.comp (dc2 φ1)
  have hg1'_a : ∀ q, b * g1' q = a * (f (s2b q) + pa (dc2 φ1 q)) := fun q => by
    have h1 := hg2 q
    have h2 := hp_fac (dc2 φ1 q)
    change b * (g1 q - pb (dc2 φ1 q)) = _
    linear_combination h1 + h2
  have hq1_ex : ∀ i : Fin 8, ∃ c' : R, g1' (Pi.single i 1, 0) = a * c' := fun i =>
    Ideal.mem_span_singleton.mp (hb_reg _ (Ideal.mem_span_singleton.mpr ⟨_, hg1'_a _⟩))
  have hq2_ex : ∀ j : Fin 3, ∃ c' : R, g1' (0, Pi.single j 1) = a * c' := fun j =>
    Ideal.mem_span_singleton.mp (hb_reg _ (Ideal.mem_span_singleton.mpr ⟨_, hg1'_a _⟩))
  choose c1 hc1 using hq1_ex
  choose c2 hc2 using hq2_ex
  let q : ((Fin 8 → R) × (Fin 3 → R)) →ₗ[R] R :=
    { toFun := fun z' => (∑ i : Fin 8, z'.1 i * c1 i) + (∑ j : Fin 3, z'.2 j * c2 j)
      map_add' := fun z1 z2 => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r z' => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, Finset.mul_sum, mul_assoc] }
  have hqa : ∀ i : Fin 8, q (Pi.single i 1, 0) = c1 i := by
    intro i
    change (∑ k : Fin 8, (Pi.single i (1 : R) : Fin 8 → R) k * c1 k) +
      ∑ _ : Fin 3, (0 : R) * c2 _ = c1 i
    simp [Pi.single_apply]
  have hqb : ∀ j : Fin 3, q (0, Pi.single j 1) = c2 j := by
    intro j
    change (∑ _ : Fin 8, (0 : R) * c1 _) +
      ∑ k : Fin 3, (Pi.single j (1 : R) : Fin 3 → R) k * c2 k = c2 j
    simp [Pi.single_apply]
  have hq_eq : ∀ z', g1' z' = a * q z' := by
    intro z'
    have hz := prod_fin_basis_decomp z'
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [hc1 i, hqa i]; ring
    · refine Finset.sum_congr rfl fun j _ => by rw [hc2 j, hqb j]; ring
  have hf_eq : ∀ z', f z' = q (dc3 a b c φ2 z') := by
    intro z'
    have h1 := hg1 z'
    have h2 := hq_eq (dc3 a b c φ2 z')
    change g1 (dc3 a b c φ2 z') - pb (dc2 φ1 (dc3 a b c φ2 z')) = a * q (dc3 a b c φ2 z') at h2
    rw [dc2_dc3 a b c φ1 φ2 hφ2, map_zero, sub_zero] at h2
    have h3 : a * (f z' - q (dc3 a b c φ2 z')) = 0 := by linear_combination h1 + h2
    exact sub_eq_zero.mp (ha_reg _ h3)
  have hq_mem_maxId : ∀ z' : (Fin 8 → R) × (Fin 3 → R),
      (∀ i : Fin 8, z'.1 i ∈ maxId) → (∀ j : Fin 3, z'.2 j ∈ maxId) → q z' ∈ maxId := by
    intro z' hz1 hz2
    change (∑ i : Fin 8, z'.1 i * c1 i) + (∑ j : Fin 3, z'.2 j * c2 j) ∈ maxId
    exact Ideal.add_mem maxId
      (Submodule.sum_mem maxId fun i _ => Ideal.mul_mem_right _ maxId (hz1 i))
      (Submodule.sum_mem maxId fun j _ => Ideal.mul_mem_right _ maxId (hz2 j))
  constructor
  · intro i
    have hpi : p.1 i = f (Pi.single i 1, 0) := by
      change p.1 i = (∑ k : Fin 3, p.1 k * (Pi.single i (1 : R) : Fin 3 → R) k) +
        ∑ _ : Fin 3, p.2 _ * 0
      simp [Pi.single_apply]
    rw [hpi, hf_eq]
    apply hq_mem_maxId
    · intro k
      change d3 (Pi.single i 1) k - φ2 0 k ∈ maxId
      rw [map_zero, Pi.zero_apply, sub_zero]
      exact d3_mem_maxId _ k
    · intro k
      change dK2 a b c 0 k ∈ maxId
      rw [map_zero]; exact Submodule.zero_mem maxId
  · intro j
    have hpj : p.2 j = f (0, Pi.single j 1) := by
      change p.2 j = (∑ _ : Fin 3, p.1 _ * 0) +
        ∑ k : Fin 3, p.2 k * (Pi.single j (1 : R) : Fin 3 → R) k
      simp [Pi.single_apply]
    rw [hpj, hf_eq]
    apply hq_mem_maxId
    · intro k
      change d3 0 k - φ2 (Pi.single j 1) k ∈ maxId
      rw [map_zero, Pi.zero_apply, zero_sub]
      exact Submodule.neg_mem maxId (hφ2_mem_maxId _ k)
    · intro k
      change dK2 a b c (Pi.single j 1) k ∈ maxId
      have hmem_I : dK2 a b c (Pi.single j 1) k ∈ I := by
        fin_cases k
        · change b * (Pi.single j (1 : R) : Fin 3 → R) 0 +
            c * (Pi.single j (1 : R) : Fin 3 → R) 1 ∈ I
          exact Ideal.add_mem I (Ideal.mul_mem_right _ I hbI) (Ideal.mul_mem_right _ I hcI)
        · change -a * (Pi.single j (1 : R) : Fin 3 → R) 0 +
            c * (Pi.single j (1 : R) : Fin 3 → R) 2 ∈ I
          exact Ideal.add_mem I (Ideal.mul_mem_right _ I (Submodule.neg_mem I haI))
            (Ideal.mul_mem_right _ I hcI)
        · change -a * (Pi.single j (1 : R) : Fin 3 → R) 1 -
            b * (Pi.single j (1 : R) : Fin 3 → R) 2 ∈ I
          exact Ideal.sub_mem I (Ideal.mul_mem_right _ I (Submodule.neg_mem I haI))
            (Ideal.mul_mem_right _ I hbI)
      rw [mem_maxId_iff]
      exact coeff_zero_of_mem_I hmem_I

/-- Main local theorem: for any regular sequence `[a, b, c]` in `I`, the colon ideal
`J = ((a, b, c) : I)` cannot be generated by `≤ 4` elements. -/
lemma colon_not_generated_by_four (a b c : R)
    (haI : a ∈ I) (hbI : b ∈ I) (hcI : c ∈ I)
    (hreg : RingTheory.Sequence.IsRegular R [a, b, c])
    (J : Ideal R)
    (hJ : ∀ r : R, r ∈ J ↔ ∀ u ∈ I, r * u ∈ Ideal.ofList [a, b, c])
    (s : Finset R) (hscard : s.card ≤ 4) (hsgen : Ideal.span (s : Set R) = J) : False := by
  have hof3 : Ideal.ofList [a, b, c] = Ideal.span ({a, b, c} : Set R) := by
    rw [Ideal.ofList]; congr 1; ext r; simp
  have hJ' : ∀ r : R, r ∈ J ↔ ∀ u ∈ I, r * u ∈ Ideal.span ({a, b, c} : Set R) := fun r => by
    rw [hJ, hof3]
  have ha_reg : ∀ u : R, a * u = 0 → u = 0 := by
    have h0 := (isSMulRegular_quot_iff _ _).mp (hreg.regular_mod_prev 0 (by simp))
    intro u hu
    simpa [Ideal.ofList_nil] using h0 u (by simpa [Ideal.ofList_nil] using hu)
  have hb_reg : ∀ u : R, b * u ∈ Ideal.span ({a} : Set R) → u ∈ Ideal.span ({a} : Set R) := by
    have h1 := (isSMulRegular_quot_iff _ _).mp (hreg.regular_mod_prev 1 (by simp))
    have hof : Ideal.ofList ([a, b, c].take 1) = Ideal.span ({a} : Set R) := by simp [Ideal.ofList]
    rw [hof] at h1; exact h1
  have hc_reg : ∀ u : R, c * u ∈ Ideal.span ({a, b} : Set R) → u ∈ Ideal.span ({a, b} : Set R) := by
    have h2 := (isSMulRegular_quot_iff _ _).mp (hreg.regular_mod_prev 2 (by simp))
    have hof : Ideal.ofList ([a, b, c].take 2) = Ideal.span ({a, b} : Set R) := by
      dsimp; rw [Ideal.ofList]; congr 1; ext r; simp
    rw [hof] at h2; exact h2
  obtain ⟨hK3_inj, hK_ex2, hK_ex1⟩ := koszul_exact a b c ha_reg hb_reg hc_reg
  obtain ⟨φ1, φ2, φ3, hφ1, hφ2, hφ3, hφ2_mem_maxId⟩ := chain_map_K_to_F a b c haI hbI hcI
  obtain ⟨hπ_mem_J, hπ_surj⟩ :=
    colonPi_mem_and_surj a b c φ1 φ2 φ3 hφ1 hφ2 hφ3 hK3_inj hK_ex2 hK_ex1 J hJ'
  have hker_π_maxId : ∀ p : (Fin 3 → R) × (Fin 3 → R), colonPi a b c φ3 p = 0 →
      (∀ i : Fin 3, p.1 i ∈ maxId) ∧ (∀ j : Fin 3, p.2 j ∈ maxId) :=
    colonPi_ker_maxId a b c haI hbI hcI ha_reg hb_reg hc_reg
      φ1 φ2 φ3 hφ1 hφ2 hφ3 hφ2_mem_maxId hK_ex2 hK_ex1
  -- Step 5: Dimension contradiction over ℚ (finrank 6 ≤ 4)
  let c0 : ((Fin 3 → R) × (Fin 3 → R)) → (Fin 6 → ℚ) := fun p k =>
    if hk : k.val < 3 then constantCoeff (p.1 ⟨k.val, hk⟩)
    else constantCoeff (p.2 ⟨k.val - 3, by omega⟩)
  have hc0_zero : ∀ p, colonPi a b c φ3 p = 0 → c0 p = 0 := by
    intro p hp0
    obtain ⟨h1, h2⟩ := hker_π_maxId p hp0
    ext k
    simp only [c0, Pi.zero_apply]
    split_ifs with hk
    · exact (mem_maxId_iff _).mp (h1 _)
    · exact (mem_maxId_iff _).mp (h2 _)
  have hc0_add : ∀ p q, c0 (p + q) = c0 p + c0 q := by
    intro p q; ext k; simp only [c0, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> simp
  have hc0_smul : ∀ (r : R) (p : (Fin 3 → R) × (Fin 3 → R)),
      c0 (r • p) = constantCoeff r • c0 p := by
    intro r p; ext k
    simp only [c0, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    split_ifs <;> simp
  have hc0_sub : ∀ p q, c0 (p - q) = c0 p - c0 q := by
    intro p q; ext k; simp only [c0, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]; split_ifs <;> simp
  have hpre : ∀ y ∈ s, ∃ p, colonPi a b c φ3 p = y := fun y hy =>
    hπ_surj y (hsgen ▸ Ideal.subset_span hy)
  choose pre hpre_eq using hpre
  let gens : Finset (Fin 6 → ℚ) := s.attach.image (fun y => c0 (pre y.1 y.2))
  have hgens_card : gens.card ≤ 4 :=
    (Finset.card_image_le.trans (by simp)).trans hscard
  have hspan_top : Submodule.span ℚ (gens : Set (Fin 6 → ℚ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let emb : (Fin 3 → R) × (Fin 3 → R) :=
      (fun i => C (v ⟨i.val, by omega⟩), fun j => C (v ⟨j.val + 3, by omega⟩))
    have hc0_emb : c0 emb = v := by
      ext k
      simp only [c0, emb]
      split_ifs with hk
      · rw [constantCoeff_C]
      · rw [constantCoeff_C]; congr 1; ext; dsimp; omega
    have hmemJ : colonPi a b c φ3 emb ∈ Ideal.span (s : Set R) := hsgen.symm ▸ hπ_mem_J emb
    rw [Ideal.span, Submodule.mem_span_finset] at hmemJ
    obtain ⟨coeffR, _, hcoeffR⟩ := hmemJ
    simp only [smul_eq_mul] at hcoeffR
    let comb : (Fin 3 → R) × (Fin 3 → R) := ∑ y ∈ s.attach, coeffR y.1 • pre y.1 y.2
    have hπ_comb : colonPi a b c φ3 comb = colonPi a b c φ3 emb := by
      simp only [comb, map_sum, map_smul, smul_eq_mul]
      calc ∑ y ∈ s.attach, coeffR y.1 * colonPi a b c φ3 (pre y.1 y.2)
          = ∑ y ∈ s.attach, coeffR y.1 * y.1 := Finset.sum_congr rfl fun y _ => by rw [hpre_eq y.1 y.2]
        _ = ∑ y ∈ s, coeffR y * y := Finset.sum_attach s (fun y => coeffR y * y)
        _ = colonPi a b c φ3 emb := hcoeffR
    have hdiff : c0 (emb - comb) = 0 := hc0_zero _ (by rw [map_sub, hπ_comb, sub_self])
    have hv_eq : v = ∑ y ∈ s.attach, constantCoeff (coeffR y.1) • c0 (pre y.1 y.2) := by
      have hce : c0 emb = c0 comb := sub_eq_zero.mp (by rw [← hc0_sub]; exact hdiff)
      rw [← hc0_emb, hce]
      have hc0_sum : ∀ (t : Finset {y // y ∈ s}) (g : {y // y ∈ s} → (Fin 3 → R) × (Fin 3 → R)),
          c0 (∑ y ∈ t, g y) = ∑ y ∈ t, c0 (g y) := by
        intro t g
        classical
        induction t using Finset.induction_on with
        | empty => ext k; simp [c0]
        | insert a t ha ih => rw [Finset.sum_insert ha, hc0_add, ih, Finset.sum_insert ha]
      rw [hc0_sum]
      refine Finset.sum_congr rfl fun y _ => hc0_smul _ _
    rw [hv_eq]
    refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ y)))
  have hrank : Module.finrank ℚ (Fin 6 → ℚ) ≤ gens.card := by
    have h1 := finrank_span_finset_le_card (R := ℚ) gens
    change Module.finrank ℚ (Submodule.span ℚ (gens : Set (Fin 6 → ℚ))) ≤ gens.card at h1
    rwa [hspan_top, finrank_top] at h1
  have h6 : Module.finrank ℚ (Fin 6 → ℚ) = 6 := Module.finrank_fin_fun ℚ
  omega

end Mo228409Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228409.main) := by
  intro hmain
  obtain ⟨J, ⟨_, s, hscard, hsgen⟩, rs, hrslen, hmem, hreg, hJ, _⟩ :=
    hmain Mo228409Proof.R Mo228409Proof.I
      Mo228409Proof.I_hasGrade3
      Mo228409Proof.I_hasMinimalFreeResolution3OfType3
  rcases rs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hrslen
  exact Mo228409Proof.colon_not_generated_by_four a b c
    (hmem a (by simp)).1 (hmem b (by simp)).1 (hmem c (by simp)).1
    hreg J hJ s hscard hsgen
