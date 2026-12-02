import OMAStatements.S_mo_353057

namespace OMA.P_mo_353057

open MvPolynomial
open OMA.S_mo_353057 (S yR yS)

variable {k : Type} [Field k]

private abbrev P (k : Type) [Field k] := MvPolynomial (Fin 2) k

private theorem x_sq_mem : (X 0 : P k) ^ 2 ∈ S_mo_353057.R k :=
  Algebra.subset_adjoin (by simp)

private theorem x_cube_mem : (X 0 : P k) ^ 3 ∈ S_mo_353057.R k :=
  Algebra.subset_adjoin (by simp)

private theorem y_mem : (X 1 : P k) ∈ S_mo_353057.R k :=
  (yR k).property

private theorem r_le_s : S_mo_353057.R k ≤ S k := by
  apply Algebra.adjoin_mono
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
  rcases hp with h | h | h <;> simp [h]

private theorem coeff_adjoin
    {G : Set (P k)} {allowed : (Fin 2 →₀ ℕ) → Prop}
    (hzero : allowed 0) (hadd : ∀ {a b}, allowed a → allowed b → allowed (a + b))
    (hG : ∀ p ∈ G, ∀ d, ¬ allowed d → coeff d p = 0)
    {p : P k} (hp : p ∈ Algebra.adjoin k G) :
    ∀ d, ¬ allowed d → coeff d p = 0 := by
  refine Algebra.adjoin_induction (p := fun f _ => ∀ d, ¬ allowed d → coeff d f = 0)
    hG ?_ ?_ ?_ hp
  · intro c d hd
    apply coeff_C_of_ne_zero _ c
    rintro rfl
    exact hd hzero
  · intro f g _ _ hf hg d hd
    simp [coeff_add, hf d hd, hg d hd]
  · intro f g _ _ hf hg d hd
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    have heq : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases ha : allowed ab.1
    · have hb : ¬ allowed ab.2 := fun hb => hd (heq ▸ hadd ha hb)
      rw [hg _ hb, mul_zero]
    · rw [hf _ ha, zero_mul]

private theorem coeff_of_monomial
    {allowed : (Fin 2 →₀ ℕ) → Prop} {e : Fin 2 →₀ ℕ} (he : allowed e) (c : k)
    (d : Fin 2 →₀ ℕ) (hd : ¬ allowed d) : coeff d (monomial e c) = 0 := by
  have hne : e ≠ d := by
    rintro rfl
    exact hd he
  rw [coeff_monomial, if_neg hne]

private theorem coeff_R {p : P k} (hp : p ∈ S_mo_353057.R k) (d : Fin 2 →₀ ℕ) (hd : d 0 = 1) :
    coeff d p = 0 := by
  refine coeff_adjoin (G := {(X 0 : P k) ^ 2, X 0 ^ 3, X 1})
    (allowed := fun e => e 0 ≠ 1) (by simp) ?_ ?_ hp d (fun h => h hd)
  · intro a b ha hb
    change a 0 ≠ 1 at ha
    change b 0 ≠ 1 at hb
    simp only [Finsupp.add_apply]
    omega
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · rw [X_pow_eq_monomial]
      exact coeff_of_monomial (allowed := fun e => e 0 ≠ 1) (by simp) 1
    · rw [X_pow_eq_monomial]
      exact coeff_of_monomial (allowed := fun e => e 0 ≠ 1) (by simp) 1
    · rw [X]
      exact coeff_of_monomial (allowed := fun e => e 0 ≠ 1) (by simp) 1

private theorem coeff_S {p : P k} (hp : p ∈ S k) :
    coeff (Finsupp.single 0 1) p = 0 := by
  let allowed : (Fin 2 →₀ ℕ) → Prop := fun e => e 0 ≠ 1 ∨ e 1 ≠ 0
  have hGen : ∀ f ∈ ({(X 0 : P k) ^ 2, X 0 ^ 3, X 1, X 0 * X 1} : Set (P k)),
      ∀ d, ¬ allowed d → coeff d f = 0 := by
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · rw [X_pow_eq_monomial]
      exact coeff_of_monomial (allowed := allowed) (by simp [allowed]) 1
    · rw [X_pow_eq_monomial]
      exact coeff_of_monomial (allowed := allowed) (by simp [allowed]) 1
    · rw [X]
      exact coeff_of_monomial (allowed := allowed) (by simp [allowed]) 1
    · rw [X, X, monomial_mul, one_mul]
      exact coeff_of_monomial (allowed := allowed) (by simp [allowed, Finsupp.add_apply]) 1
  refine coeff_adjoin (allowed := allowed) (by simp [allowed]) ?_ hGen hp _ (by simp [allowed])
  intro a b ha hb
  simp only [allowed, Finsupp.add_apply] at ha hb ⊢
  omega

private theorem x_pow_mem (n : ℕ) (hn : n ≠ 1) : (X 0 : P k) ^ n ∈ S_mo_353057.R k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · interval_cases n
      · simp
      · contradiction
      · exact x_sq_mem
      · exact x_cube_mem
    · have he : n = n - 2 + 2 := by omega
      rw [he, pow_add]
      exact mul_mem (ih (n - 2) (by omega) (by omega)) x_sq_mem

private theorem mem_R_of_coeff {p : P k}
    (hp : ∀ d : Fin 2 →₀ ℕ, d 0 = 1 → coeff d p = 0) : p ∈ S_mo_353057.R k := by
  rw [p.as_sum]
  apply sum_mem
  intro d hd
  have hx : d 0 ≠ 1 := fun h => (mem_support_iff.mp hd) (hp d h)
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  exact mul_mem (Subalgebra.algebraMap_mem (S_mo_353057.R k) _) (mul_mem (x_pow_mem _ hx) (pow_mem y_mem _))

private theorem integral_of_mem_R {p : P k} (hp : p ∈ S_mo_353057.R k) : IsIntegral (S_mo_353057.R k) p :=
  isIntegral_algebraMap (x := (⟨p, hp⟩ : S_mo_353057.R k))

private theorem integral_of_mem_S {p : P k} (hp : p ∈ S k) : IsIntegral (S_mo_353057.R k) p := by
  refine Algebra.adjoin_induction (p := fun f _ => IsIntegral (S_mo_353057.R k) f)
    ?_ (fun c => integral_of_mem_R (Subalgebra.algebraMap_mem (S_mo_353057.R k) c))
    (fun _ _ _ _ h₁ h₂ => h₁.add h₂) (fun _ _ _ _ h₁ h₂ => h₁.mul h₂) hp
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact integral_of_mem_R x_sq_mem
  · exact integral_of_mem_R x_cube_mem
  · exact integral_of_mem_R y_mem
  · apply IsIntegral.of_pow (n := 2) (by decide)
    rw [mul_pow]
    exact integral_of_mem_R (mul_mem x_sq_mem (pow_mem y_mem 2))

private theorem mul_x_sq_mem_R (p : P k) : p * X 0 ^ 2 ∈ S_mo_353057.R k := by
  apply mem_R_of_coeff
  intro d hd
  rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg]
  rw [Finsupp.single_le_iff, hd]
  decide

private theorem units_iff (A : Subalgebra k (P k)) (p : P k) :
    (∃ h : p ∈ A, IsUnit (⟨p, h⟩ : A)) ↔ IsUnit p := by
  constructor
  · rintro ⟨h, hu⟩
    exact hu.map A.val
  · intro hu
    obtain ⟨hc, hp⟩ := MvPolynomial.isUnit_iff.mp hu
    have he : p = C (coeff 0 p) := by
      ext d
      by_cases hd : d = 0
      · subst d
        simp
      · rw [coeff_C_of_ne_zero hd, isNilpotent_iff_eq_zero.mp (hp d hd)]
    rw [he]
    exact ⟨A.algebraMap_mem _, hc.map (algebraMap k A)⟩

private theorem y_dvd_R {p : S_mo_353057.R k} (hp : (X 1 : P k) ∣ (p : P k)) : yR k ∣ p := by
  obtain ⟨q, hq⟩ := hp
  have hqR : q ∈ S_mo_353057.R k := by
    apply mem_R_of_coeff
    intro d hd
    rw [← coeff_X_mul d 1 q, ← hq]
    apply coeff_R p.property
    simpa using hd
  exact ⟨⟨q, hqR⟩, Subtype.ext hq⟩

private theorem y_prime_R : Prime (yR k) := by
  have hy : Prime (X 1 : P k) := X_prime
  refine ⟨?_, fun hu => hy.not_isUnit (hu.map (S_mo_353057.R k).val), ?_⟩
  · intro h
    exact hy.ne_zero (congrArg Subtype.val h)
  · intro p q hpq
    have h : (X 1 : P k) ∣ ((p : P k) * (q : P k)) := map_dvd (S_mo_353057.R k).val hpq
    exact (hy.dvd_mul.mp h).imp y_dvd_R y_dvd_R

private theorem y_not_prime_S : ¬ Prime (yS k) := by
  intro hy
  let z : S k := ⟨X 0 * X 1, Algebra.subset_adjoin (by simp)⟩
  have hz : yS k ∣ z * z := by
    refine ⟨⟨X 0 ^ 2 * X 1, r_le_s (mul_mem x_sq_mem y_mem)⟩, Subtype.ext ?_⟩
    change (X 0 * X 1 : P k) * (X 0 * X 1) = X 1 * (X 0 ^ 2 * X 1)
    ring
  obtain ⟨q, hq⟩ := (hy.dvd_mul.mp hz).elim id id
  have h : (X 0 : P k) * X 1 = (q : P k) * X 1 := by
    have hq' : (X 0 : P k) * X 1 = X 1 * (q : P k) := congrArg Subtype.val hq
    exact hq'.trans (mul_comm _ _)
  have hqx : (q : P k) = X 0 := (mul_right_cancel₀ (X_ne_zero 1) h).symm
  have hcoeff := coeff_S q.property
  rw [hqx, coeff_X_same] at hcoeff
  exact one_ne_zero hcoeff

theorem main : type_of% @OMA.S_mo_353057.main := by
  intro k _
  refine ⟨r_le_s, fun _ hs => integral_of_mem_S hs, ?_,
    fun u => (units_iff (S_mo_353057.R k) u).trans (units_iff (S k) u).symm, y_prime_R, y_not_prime_S⟩
  intro s _
  exact ⟨s * X 0 ^ 2, mul_x_sq_mem_R s, X 0 ^ 2, x_sq_mem, pow_ne_zero _ (X_ne_zero _), rfl⟩

end OMA.P_mo_353057

theorem OMA.solution : type_of% @OMA.S_mo_353057.main := OMA.P_mo_353057.main
