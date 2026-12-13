import OMAStatements.S_mo_476554


open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
open Cardinal

noncomputable section

-- Extend partial derivatives from a transcendence basis through localization and separable extension.
private theorem coordinateDerivations (n : ℕ) :
    ∃ (t : Fin n → ℂ) (D : Fin n → Derivation ℚ ℂ ℂ),
      (∀ j, t j ≠ 0) ∧ ∀ i j, D i (t j) = if i = j then t j else 0 := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hc : ℵ₀ < #ℂ := (Cardinal.aleph0_lt_mk (α := ℝ)).trans_le
    (Cardinal.mk_le_of_injective Complex.ofReal_injective)
  have hsInf : Infinite s := by
    rw [Cardinal.infinite_iff, ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      Subtype.val hs Cardinal.mk_le_aleph0 hc]
    exact hc.le
  let e : Fin n ↪ s := Fin.valEmbedding.trans (Infinite.natEmbedding s)
  let v : s → ℂ := fun i => i
  let P := Algebra.adjoin ℚ (Set.range v)
  let K := IntermediateField.adjoin ℚ (Set.range v)
  have : Algebra.IsAlgebraic K ℂ := hs.isAlgebraic_field
  have : Algebra.FormallyEtale K ℂ := .of_isSeparable K ℂ
  have : Algebra.FormallyEtale P K := .of_isLocalization (Rₘ := K) (nonZeroDivisors P)
  have : Algebra.FormallyEtale P ℂ := .comp P K ℂ
  let a : MvPolynomial s ℚ ≃ₐ[ℚ] P := hs.1.aevalEquiv
  let f (i : Fin n) : Derivation ℚ P P := Derivation.mk'
    (a.toLinearMap ∘ₗ (MvPolynomial.pderiv (R := ℚ) (e i)).toLinearMap ∘ₗ a.symm.toLinearMap) (by
      intro x y
      let d := MvPolynomial.pderiv (R := ℚ) (e i)
      change a (d (a.symm (x * y))) = x * a (d (a.symm y)) + y * a (d (a.symm x))
      simp [map_mul, d.leibniz, smul_eq_mul])
  let l (i : Fin n) : Ω[P⁄ℚ] →ₗ[P] ℂ :=
    (Algebra.linearMap P ℂ).comp (f i).liftKaehlerDifferential
  let E (i : Fin n) : Derivation ℚ ℂ ℂ :=
    ((LinearMap.liftBaseChange ℂ (l i)).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ P ℂ).symm.toLinearMap).compDer
        (KaehlerDifferential.D ℚ ℂ)
  have hv (j : s) : (algebraMap P ℂ (a (MvPolynomial.X j))) = v j := by
    change (a (MvPolynomial.X j) : ℂ) = _
    simp [a, AlgebraicIndependent.aevalEquiv, v]
  have hE (i j : Fin n) : E i (v (e j)) = if i = j then 1 else 0 := by
    rw [← hv]
    change (LinearMap.liftBaseChange ℂ (l i))
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ P ℂ).symm
        (KaehlerDifferential.D ℚ ℂ (algebraMap P ℂ (a (MvPolynomial.X (e j)))))) = _
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul]
    change algebraMap P ℂ ((f i).liftKaehlerDifferential
      (KaehlerDifferential.D ℚ P (a (MvPolynomial.X (e j))))) = _
    rw [Derivation.liftKaehlerDifferential_comp_D]
    change algebraMap P ℂ (a (MvPolynomial.pderiv (R := ℚ) (e i)
      (a.symm (a (MvPolynomial.X (e j)))))) = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.pderiv_X]
    by_cases h : i = j
    · subst j
      simp
    · have he : e i ≠ e j := fun hh => h (e.injective hh)
      simp [h, he]
  refine ⟨v ∘ e, fun i => v (e i) • E i, ?_, ?_⟩
  · intro j
    exact hs.1.ne_zero (e j)
  · intro i j
    simp only [Derivation.smul_apply, smul_eq_mul, Function.comp_apply, hE]
    by_cases h : i = j <;> simp [h]

namespace MO476554
open CategoryTheory BigOperators Finsupp


private abbrev chains (G : Type) [Group G] (n : ℕ) := (Fin n → G) →₀ ℚ

private def permutationSign {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℚ := ((Equiv.Perm.sign σ : ℤ) : ℚ)

@[simp] private lemma permutationSign_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permutationSign (σ * τ) = permutationSign σ * permutationSign τ := by
  simp [permutationSign]

private def alt {G : Type} [Group G] {n : ℕ} (x : Fin n → G) : chains G n :=
  ∑ σ : Equiv.Perm (Fin n), single (x ∘ σ) (permutationSign σ)

private lemma face_swap {G : Type} [Group G] {n : ℕ} (x : Fin (n + 1) → G)
    (hx : ∀ i j, Commute (x i) (x j)) (j : Fin n) (σ : Equiv.Perm (Fin (n + 1))) :
    j.castSucc.contractNth (· * ·)
        (x ∘ ((σ * Equiv.swap j.castSucc j.succ : Equiv.Perm (Fin (n + 1))))) =
      j.castSucc.contractNth (· * ·) (x ∘ σ) := by
  funext i
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h, Fin.contractNth_apply_of_lt _ _ _ _ h]
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> intro hf <;> have := congrArg Fin.val hf <;> simp at this <;> omega
  · have hij : i = j := Fin.ext h
    subst i
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact (hx _ _).eq
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.contractNth_apply_of_gt _ _ _ _ h]
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> intro hf <;> have := congrArg Fin.val hf <;> simp at this <;> omega

private lemma contract_last {G : Type} [Group G] {n : ℕ} (x : Fin (n + 1) → G) :
    (Fin.last n).contractNth (· * ·) x = x ∘ Fin.castSucc := by
  funext i
  exact Fin.contractNth_apply_of_lt _ _ _ _ i.isLt

-- For commuting elements the interior bar faces cancel by adjacent swaps. Rotation pairs the end faces.
private lemma alt_cycle {G : Type} [Group G] {n : ℕ} (x : Fin (n + 1) → G)
    (hx : ∀ i j, Commute (x i) (x j)) :
    groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) n (alt x) = 0 := by
  classical
  rw [alt, map_sum]
  have hd (g : Fin (n+1) → G) (a : ℚ) :
      groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) n (single g a) =
        single (fun i : Fin n => g i.succ) a + ∑ j : Fin (n+1),
          (-1 : ℚ) ^ ((j : ℕ) + 1) • single (j.contractNth (· * ·) g) a := by
    rw [groupHomology.inhomogeneousChains.d_single]
    rfl
  simp only [hd, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [Fin.sum_univ_castSucc]
  have hi (j : Fin n) :
      (∑ σ : Equiv.Perm (Fin (n + 1)), (-1 : ℚ) ^ ((j : ℕ) + 1) •
        single (j.castSucc.contractNth (· * ·) (x ∘ σ)) (permutationSign σ)) = 0 := by
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j.castSucc j.succ
    let f (σ : Equiv.Perm (Fin (n + 1))) := (-1 : ℚ) ^ ((j : ℕ) + 1) •
        single (j.castSucc.contractNth (· * ·) (x ∘ σ)) (permutationSign σ)
    have hτ : permutationSign τ = -1 := by
      have hne : j.castSucc ≠ j.succ := fun h => by
        have he := congrArg Fin.val h
        simp at he
      simp [permutationSign, τ, Equiv.Perm.sign_swap hne]
    change ∑ σ, f σ = 0
    have hneg (σ : Equiv.Perm (Fin (n + 1))) : f (σ * τ) = -f σ := by
      change _ • single _ (permutationSign (σ * τ)) = -(_ • single _ (permutationSign σ))
      rw [show j.castSucc.contractNth (· * ·) (x ∘ (σ * τ : Equiv.Perm (Fin (n + 1)))) =
        j.castSucc.contractNth (· * ·) (x ∘ σ) from face_swap x hx j σ]
      simp only [permutationSign_mul, hτ, mul_neg, mul_one, single_neg, smul_neg]
    have hsum := Equiv.sum_comp (Equiv.mulRight τ) f
    change ∑ σ, f (σ * τ) = ∑ σ, f σ at hsum
    simp only [hneg, Finset.sum_neg_distrib] at hsum
    have hh : (2 : ℚ) • (∑ σ, f σ) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hsum.symm
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  simp only [Fin.val_castSucc, hi, Finset.sum_const_zero, zero_add, Fin.val_last, contract_last]
  let f (σ : Equiv.Perm (Fin (n + 1))) := single (x ∘ σ ∘ Fin.castSucc) (permutationSign σ)
  let τ := finRotate (n + 1)
  have hτ : permutationSign τ = (-1 : ℚ) ^ n := by
    simp [permutationSign, τ, sign_finRotate]
  have hstep (σ : Equiv.Perm (Fin (n + 1))) :
      f (σ * τ) = (-1 : ℚ) ^ n • single (fun i : Fin n => (x ∘ σ) i.succ) (permutationSign σ) := by
    have hface : x ∘ (σ * τ : Equiv.Perm (Fin (n+1))) ∘ Fin.castSucc =
        fun i : Fin n => (x ∘ σ) i.succ := by
      funext i
      simp [τ]
    dsimp only [f]
    rw [hface, permutationSign_mul, hτ, smul_single, smul_eq_mul, mul_comm]
  have hsum := Equiv.sum_comp (Equiv.mulRight τ) f
  change ∑ σ, f (σ * τ) = ∑ σ, f σ at hsum
  simp only [hstep, ← Finset.smul_sum] at hsum
  change _ + ∑ σ, (-1 : ℚ) ^ (n + 1) • f σ = 0
  rw [← Finset.smul_sum, ← hsum, pow_succ, mul_neg, mul_one, neg_smul,
    smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp


open Matrix


private def path {X R : Type*} [Ring R] :
    (n : ℕ) → (Fin n → X → R) → (Fin (n + 1) → X) → R
  | 0, _, _ => 1
  | n + 1, a, v => (a 0 (v 1) - a 0 (v 0)) * path n (Fin.tail a) (Fin.tail v)

private lemma path_eq_prod {X R : Type*} [Ring R] (n : ℕ)
    (a : Fin n → X → R) (v : Fin (n + 1) → X) :
    path n a v = (List.ofFn fun i : Fin n => a i (v i.succ) - a i (v i.castSucc)).prod := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path, List.ofFn_succ, List.prod_cons, ih]
    rfl

private lemma del_succ_succ {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    j.succ.succAbove i.succ = (j.succAbove i).succ := by
  by_cases h : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt]
    · exact Fin.castSucc_succ i
    · rw [Fin.castSucc_succ, Fin.succ_lt_succ_iff]
      exact h
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),
      Fin.succAbove_of_le_castSucc]
    rw [Fin.castSucc_succ, Fin.succ_le_succ_iff]
    exact le_of_not_gt h

-- Deleting an interior vertex merges two differences. The alternating face sum cancels by induction.
private lemma path_closed {X R : Type*} [Ring R] (n : ℕ)
    (a : Fin n → X → R) (v : Fin (n + 2) → X) :
    (∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) * path n a (v ∘ j.succAbove)) = 0 := by
  induction n with
  | zero => simp [path, Fin.sum_univ_succ]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one]
    have d0 : v ∘ (0 : Fin (n + 3)).succAbove = Fin.tail v := rfl
    have d1 : (1 : Fin (n + 3)).succAbove 0 = 0 := by
      apply Fin.succAbove_of_castSucc_lt
      exact Nat.zero_lt_succ 0
    have d1t : Fin.tail (v ∘ (1 : Fin (n + 3)).succAbove) = Fin.tail (Fin.tail v) := by
      funext i
      change v ((1 : Fin (n + 3)).succAbove i.succ) = v i.succ.succ
      rw [Fin.succAbove_of_le_castSucc]
      exact Nat.succ_le_succ (Nat.zero_le _)
    have ds (j : Fin (n + 1)) :
        Fin.tail (v ∘ j.succ.succ.succAbove) = Fin.tail v ∘ j.succ.succAbove := by
      funext i
      exact congrArg v (del_succ_succ j.succ i)
    have dz (j : Fin (n + 1)) : j.succ.succ.succAbove 0 = 0 := by
      apply Fin.succAbove_of_castSucc_lt
      exact Nat.zero_lt_succ _
    have dOne (j : Fin (n + 1)) : j.succ.succ.succAbove 1 = 1 := by
      apply Fin.succAbove_of_castSucc_lt
      exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
    have ih' := ih (Fin.tail a) (Fin.tail v)
    rw [Fin.sum_univ_succ] at ih'
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ] at ih'
    have hs :
        (∑ j : Fin (n + 1), (-1 : R) ^ ((j : ℕ) + 1 + 1) *
            path (n + 1) a (v ∘ j.succ.succ.succAbove)) =
          -(a 0 (v 1) - a 0 (v 0)) *
            ∑ j : Fin (n + 1), (-1 : R) ^ ((j : ℕ) + 1) *
              path n (Fin.tail a) (Fin.tail v ∘ j.succ.succAbove) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [path]
      simp only [Function.comp_apply, dz, dOne, ds, pow_succ (-1 : R) ((j : ℕ) + 1), mul_neg,
        mul_one, neg_mul]
      have hcomm : Commute ((-1 : R) ^ ((j : ℕ) + 1)) (a 0 (v 1) - a 0 (v 0)) :=
        ((Commute.one_left _).neg_left).pow_left _
      rw [← mul_assoc, hcomm.eq, mul_assoc]
    change path (n + 1) a (v ∘ (0 : Fin (n + 3)).succAbove) +
      ((-1 : R) * path (n + 1) a (v ∘ (1 : Fin (n + 3)).succAbove) + _) = 0
    rw [hs, d0, path, path]
    simp only [Function.comp_apply, d1, d1t, Fin.tail, Fin.succAbove_of_le_castSucc
      (1 : Fin (n + 3)) (1 : Fin (n + 2)) (by exact Nat.le_refl 1)]
    have ih'' :
        (∑ j : Fin (n + 1), (-1 : R) ^ ((j : ℕ) + 1) *
          path n (Fin.tail a) (Fin.tail v ∘ j.succ.succAbove)) =
        -path n (Fin.tail a) (Fin.tail (Fin.tail v)) := by
      apply eq_neg_of_add_eq_zero_left
      rw [add_comm]
      exact ih'
    rw [ih'']
    have h : Fin.succ (0 : Fin (n + 2)) = (1 : Fin (n + 3)) := rfl
    simp only [h]
    noncomm_ring

open CategoryTheory Finsupp

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
private abbrev LinGroup := GL (Fin 3) ℂ
private abbrev CDer := Derivation ℚ ℂ ℂ

private def logD (D : CDer) (g : LinGroup) : Mat :=
  (g : Mat).map D * ((g⁻¹ : LinGroup) : Mat)

private def conjugate (g : LinGroup) (X : Mat) : Mat :=
  (g : Mat) * X * ((g⁻¹ : LinGroup) : Mat)

private lemma conjugate_mul (g : LinGroup) (X Y : Mat) :
    conjugate g (X * Y) = conjugate g X * conjugate g Y := by
  simp only [conjugate, mul_assoc]
  rw [← mul_assoc ((g⁻¹ : LinGroup) : Mat), Units.inv_mul, one_mul]

private lemma conjugate_sub (g : LinGroup) (X Y : Mat) :
    conjugate g (X - Y) = conjugate g X - conjugate g Y := by
  simp only [conjugate, mul_sub, sub_mul]

private lemma trace_conjugate (g : LinGroup) (X : Mat) :
    (conjugate g X).trace = X.trace := by
  rw [conjugate, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

private lemma map_mat_mul (D : CDer) (A B : Mat) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib, Matrix.add_apply]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]

private lemma logD_mul (D : CDer) (g h : LinGroup) :
    logD D (g * h) = logD D g + conjugate g (logD D h) := by
  simp only [logD, conjugate, _root_.mul_inv_rev, Units.val_mul, map_mat_mul, add_mul]
  have h1 : (g : Mat).map D * (h : Mat) * (((h⁻¹ : LinGroup) : Mat) * ((g⁻¹ : LinGroup) : Mat)) =
      (g : Mat).map D * ((g⁻¹ : LinGroup) : Mat) := by
    rw [mul_assoc, ← mul_assoc (h : Mat), Units.mul_inv, one_mul]
  rw [h1]
  simp only [mul_assoc]

private lemma path_log_translate (n : ℕ) (D : Fin n → CDer) (g : LinGroup)
    (v : Fin (n+1) → LinGroup) :
    path n (fun i => logD (D i)) (fun i => g * v i) =
      conjugate g (path n (fun i => logD (D i)) v) := by
  induction n with
  | zero => simp [path, conjugate]
  | succ n ih =>
    simp only [path, logD_mul, add_sub_add_left_eq_sub, ← conjugate_sub]
    rw [conjugate_mul]
    congr 1
    exact ih (Fin.tail D) (Fin.tail v)

-- Prefixes turn the logarithmic derivatives into a homogeneous path. Trace removes its common conjugation.
private def traceCochain {G : Type} [Group G] (ρ : G →* LinGroup) (n : ℕ)
    (D : Fin n → CDer) (g : Fin n → G) : ℂ :=
  (path n (fun i => logD (D i)) (ρ ∘ Fin.partialProd g)).trace

private lemma trace_cocycle {G : Type} [Group G] (ρ : G →* LinGroup) (n : ℕ)
    (D : Fin n → CDer) (g : Fin (n+1) → G) :
    traceCochain ρ n D (fun i => g i.succ) +
      ∑ j : Fin (n+1), (-1 : ℂ) ^ ((j : ℕ)+1) *
        traceCochain ρ n D (j.contractNth (· * ·) g) = 0 := by
  let v : Fin (n+2) → LinGroup := ρ ∘ Fin.partialProd g
  have h := congrArg (Matrix.trace : Mat → ℂ)
    (path_closed n (fun i => logD (D i)) v)
  simp only [Matrix.trace_zero, Matrix.trace_sum] at h
  have htrace (j : Fin (n+2)) :
      ((-1 : Mat) ^ (j : ℕ) * path n (fun i => logD (D i)) (v ∘ j.succAbove)).trace =
      (-1 : ℂ) ^ (j : ℕ) * (path n (fun i => logD (D i)) (v ∘ j.succAbove)).trace := by
    generalize path n (fun i => logD (D i)) (v ∘ j.succAbove) = W
    induction (j : ℕ) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_neg, mul_one, neg_mul, Matrix.trace_neg, ih, pow_succ, mul_neg,
        mul_one, neg_mul]
  simp only [htrace] at h
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ] at h
  have hfirst : (v ∘ Fin.succ) = fun i : Fin (n+1) =>
      ρ (g 0) * (ρ ∘ Fin.partialProd (Fin.tail g)) i := by
    funext i
    simp only [v, Function.comp_apply, Fin.partialProd_succ', map_mul]
  rw [hfirst, path_log_translate, trace_conjugate] at h
  change traceCochain ρ n D (Fin.tail g) + _ = 0
  simpa only [traceCochain, Fin.partialProd_contractNth, v, Function.comp_assoc] using h

private def traceOnChains {G : Type} [Group G] (ρ : G →* LinGroup) (n : ℕ)
    (D : Fin n → CDer) : ((Fin n → G) →₀ ℚ) →ₗ[ℚ] ℂ :=
  Finsupp.lsum ℚ fun g => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (traceCochain ρ n D g)

private lemma trace_boundary {G : Type} [Group G] (ρ : G →* LinGroup) (n : ℕ)
    (D : Fin n → CDer) (c : (Fin (n+1) → G) →₀ ℚ) :
    traceOnChains ρ n D (groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) n c) = 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, add_zero]
  | single g a =>
    rw [groupHomology.inhomogeneousChains.d_single]
    change traceOnChains ρ n D (Finsupp.single (fun i : Fin n => g i.succ) a +
      ∑ j : Fin (n+1), (-1 : ℚ) ^ ((j : ℕ)+1) • Finsupp.single (j.contractNth (· * ·) g) a) = 0
    simp only [map_add, map_sum, map_smul, traceOnChains, Finsupp.lsum_single,
      LinearMap.smulRight_apply, LinearMap.id_apply, smul_smul]
    simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one]
    have h := congrArg (fun z : ℂ => (algebraMap ℚ ℂ a) * z) (trace_cocycle ρ n D g)
    simp only [mul_add, Finset.mul_sum, mul_zero] at h
    simpa only [mul_comm (algebraMap ℚ ℂ a), mul_assoc] using h


-- The first and third columns are isotropic and pair nontrivially under the form.
private def splitBasis : LinGroup where
  val := !![1, 0, 1; 0, 1, 0; 1, 0, -1]
  inv := !![(1:ℂ)/2, 0, (1:ℂ)/2; 0, 1, 0; (1:ℂ)/2, 0, -(1:ℂ)/2]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
                  norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
                  norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private def diagUnit (t : ℂˣ) : LinGroup where
  val := diagonal ![(t:ℂ), 1, ↑(t⁻¹ : ℂˣ)]
  inv := diagonal ![↑(t⁻¹ : ℂˣ), 1, (t:ℂ)]
  val_inv := by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
                  simp [diagonal]
  inv_val := by rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
                  simp [diagonal]

private lemma diagUnit_det (t : ℂˣ) : (diagUnit t : Mat).det = 1 := by
  change (diagonal ![(t:ℂ), 1, ↑(t⁻¹ : ℂˣ)]).det = 1
  simp [det_diagonal, Fin.prod_univ_three]

private def splitForm : Mat := !![0, 0, 2; 0, 1, 0; 2, 0, 0]

private lemma splitBasis_form :
    (splitBasis : Mat)ᵀ * OMA.S_mo_476554.formMatrix ℂ * (splitBasis : Mat) = splitForm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [splitBasis, splitForm, OMA.S_mo_476554.formMatrix, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.diagonal, Matrix.transpose_apply]

private lemma diagUnit_form (t : ℂˣ) :
    (diagUnit t : Mat)ᵀ * splitForm * (diagUnit t : Mat) = splitForm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnit, splitForm, Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply] <;>
      field_simp

private def torus (t : ℂˣ) : OMA.S_mo_476554.SO21 ℂ := by
  refine ⟨splitBasis * diagUnit t * splitBasis⁻¹, ?_, ?_⟩
  · simp only [Units.val_mul, Matrix.transpose_mul, mul_assoc]
    calc
      _ = ((splitBasis⁻¹ : LinGroup) : Mat)ᵀ *
        ((diagUnit t : Mat)ᵀ * ((splitBasis : Mat)ᵀ * OMA.S_mo_476554.formMatrix ℂ *
          (splitBasis : Mat)) * (diagUnit t : Mat)) * ((splitBasis⁻¹ : LinGroup) : Mat) := by
            simp only [mul_assoc]
      _ = _ := by
        rw [splitBasis_form, diagUnit_form, ← splitBasis_form]
        calc
          _ = ((splitBasis : Mat) * ((splitBasis⁻¹ : LinGroup) : Mat))ᵀ *
              OMA.S_mo_476554.formMatrix ℂ *
                ((splitBasis : Mat) * ((splitBasis⁻¹ : LinGroup) : Mat)) := by
            simp only [Matrix.transpose_mul, mul_assoc]
          _ = _ := by rw [Units.mul_inv, Matrix.transpose_one, one_mul, mul_one]
  · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, diagUnit_det,
      mul_one, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one]

private def inSplitBasis : OMA.S_mo_476554.SO21 ℂ →* LinGroup :=
  (MulAut.conj splitBasis⁻¹).toMonoidHom.comp (OMA.S_mo_476554.SO21 ℂ).subtype

private lemma inSplitBasis_torus (t : ℂˣ) : inSplitBasis (torus t) = diagUnit t := by
  change splitBasis⁻¹ * (splitBasis * diagUnit t * splitBasis⁻¹) * (splitBasis⁻¹)⁻¹ = _
  group

private lemma inSplitBasis_injective : Function.Injective inSplitBasis :=
  (MulAut.conj splitBasis⁻¹).injective.comp Subtype.val_injective

private lemma torus_commute (s t : ℂˣ) : Commute (torus s) (torus t) := by
  apply inSplitBasis_injective
  simp only [map_mul, inSplitBasis_torus]
  apply Units.ext
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  exact mul_comm _ _

private def tangentDiagonal : Mat := diagonal ![1, 0, -1]

private lemma logD_diag {t : ℂ} (ht : t ≠ 0) (D : CDer) (b : Prop) [Decidable b]
    (hD : D t = if b then t else 0) :
    logD D (diagUnit (Units.mk0 t ht)) = if b then tangentDiagonal else 0 := by
  change (diagonal ![t, 1, t⁻¹]).map D * diagonal ![t⁻¹, 1, t] = _
  have hdiag : (diagonal ![t, 1, t⁻¹]).map D = diagonal ![D t, 0, D (t⁻¹)] := by
    ext i j
    by_cases hij : i = j
    · subst j
      fin_cases i <;> simp
    · simp [diagonal_apply_ne _ hij, map_zero]
  rw [hdiag, diagonal_mul_diagonal, D.leibniz_inv, smul_eq_mul, hD]
  split_ifs
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tangentDiagonal, diagonal, ht]
    field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal]

private lemma diag_commutes (t : ℂˣ) : Commute (diagUnit t : Mat) tangentDiagonal := by
  change diagonal _ * diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

private lemma conjugate_eq_of_commute (g : LinGroup) (X : Mat) (h : Commute (g : Mat) X) :
    conjugate g X = X := by
  rw [conjugate, h.eq, mul_assoc, Units.mul_inv, mul_one]

private lemma traceCochain_torus (n : ℕ) (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0)
    (D : Fin n → CDer) (hD : ∀ i j, D i (t j) = if i = j then t j else 0)
    (σ : Equiv.Perm (Fin n)) :
    traceCochain inSplitBasis n D ((fun i => torus (Units.mk0 (t i) (ht i))) ∘ σ) =
      if σ = 1 then (tangentDiagonal ^ n).trace else 0 := by
  classical
  let g : Fin n → OMA.S_mo_476554.SO21 ℂ := (fun i => torus (Units.mk0 (t i) (ht i))) ∘ σ
  have hg (i : Fin (n+1)) : Commute (inSplitBasis (Fin.partialProd g i) : Mat) tangentDiagonal := by
    refine Fin.inductionOn i ?_ ?_
    · simp [Commute.one_left]
    · intro j hj
      rw [Fin.partialProd_succ, map_mul, Units.val_mul]
      exact hj.mul_left (by
        simpa only [g, Function.comp_apply, inSplitBasis_torus] using
          (diag_commutes (Units.mk0 (t (σ j)) (ht (σ j)))))
  have hm (i : Fin n) :
      logD (D i) (inSplitBasis (Fin.partialProd g i.succ)) -
          logD (D i) (inSplitBasis (Fin.partialProd g i.castSucc)) =
        if i = σ i then tangentDiagonal else 0 := by
    rw [Fin.partialProd_succ, map_mul, logD_mul, add_sub_cancel_left]
    have hh : logD (D i) (inSplitBasis (g i)) =
        if i = σ i then tangentDiagonal else 0 := by
      simpa only [g, Function.comp_apply, inSplitBasis_torus] using
        logD_diag (ht (σ i)) (D i) (i = σ i) (hD i (σ i))
    rw [hh]
    split_ifs
    · exact conjugate_eq_of_commute _ _ (hg _)
    · simp [conjugate]
  rw [traceCochain, path_eq_prod]
  change (List.ofFn (fun i : Fin n => logD (D i) (inSplitBasis (Fin.partialProd g i.succ)) -
    logD (D i) (inSplitBasis (Fin.partialProd g i.castSucc)))).prod.trace = _
  simp only [hm]
  by_cases hs : σ = 1
  · subst σ
    simp [List.ofFn_const, List.prod_replicate]
  · rw [if_neg hs]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ σ i := by
      by_contra! hn
      exact hs (Equiv.ext fun i => (hn i).symm)
    have hz : (0 : Mat) ∈ List.ofFn (fun i : Fin n => if i = σ i then tangentDiagonal else 0) := by
      rw [List.mem_ofFn]
      exact ⟨i, if_neg hi⟩
    rw [List.prod_eq_zero hz, Matrix.trace_zero]

-- Only the identity permutation contributes, and the trace in positive even degree is two.
private lemma trace_on_cycle (n : ℕ) (t : Fin n → ℂ) (ht : ∀ i, t i ≠ 0)
    (D : Fin n → CDer) (hD : ∀ i j, D i (t j) = if i = j then t j else 0)
    (he : Even n) (hn : n ≠ 0) :
    traceOnChains inSplitBasis n D (alt (fun i => torus (Units.mk0 (t i) (ht i)))) = 2 := by
  classical
  simp only [alt, map_sum, traceOnChains, Finsupp.lsum_single, LinearMap.smulRight_apply,
    LinearMap.id_apply, traceCochain_torus n t ht D hD]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [permutationSign, tangentDiagonal, Matrix.diagonal_pow, Matrix.trace_diagonal,
      Fin.sum_univ_succ, hn, he.neg_one_pow]
    ring
  · intro σ _ hs
    simp [hs]
  · simp

private lemma not_subsingleton_of_pairing {G : Type} [Group G] (k : ℕ) (z : chains G (k+1))
    (hz : groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) k z = 0)
    (φ : chains G (k+1) →ₗ[ℚ] ℂ)
    (hφ : ∀ c, φ (groupHomology.inhomogeneousChains.d (Rep.trivial ℚ G ℚ) (k+1) c) = 0)
    (hne : φ z ≠ 0) : ¬ Subsingleton (groupHomology (Rep.trivial ℚ G ℚ) (k+1)) := by
  intro h
  let K := groupHomology.inhomogeneousChains (Rep.trivial ℚ G ℚ)
  have hzero : CategoryTheory.Limits.IsZero (K.homology (k+1)) :=
    ModuleCat.isZero_iff_subsingleton.mpr h
  have hex := (HomologicalComplex.exactAt_iff_isZero_homology K (k+1)).mpr hzero
  have hex' := (HomologicalComplex.exactAt_iff' K (k+2) (k+1) k
    (ChainComplex.prev ℕ (k+1)) (ChainComplex.next_nat_succ k)).mp hex
  let S := K.sc' (k+2) (k+1) k
  have he := (ShortComplex.moduleCat_exact_iff S).mp hex'
  have hzero' : S.g z = 0 := by
    change K.d (k+1) k z = 0
    rw [groupHomology.inhomogeneousChains.d_def]
    exact hz
  obtain ⟨w, hw⟩ := he z hzero'
  change K.d (k+2) (k+1) w = z at hw
  rw [groupHomology.inhomogeneousChains.d_def] at hw
  exact hne ((congrArg φ hw).symm.trans (hφ w))

private lemma nonvanishing (k : ℕ) (hk : Even (k+1)) :
    ¬ Subsingleton (groupHomology (Rep.trivial ℚ (OMA.S_mo_476554.SO21 ℂ) ℚ) (k+1)) := by
  obtain ⟨t, D, ht, hD⟩ := coordinateDerivations (k+1)
  let z := alt (fun i => torus (Units.mk0 (t i) (ht i)))
  refine not_subsingleton_of_pairing k z (alt_cycle _ fun i j => torus_commute _ _)
    (traceOnChains inSplitBasis (k+1) D) (trace_boundary inSplitBasis (k+1) D) ?_
  rw [show traceOnChains inSplitBasis (k+1) D z = 2 from
    trace_on_cycle (k+1) t ht D hD hk (Nat.succ_ne_zero _)]
  norm_num

end MO476554

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476554.main) := by
  rintro ⟨_, N, hN⟩
  exact MO476554.nonvanishing (2*N+1) (by use N+1; omega) (hN (2*N+1+1) (by omega))
