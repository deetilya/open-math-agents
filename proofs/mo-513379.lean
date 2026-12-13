/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 689844bb99705dd86b9ff0b07c7aa5f2f8d8cd89).
Proof from @Halldon (PR #263753, commit e9648a7b7753c56681e398d554169eab3812bdcb).
Source: https://github.com/lefttosolve2/open-math-agents/blob/e9648a7b7753c56681e398d554169eab3812bdcb/proofs/mo-513379.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_513379

/-!
# A critical-value obstruction to grid separation

The logarithmic derivative of P² − id, with P² denoting composition, has a
large nearly constant value in a narrow strip close to a well-separated
root. In the direction of exponential decay we solve the same translated
equation on more than 2k different logarithmic sheets. All the resulting
fixed points are attracting, although the translate has at most 2k critical values.

MathOverflow 513379. Formal statement by Sudharsan Rajendiran.
-/

namespace OrbitPoly
open Polynomial OMA.S_mo_513379

private theorem degree_iter {k : ℕ} {P : ℂ[X]} (hk : 10 ≤ k) (hP : P.natDegree = k) :
    (P.comp P - X).natDegree = k ^ 2 := by
  have hd : (P.comp P).natDegree = k ^ 2 := by rw [natDegree_comp, hP, pow_two]
  rw [natDegree_sub_eq_left_of_natDegree_lt, hd]
  rw [natDegree_X, hd]
  nlinarith

private theorem iter_eq_zero {P : ℂ[X]} {z : ℂ} (hz : z ∈ diskRoots P) :
    P.eval (P.eval z) = z := by
  have hdiv : P - X ∣ P.comp P - P := by
    have h := sub_dvd_eval_sub P X (P.map (C : ℂ →+* ℂ[X]))
    simpa [eval_map, comp] using h
  have hfull : P - X ∣ P.comp P - X := by
    simpa using dvd_add hdiv (dvd_refl (P - X))
  have hroot := (Multiset.mem_filter.mp hz).1
  have hne : quotA P ≠ 0 := by
    intro he
    simp [he] at hroot
  have hev : (quotA P).eval z = 0 := (mem_roots hne).mp hroot
  by_cases hpx : P - X = 0
  · rw [sub_eq_zero.mp hpx]; simp
  have heq : (P - X) * quotA P = P.comp P - X := EuclideanDomain.mul_div_cancel' hpx hfull
  have hz' : (P.comp P - X).eval z = 0 := by rw [← heq, eval_mul, hev, mul_zero]
  simpa [eval_comp, sub_eq_zero] using hz'

private theorem many {k : ℕ} {P : ℂ[X]} (hk : 10 ≤ k) (hP : P.natDegree = k)
    (hc : k ^ 2 ≤ (diskRoots P).card + 2*k) (hn : (diskRoots P).Nodup) :
    k ^ 2 ≤ ((diskRoots P).toFinset.filter (fun z => ‖P.eval z‖ ≤ 1)).card + 5*k := by
  let M := (diskRoots P).toFinset
  let B := M.filter (fun z => ¬ ‖P.eval z‖ ≤ 1)
  have mm (z : ℂ) : z ∈ M ↔ z ∈ diskRoots P := Multiset.mem_toFinset
  have hb (z : ℂ) (hz : z ∈ B) : z ∈ diskRoots P := (mm z).mp (Finset.mem_filter.mp hz).1
  have hi : Set.InjOn P.eval B := by
    intro x hx y hy e
    have h := congrArg P.eval e
    rwa [iter_eq_zero (hb _ hx), iter_eq_zero (hb _ hy)] at h
  have hd : Disjoint M (B.image P.eval) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz'
    exact (Finset.mem_filter.mp hx).2 (Multiset.mem_filter.mp ((mm _).mp hz)).2
  have ha : P.comp P - X ≠ 0 := by
    intro h
    have h' := degree_iter hk hP
    rw [h, natDegree_zero] at h'
    nlinarith
  have sub : M ∪ B.image P.eval ⊆ (P.comp P - X).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots ha, IsRoot.def, eval_sub, eval_X,
      eval_comp, sub_eq_zero]
    rcases Finset.mem_union.mp hz with h|h
    · exact iter_eq_zero ((mm _).mp h)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact congrArg P.eval (iter_eq_zero (hb _ hx))
  have h := (Finset.card_le_card sub).trans
    (Multiset.toFinset_card_le _ |>.trans (card_roots' _))
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hi, degree_iter hk hP] at h
  have hm : M.card = (diskRoots P).card := Multiset.toFinset_card_of_nodup hn
  have he : (M.filter (fun z => ‖P.eval z‖ ≤ 1)).card + B.card = M.card :=
    Finset.card_filter_add_card_filter_not _
  change k^2 ≤ (M.filter (fun z => ‖P.eval z‖ ≤ 1)).card + 5*k
  omega

private theorem sum_bound {T : Finset ℂ} {g : ℂ → ℂ} {M Y : ℝ}
    (ht : (T.card : ℝ) ≤ M) (hy : 0 ≤ Y) (hg : ∀ x ∈ T, ‖g x‖ ≤ Y) :
    ‖∑ x ∈ T, g x‖ ≤ M * Y := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ hg).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht hy

private theorem interp {k : ℕ} {P : ℂ[X]} {S : Finset ℂ} {M : ℝ}
    (hP : P.natDegree = k) (hn : k+1 ≤ S.card)
    (hm : (k:ℝ) + 1 ≤ M)
    (hd : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 1 ≤ ‖z - w‖)
    (hr : ∀ z ∈ S, ‖z‖ ≤ M/2) (he : ∀ z ∈ S, ‖P.eval z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ M/2) : ‖P.derivative.eval z‖ ≤ M^(k+4) := by
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq hn
  have h₁ : 1 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₀ : 0 ≤ M := by linarith
  have htc : (T.card : ℝ) ≤ M := by simpa [ht] using hm
  have hdeg : P.degree < T.card := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [hP, ht]; norm_cast; omega
  have heq := Lagrange.eq_interpolate (v := id) (f := P) (s := T)
    (Set.injOn_id _) hdeg
  rw [heq, Lagrange.interpolate_eq_sum, derivative_sum, eval_finsetSum,
    show k + 4 = (k+3)+1 by omega, pow_succ', show k+3 = (k+2)+1 by omega, pow_succ']
  apply sum_bound htc (by positivity)
  intro x hx
  rw [derivative_C_mul, eval_mul, eval_C, norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) h₀
  · rw [norm_div, norm_prod]
    exact div_le_self (norm_nonneg _) (Finset.one_le_prod fun y hy =>
      hd _ (hT hx) _ (hT (Finset.mem_erase.mp hy).2) (Finset.mem_erase.mp hy).1.symm)
      |>.trans (he _ (hT hx))
  · rw [derivative_prod_finset, eval_finsetSum, pow_succ']
    apply sum_bound ((Nat.cast_le.mpr Finset.card_erase_le).trans htc) (by positivity)
    intro y _
    rw [derivative_X_sub_C, mul_one, eval_prod, norm_prod]
    calc
      _ ≤ ∏ _b ∈ (T.erase x).erase y, M := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
        intro b hb
        simp only [eval_sub, eval_X, eval_C, id_eq]
        apply (norm_sub_le _ _).trans
        have h := hr _ (hT (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)))
        linarith
      _ ≤ M^(k+1) := by
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ h₁
          (Finset.card_erase_le.trans (Finset.card_erase_le.trans ht.le))

private theorem iter_bound {k : ℕ} {P : ℂ[X]} {S : Finset ℂ} {M : ℝ}
    (hk : 10 ≤ k) (hP : P.natDegree = k) (hn : k+1 ≤ S.card)
    (hm : (k:ℝ) + 1 ≤ M)
    (hd : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 1 ≤ ‖z - w‖)
    (hr : ∀ z ∈ S, ‖z‖ ≤ M/2) (he : ∀ z ∈ S, ‖P.eval z‖ ≤ M/2)
    {z : ℂ} (hz : z ∈ S) : ‖(P.comp P - X).derivative.eval z‖ ≤ M^(10*k) := by
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : 2 ≤ M := by linarith
  have h₁ : 1 ≤ M := by linarith
  have h₀ : 0 ≤ M := by linarith
  have hi := @interp k P S M hP hn hm hd hr (fun z hz => (he z hz).trans (by linarith))
  rw [map_sub, derivative_comp, derivative_X, eval_sub, eval_one, eval_mul, eval_comp]
  calc
    _ ≤ ‖P.derivative.eval z‖ * ‖P.derivative.eval (P.eval z)‖ + 1 := by
      simpa using norm_sub_le (P.derivative.eval z * P.derivative.eval (P.eval z)) 1
    _ ≤ M^(k+4) * M^(k+4) + 1 := by
      exact add_le_add_left (mul_le_mul (hi (hr z hz)) (hi (he z hz))
        (norm_nonneg _) (by positivity)) _
    _ ≤ M^((k+4)+(k+4)+1) := by
      rw [← pow_add, pow_succ]
      nlinarith [one_le_pow₀ h₁ (n := (k+4)+(k+4))]
    _ ≤ M^(10*k) := pow_le_pow_right₀ h₁ (by omega)

private theorem few_values {k : ℕ} (P : ℂ[X]) (hk : 10 ≤ k) (hP : P.natDegree = k)
    (e : ℂ) : ∃ C : Finset ℂ, C.card ≤ 2*k ∧
      (∀ z : ℂ, (P.comp P - X + X - Polynomial.C e).derivative.eval z = 0 →
        (P.comp P - X + X - Polynomial.C e).eval z ∈ C) := by
  let A := P.derivative.roots.toFinset
  have hp : P.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have ha : A.card ≤ k := by
    apply (Multiset.toFinset_card_le _).trans
    apply (card_roots' _).trans
    rw [natDegree_derivative, hP]
    omega
  refine ⟨A.image (fun z => P.eval (P.eval z) - e) ∪ A.image (fun z => P.eval z - e), ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (by
      rw [two_mul]
      exact Nat.add_le_add (Finset.card_image_le.trans ha) (Finset.card_image_le.trans ha))
  intro z hz
  simp only [sub_add_cancel, map_sub, derivative_comp, derivative_C, sub_zero, eval_mul,
    eval_sub, eval_C, eval_comp, mul_eq_zero] at hz ⊢
  rcases hz with h|h
  · exact Finset.mem_union_left _ <| Finset.mem_image.mpr
      ⟨z, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h), rfl⟩
  · exact Finset.mem_union_right _ <| Finset.mem_image.mpr
      ⟨P.eval z, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h), rfl⟩

/-- Scale a family of period-two sites to separation 1. Discarding sites whose
partners are outside the disk costs at most the number of omitted roots. -/
theorem sites (k : ℕ) (hk : 10 ≤ k) (P : ℂ[X]) (hP : P.natDegree = k)
    (hc : k^2 ≤ (diskRoots P).card + 2*k) (hn : (diskRoots P).Nodup)
    (hd : ∀ z ∈ diskRoots P, ∀ w ∈ diskRoots P, z ≠ w → 1 / (1000 * (k : ℝ)) ≤ ‖z - w‖) :
    ∃ (f : ℂ[X]) (S : Finset ℂ), f.natDegree = k^2 ∧ k^2 ≤ S.card + 5*k ∧
      (∀ a ∈ S, f.eval a = 0) ∧ (∀ a ∈ S, ‖a‖ ≤ 1000 * (k:ℝ)) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖) ∧
      (∀ a ∈ S, ‖f.derivative.eval a‖ ≤ (10000*(k:ℝ))^(10*k)) ∧
      ∀ e : ℂ, ∃ C : Finset ℂ, C.card ≤ 2*k ∧ (∀ z : ℂ,
        (f + X - Polynomial.C e).derivative.eval z = 0 →
          (f + X - Polynomial.C e).eval z ∈ C) := by
  let D : ℂ := 1000 * (k : ℂ)
  have hnk : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hdD : ‖D‖ = 1000 * (k:ℝ) := by simp [D]
  have hD : D ≠ 0 := norm_pos_iff.mp (by rw [hdD]; linarith)
  let R := C D * P.comp (C D⁻¹ * X)
  have hR : R.natDegree = k := by
    dsimp [R]
    rw [natDegree_C_mul hD, natDegree_comp, natDegree_C_mul_X _ (inv_ne_zero hD), hP, mul_one]
  have hscale (z : ℂ) : R.eval (D*z) = D * P.eval z := by
    simp only [R, eval_mul, eval_C, eval_comp, eval_X, inv_mul_cancel_left₀ hD]
  let A := (diskRoots P).toFinset.filter (fun z => ‖P.eval z‖ ≤ 1)
  have ha (z : ℂ) (hz : z ∈ A) : z ∈ diskRoots P ∧ ‖P.eval z‖ ≤ 1 :=
    ⟨Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
  let S := A.image (fun z => D*z)
  have hcount : k^2 ≤ S.card + 5*k := by
    have hi : Set.InjOn (fun z => D*z) A :=
      fun _ _ _ _ h => mul_left_cancel₀ hD h
    dsimp only [S]
    rw [Finset.card_image_of_injOn hi]
    exact many hk hP hc hn
  have hr : ∀ z ∈ S, ‖z‖ ≤ 1000 * (k:ℝ) := by
    intro a ha'
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha'
    rw [norm_mul, ← hdD]
    exact mul_le_of_le_one_right (norm_nonneg _) (Multiset.mem_filter.mp (ha z hz).1).2
  have hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖ := by
    intro a ha' b hb' h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb'
    rw [← mul_sub, norm_mul, hdD, mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < 1000 * (k:ℝ))).mp
      (hd z (ha z hz).1 w (ha w hw).1 (fun e => h (congrArg (D * ·) e)))
  refine ⟨R.comp R - X, S, degree_iter hk hR, hcount, ?_, hr, hsep, ?_, few_values R hk hR⟩
  · intro a ha'
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha'
    rw [eval_sub, eval_comp, hscale, hscale, iter_eq_zero (ha z hz).1, eval_X, sub_self]
  · have hmany : k+1 ≤ S.card := by nlinarith
    intro a ha'
    refine iter_bound hk hR hmany (by linarith) hsep
      (fun z hz => (hr z hz).trans (by linarith)) ?_ ha'
    intro b hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    rw [hscale, norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg D) (ha z hz).2).trans
    rw [hdD]
    linarith

end OrbitPoly
namespace OrbitPoly
open Polynomial

private theorem product_log (R : Multiset ℂ) (z : ℂ) (h : ∀ b ∈ R, z ≠ b) :
    let p := (R.map (fun b => X - C b)).prod
    p.eval z ≠ 0 ∧ p.derivative.eval z = p.eval z * (R.map (fun b => (z-b)⁻¹)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons x R ih =>
    have hx := sub_ne_zero.mpr (h x (Multiset.mem_cons_self ..))
    have hR := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    dsimp only at hR ⊢
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
      derivative_X_sub_C, eval_mul, eval_add, eval_one, eval_sub, eval_X, eval_C, hR.2]
    refine ⟨mul_ne_zero hx hR.1, ?_⟩
    rw [mul_add, mul_right_comm (z-x) _ (z-x)⁻¹, mul_inv_cancel₀ hx]
    ring

theorem factorize (f : ℂ[X]) (hf : f ≠ 0) (S : Finset ℂ)
    (hs : ∀ a ∈ S, f.eval a = 0) :
    ∃ (T : Multiset ℂ) (c : ℂ), S.card + T.card = f.natDegree ∧ ∀ a ∈ S,
      f.derivative.eval a = c * (∏ b ∈ S.erase a, (a-b)) * (T.map (fun b => a-b)).prod ∧
      (∀ z : ℂ, f.eval z = c * (z-a) * (∏ b ∈ S.erase a, (z-b)) *
        (T.map (fun b => z-b)).prod) ∧
      ∀ z : ℂ, (∀ b ∈ S, z ≠ b) → (∀ b ∈ T, z ≠ b) → f.eval z ≠ 0 ∧
        f.derivative.eval z / f.eval z =
          (z-a)⁻¹ + (∑ b ∈ S.erase a, (z-b)⁻¹) + (T.map (fun b => (z-b)⁻¹)).sum := by
  have hs' : S.val ≤ f.roots := (Multiset.le_iff_subset S.nodup).mpr
    (fun a ha => (mem_roots hf).mpr (hs a ha))
  let T := f.roots - S.val
  have hT : f.roots = S.val + T := by
    rw [add_comm]
    exact (Multiset.sub_add_cancel hs').symm
  refine ⟨T, f.leadingCoeff, ?_, ?_⟩
  · rw [(IsAlgClosed.splits f).natDegree_eq_card_roots, hT, Multiset.card_add]
    rfl
  intro a ha
  have hr : f.roots = a ::ₘ ((S.erase a).val + T) := by
    rw [hT, Finset.erase_val, ← Multiset.cons_add, Multiset.cons_erase (show a ∈ S.val from ha)]
  have heq := (IsAlgClosed.splits f).eq_prod_roots
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [heq, hr]
    simp only [Multiset.map_cons, Multiset.prod_cons, derivative_mul,
      derivative_X_sub_C, eval_mul, eval_C, eval_add, eval_sub, eval_X,
      sub_self, zero_mul, add_zero, one_mul, eval_multiset_prod, Multiset.map_map,
      Function.comp_def, Multiset.map_add, Multiset.prod_add, Finset.prod_eq_multiset_prod]
    ring
  · intro z
    conv_lhs => rw [heq, hr]
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_C, eval_sub, eval_X,
      eval_multiset_prod, Multiset.map_map, Function.comp_def, Multiset.map_add,
      Multiset.prod_add, Finset.prod_eq_multiset_prod]
    ring
  · intro z hS hz
    have hR : ∀ b ∈ f.roots, z ≠ b := by
      rw [hT]
      intro b hb
      exact (Multiset.mem_add.mp hb).elim (hS b) (hz b)
    have he := product_log _ z hR
    have hne : f.eval z ≠ 0 := fun h => hR z ((mem_roots hf).mpr h) rfl
    refine ⟨hne, (div_eq_iff hne).mpr ?_⟩
    conv_lhs => rw [heq, derivative_C_mul, eval_mul, eval_C, he.2]
    rw [← mul_assoc, ← eval_C (a := f.leadingCoeff) (x := z), ← eval_mul, ← heq, hr,
      Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
      Finset.sum_eq_multiset_sum]
    ring

end OrbitPoly
namespace OrbitPoly

private theorem reciprocal_err (n : ℝ) (hn : 0 < n) (a b z : ℂ)
    (hab : a ≠ b) (hz : ‖z-a‖ ≤ 2*n) (hb : 1/n ≤ ‖z-b‖) :
    ‖(z-b)⁻¹ - (a-b)⁻¹‖ ≤ 2*n*(1+2*n^2)*(‖a-b‖⁻¹)^2 := by
  have hb' : 0 < ‖z-b‖ := lt_of_lt_of_le (by positivity) hb
  have ha' : 0 < ‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have h' : ‖a-b‖ ≤ (1 + 2*n^2) * ‖z-b‖ := by
    have h := (div_le_iff₀ hn).mp hb
    have he : a-b = z-b - (z-a) := by abel
    rw [he]
    apply (norm_sub_le _ _).trans
    nlinarith [mul_le_mul_of_nonneg_left h hn.le]
  rw [inv_sub_inv (norm_pos_iff.mp hb') (sub_ne_zero.mpr hab),
    sub_sub_sub_cancel_right, norm_div, norm_mul, norm_sub_rev a, inv_pow, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = ‖z-a‖ * ‖a-b‖ * ‖a-b‖ := by ring
    _ ≤ (2*n) * ((1+2*n^2) * ‖z-b‖) * ‖a-b‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz h' ha'.le (by positivity)) ha'.le
    _ = _ := by ring

private theorem remote (n : ℝ) (hn : 1 ≤ n) (T : Multiset ℂ) (a z : ℂ)
    (ht : ∀ b ∈ T, 10*n^2 ≤ ‖a-b‖) (hc : (T.card : ℝ) ≤ 5*n^16)
    (hz : ‖z-a‖ ≤ 2*n) :
    ‖(T.map (fun b => (z-b)⁻¹)).sum‖ ≤ (5/8) * n^14 := by
  have hp : 0 < n := by linarith
  have hbound : ∀ b ∈ T, ‖(z-b)⁻¹‖ ≤ (8*n^2)⁻¹ := by
    intro b hb
    have he : a-b = z-b - (z-a) := by abel
    have hh := ht b hb
    rw [he] at hh
    have h' : 8*n^2 ≤ ‖z-b‖ := by nlinarith [norm_sub_le (z-b) (z-a)]
    rw [norm_inv]
    exact (inv_le_inv₀ ((by positivity : 0 < 8*n^2).trans_le h') (by positivity)).mpr h'
  apply (norm_multiset_sum_le _).trans
  apply (Multiset.sum_le_card_nsmul _ ((8*n^2)⁻¹) ?_).trans
  · simp only [Multiset.card_map, nsmul_eq_mul]
    calc
      _ ≤ (5*n^16) * (8*n^2)⁻¹ := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hw
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hu
    exact hbound b hb

theorem logder (n : ℝ) (hn : 10^40 ≤ n) (S : Finset ℂ) (T : Multiset ℂ) (a z : ℂ)
    (hs : ∀ b ∈ S, a ≠ b) (ht : ∀ b ∈ T, 10*n^2 ≤ ‖a-b‖)
    (hc : (T.card : ℝ) ≤ 5*n^16) (h2 : (∑ b ∈ S, (‖a-b‖⁻¹)^2) ≤ n^5)
    (hz : ‖z-a‖ ≤ 2*n) (ha : 1/n ≤ ‖z-a‖) (hd : ∀ b ∈ S, 1/n ≤ ‖z-b‖) :
    ‖(z-a)⁻¹ + (∑ b ∈ S, (z-b)⁻¹) + (T.map (fun b => (z-b)⁻¹)).sum -
      (∑ b ∈ S, (a-b)⁻¹)‖ ≤ n^14 := by
  have hn' : 100 ≤ n := by linarith
  have h₁ : 1 ≤ n := by linarith
  have hp : 0 < n := by linarith
  have h₀ : ‖(z-a)⁻¹‖ ≤ n := by
    rw [norm_inv, inv_le_comm₀ ((by positivity : 0 < 1/n).trans_le ha) hp]
    simpa only [one_div] using ha
  have hS : ‖∑ b ∈ S, ((z-b)⁻¹ - (a-b)⁻¹)‖ ≤ 2*n*(1+2*n^2)*n^5 := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum fun b hb => reciprocal_err n hp a b z (hs b hb) hz (hd b hb)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have he (x y t u : ℂ) : x+y+t-u = x+(y-u)+t := by abel
  rw [he, ← Finset.sum_sub_distrib]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ hS))
    (remote n h₁ T a z ht hc hz)).trans
  have h6 : n^6 ≤ n^13 := pow_le_pow_right₀ h₁ (by decide)
  have h8 : n^8 ≤ n^13 := pow_le_pow_right₀ h₁ (by decide)
  have h1 : n^1 ≤ n^13 := pow_le_pow_right₀ h₁ (by decide)
  nlinarith [mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ n^13)]

end OrbitPoly
namespace OrbitPacking

namespace Grid

private noncomputable def box (x : ℂ) := (⌊2 * x.re⌋, ⌊2 * x.im⌋)

private theorem coord {x y : ℝ} (h : ⌊2 * x⌋ = ⌊2 * y⌋) : |x - y| < 1 / 2 := by
  have h₁ := Int.floor_le (2 * x)
  have h₂ := Int.lt_floor_add_one (2 * x)
  rw [h] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le (2 * y), Int.lt_floor_add_one (2 * y)]

private theorem close {x y : ℂ} (h : box x = box y) : ‖x - y‖ < 1 := by
  have hr : |x.re - y.re| < 1 / 2 := coord (congrArg Prod.fst h)
  have hi : |x.im - y.im| < 1 / 2 := coord (congrArg Prod.snd h)
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith

private noncomputable def line (R : ℝ) := Finset.Icc ⌊-(2 * R)⌋ ⌊2 * R⌋

private theorem line_bound (R : ℝ) (hR : 0 ≤ R) : ((line R).card : ℝ) ≤ 4 * R + 2 := by
  have h : ⌊-(2 * R)⌋ ≤ ⌊2 * R⌋ := Int.floor_mono (by linarith)
  rw [line, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (2 * R), Int.lt_floor_add_one (-(2 * R))]

private theorem mem_line {x R : ℝ} (h : |x| ≤ R) : ⌊2 * x⌋ ∈ line R := by
  rw [line, Finset.mem_Icc]
  constructor <;> exact Int.floor_mono (by linarith [abs_le.mp h])


private theorem real_bound (S : Finset ℂ)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖) (u : ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hr : ∀ a ∈ S, ‖a-u‖ ≤ R) : (S.card : ℝ) ≤ (4*R+4)^2 := by
  let T := line R
  have hc : (T.card : ℝ) ≤ 4 * R + 4 := (line_bound R hR).trans (by linarith)
  have hb : S.card ≤ (T ×ˢ T).card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ box (z - u))
    · intro a ha
      exact Finset.mem_product.mpr
        ⟨mem_line ((Complex.abs_re_le_norm _).trans (hr a ha)),
          mem_line ((Complex.abs_im_le_norm _).trans (hr a ha))⟩
    · intro a ha b hb h
      by_contra hn
      have he : ‖a - u - (b - u)‖ < 1 := close h
      rw [sub_sub_sub_cancel_right] at he
      exact (hd a ha b hb hn).not_gt he
  rw [Finset.card_product] at hb
  calc
    _ ≤ (T.card : ℝ) * (T.card : ℝ) := by exact_mod_cast hb
    _ ≤ _ := by rw [sq]; gcongr

end Grid

open Grid in
theorem packing (S : Finset ℂ)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖) (u : ℂ) (R : ℕ)
    (hr : ∀ a ∈ S, ‖a-u‖ ≤ (R : ℝ)) : S.card ≤ (4*R+4)^2 := by
  exact_mod_cast real_bound S hd u R (by positivity) hr

namespace Grid

private theorem shell (N : ℝ) (j : ℕ) (hN : 2 ≤ (N : ℝ)) (hj : j ≤ 16)
    (S : Finset ℂ) (a : ℂ)
    (hd : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → 1 ≤ ‖b-c‖)
    (hl : ∀ b ∈ S, N^j ≤ ‖a-b‖)
    (hr : ∀ b ∈ S, ‖a-b‖ < N^(j+1)) :
    (∑ b ∈ S, ‖a-b‖⁻¹) ≤ 64 * N^18 ∧
      (∑ b ∈ S, (‖a-b‖⁻¹)^2) ≤ 64 * N^2 := by
  have h₁ : 1 ≤ (N : ℝ) := by linarith
  have hp : 0 < (N : ℝ) := by linarith
  have hc : (S.card : ℝ) ≤ 64 * N^2 * (N^j)^2 := by
    have hc' := real_bound S hd a (N^(j+1)) (by positivity) (by
      intro b h
      rw [norm_sub_rev]
      exact (hr b h).le)
    calc
      _ ≤ (8 * N^(j+1))^2 := by
        apply hc'.trans
        have : 1 ≤ N^(j+1) := one_le_pow₀ h₁
        gcongr
        linarith
      _ = _ := by rw [pow_succ]; ring
  have h (b : ℂ) (hb : b ∈ S) : ‖a-b‖⁻¹ ≤ (N^j)⁻¹ :=
    inv_anti₀ (by positivity) (hl b hb)
  constructor
  · calc
      _ ≤ ∑ _b ∈ S, (N^j)⁻¹ := Finset.sum_le_sum h
      _ = S.card * (N^j)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 64 * N^2 * (N^j)^2 * (N^j)⁻¹ := by gcongr
      _ = 64 * N^2 * N^j := by field_simp
      _ ≤ 64 * N^2 * N^16 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ ∑ _b ∈ S, ((N^j)⁻¹)^2 := Finset.sum_le_sum fun b hb ↦ by
        gcongr
        exact hl b hb
      _ = S.card * ((N^j)⁻¹)^2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 64 * N^2 * (N^j)^2 * ((N^j)⁻¹)^2 := by gcongr
      _ = _ := by field_simp

private theorem moments (N : ℝ) (hN : 2 ≤ (N : ℝ)) (a : ℂ) (j : ℕ) (hj : j ≤ 17)
    (S : Finset ℂ) (hd : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → 1 ≤ ‖b-c‖)
    (hl : ∀ b ∈ S, 1 ≤ ‖a-b‖) (hr : ∀ b ∈ S, ‖a-b‖ < N^j) :
    (∑ b ∈ S, ‖a-b‖⁻¹) ≤ j * (64 * N^18) ∧
      (∑ b ∈ S, (‖a-b‖⁻¹)^2) ≤ j * (64 * N^2) := by
  induction j generalizing S with
  | zero =>
    have he : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro b h
      simpa using (lt_of_le_of_lt (hl b h) (hr b h))
    simp [he]
  | succ j ih =>
    let p (b : ℂ) := ‖a-b‖ < N^j
    have hsub (T : Finset ℂ) (h : T ⊆ S) (b : ℂ) (hb : b ∈ T) (c : ℂ) (hc : c ∈ T) :=
      hd b (h hb) c (h hc)
    have hi := ih (by omega) (S.filter p) (hsub _ (Finset.filter_subset _ _))
      (fun b hb ↦ hl b (Finset.mem_filter.mp hb).1) (fun _ hb ↦ (Finset.mem_filter.mp hb).2)
    have hh := shell N j hN (by omega) (S.filter fun b ↦ ¬p b) a
      (hsub _ (Finset.filter_subset _ _))
      (fun _ hb ↦ le_of_not_gt (Finset.mem_filter.mp hb).2)
      (fun b hb ↦ hr b (Finset.mem_filter.mp hb).1)
    rw [← Finset.sum_filter_add_sum_filter_not S p, ← Finset.sum_filter_add_sum_filter_not S p
      (fun b ↦ (‖a-b‖⁻¹)^2), Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact ⟨add_le_add hi.1 hh.1, add_le_add hi.2 hh.2⟩

/-- The first moment is at most N^19, and the second at most N^5, uniformly on S. -/
private theorem site_bounds (N : ℝ) (hN : 10^40 ≤ N)
    (S : Finset ℂ) (hr : ∀ a ∈ S, ‖a‖ ≤ 1000 * N^16)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖)
    (a : ℂ) (ha : a ∈ S) :
    ‖∑ b ∈ S.erase a, (a-b)⁻¹‖ ≤ N^19 ∧
      (∑ b ∈ S.erase a, (‖a-b‖⁻¹)^2) ≤ N^5 := by
  have hN' : 2001 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have h₁ : 1 ≤ (N : ℝ) := by linarith
  have hmem (b : ℂ) (h : b ∈ S.erase a) : b ∈ S := Finset.mem_of_mem_erase h
  obtain ⟨hf, hs⟩ := moments N (by linarith) a 17 le_rfl (S.erase a)
    (fun b hb c hc ↦ hd b (hmem b hb) c (hmem c hc))
    (fun b hb ↦ hd a ha b (hmem b hb) (Finset.mem_erase.mp hb).1.symm)
    (by
      intro b hb
      calc
        ‖a - b‖ ≤ 2000 * N^16 := by
          linarith [norm_sub_le a b, hr a ha, hr b (hmem b hb)]
        _ < N^17 := by
          rw [show 17 = 16+1 from rfl, pow_succ _ 16, mul_comm (2000 : ℝ)]
          gcongr
          linarith)
  norm_num only [Nat.cast_ofNat] at hf hs
  constructor
  · calc
      _ ≤ ∑ b ∈ S.erase a, ‖a-b‖⁻¹ := by
        simpa only [norm_inv] using norm_sum_le (S.erase a) (fun b ↦ (a-b)⁻¹)
      _ ≤ _ := hf.trans (by
        rw [← mul_assoc, show 19 = 18+1 from rfl, pow_succ _ 18, mul_comm ((N : ℝ)^18)]
        gcongr
        linarith)
  · apply hs.trans
    rw [← mul_assoc, show 5 = 3+2 from rfl, pow_add]
    gcongr
    apply le_trans _ (le_self_pow₀ h₁ (show 3 ≠ 0 by decide))
    linarith

/-- The ordered pair contributions add to one for every pair of distinct sites. -/
private theorem sym_sum (S : Finset ℂ) :
    (S.card : ℝ) * (S.card - 1 : ℝ) ≤
      2 * ∑ a ∈ S, ‖a‖ * ‖∑ b ∈ S.erase a, (a-b)⁻¹‖ := by
  let F (a b : ℂ) := a * (a - b)⁻¹
  have hF (a b : ℂ) : F a b + F b a = if b = a then 0 else 1 := by
    by_cases h : b = a
    · subst b; simp [F]
    rw [if_neg h]
    dsimp [F]
    rw [← neg_sub a b, inv_neg, mul_neg, ← sub_eq_add_neg, ← sub_mul,
      mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm h))]
  have hG (a : ℂ) (ha : a ∈ S) :
      (∑ b ∈ S, F a b) = a * ∑ b ∈ S.erase a, (a-b)⁻¹ := by
    rw [Finset.sum_erase_eq_sub ha, sub_self, inv_zero, sub_zero, Finset.mul_sum]
  have htot : (2:ℂ) * (∑ a ∈ S, ∑ b ∈ S, F a b) = S.card * (S.card - 1 : ℂ) := by
    rw [two_mul]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _a ∈ S, ((S.card : ℂ) - 1) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.sum_add_distrib]
        simp_rw [hF, show ∀ b : ℂ, (if b = a then (0:ℂ) else 1) =
          1 - if b = a then 1 else 0 from by intro b; split <;> simp]
        simp [Finset.sum_sub_distrib, ha]
      _ = _ := by simp [mul_sub]
  calc
    _ ≤ ‖((S.card : ℝ) * (S.card - 1 : ℝ) : ℝ)‖ := Real.le_norm_self _
    _ = ‖(2:ℂ) * (∑ a ∈ S, ∑ b ∈ S, F a b)‖ := by
      rw [← Complex.norm_real, htot]
      push_cast
      rfl
    _ ≤ _ := by
      rw [norm_mul, Complex.norm_ofNat]
      gcongr
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro a ha
      rw [hG a ha, norm_mul]

private theorem mass_bound (N s b : ℝ) (hn : 10^40 ≤ N)
    (hc : (N^16)^2 ≤ s + 5*N^16) (hu : s ≤ (N^16)^2)
    (hb : b ≤ 5 * N^16 * (40 * N^2 + 4)^2) :
    2 * (1000 * N^16 * (s * (N^16/10000) + b * N^19)) < s * (s - 1) := by
  have h₁ : 1 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have hk : 100 ≤ N^16 :=
    le_trans (by linarith : (100:ℝ) ≤ N) (le_self_pow₀ h₁ (show 16 ≠ 0 by decide))
  have hl : 9 * N^32 / 10 ≤ s - 1 := by
    nlinarith only [hc, hk, mul_nonneg (sub_nonneg.mpr hk) (by positivity : 0 ≤ N^16)]
  have hl' : 9 * N^32 / 10 ≤ s := by linarith
  have he : b ≤ 10000 * N^20 := by
    have hsq : 1 ≤ N^2 := one_le_pow₀ h₁
    calc
      _ ≤ _ := hb
      _ ≤ 5 * N^16 * (44 * N^2)^2 := by gcongr; linarith
      _ = 9680 * N^20 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hg : 20000000 * N^55 ≤ N^64 / 10 := by
    calc
      _ ≤ N^9 / 10 * N^55 := by
        gcongr
        have := le_self_pow₀ h₁ (show 9 ≠ 0 by decide)
        linarith
      _ = _ := by ring
  have hh := mul_le_mul hl' hl (by positivity) (by linarith)
  have hs := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ N^32)
  have ht := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ N^35)
  linarith only [hg, hs, ht, hh, show 0 < N^64 by positivity]

private theorem exceptions (N : ℝ) (S T : Finset ℂ)
    (ht : (T.card : ℝ) ≤ 5*N^16)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖) :
    ∃ B : Finset ℂ, (B.card : ℝ) ≤ 5 * N^16 * (40 * N^2 + 4)^2 ∧
      ∀ a ∈ S, a ∉ B → ∀ y ∈ T, 10 * N^2 ≤ ‖a-y‖ := by
  let G (y : ℂ) := S.filter fun a ↦ ‖a-y‖ < 10 * N^2
  refine ⟨T.biUnion G, ?_, ?_⟩
  · have hab (y : ℂ) : ((G y).card : ℝ) ≤ (40 * N^2 + 4)^2 := by
      have hs : G y ⊆ S := Finset.filter_subset _ _
      rw [show 40 * N^2 = 4 * (10 * N^2) by ring]
      apply real_bound (G y) (fun b hb c hc ↦ hd b (hs hb) c (hs hc)) y _ (by positivity)
      intro a ha
      exact (Finset.mem_filter.mp ha).2.le
    calc
      _ ≤ ∑ y ∈ T, ((G y).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := T) (t := G))
      _ ≤ ∑ _y ∈ T, (40 * N^2 + 4)^2 := Finset.sum_le_sum fun y _ ↦ hab y
      _ = T.card * (40 * N^2 + 4)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
  · intro a ha hn y hy
    by_contra! h
    exact hn (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨ha, h⟩⟩)

end Grid

open Grid in
/-- Find a site avoiding the exceptional disks but carrying a large logarithmic
derivative from all the other sites. -/
theorem center (N : ℝ) (hN : 10^40 ≤ N) (S T : Finset ℂ)
    (hc : (N^16)^2 ≤ (S.card : ℝ) + 5*N^16) (hu : (S.card : ℝ) ≤ (N^16)^2)
    (ht : (T.card : ℝ) ≤ 5*N^16) (hr : ∀ a ∈ S, ‖a‖ ≤ 1000 * N^16)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖) :
    ∃ a ∈ S, (∀ y ∈ T, 10 * N^2 ≤ ‖a-y‖) ∧
      N^16/10000 ≤ ‖∑ b ∈ S.erase a, (a-b)⁻¹‖ ∧
      (∑ b ∈ S.erase a, (‖a-b‖⁻¹)^2) ≤ N^5 := by
  have hp : 0 < N := by linarith
  obtain ⟨B, hb, hB⟩ := exceptions N S T ht hd
  by_contra he
  have h (a : ℂ) (ha : a ∈ S) :
      ‖∑ b ∈ S.erase a, (a-b)⁻¹‖ ≤
        N^16/10000 + if a ∈ B then N^19 else 0 := by
    obtain ⟨h₁, h₂⟩ := site_bounds N hN S hr hd a ha
    by_cases ha' : a ∈ B
    · rw [if_pos ha']
      exact h₁.trans (le_add_of_nonneg_left (by positivity))
    · rw [if_neg ha', add_zero]
      by_contra! h'
      exact he ⟨a, ha, hB a ha ha', h'.le, h₂⟩
  have hm := mass_bound N S.card B.card hN hc hu hb
  apply hm.not_ge
  apply (sym_sum S).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ a ∈ S, 1000 * N^16 *
        (N^16/10000 + if a ∈ B then N^19 else 0) :=
      Finset.sum_le_sum fun a ha ↦ mul_le_mul (hr a ha) (h a ha) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_ite_mem S B (fun _ ↦ N^19),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      gcongr
      exact Finset.inter_subset_right

namespace Grid

/-- A forbidden projection excludes at most one of these parallel strips. -/
private theorem free_strip (T : Finset ℂ) (hT : T.card < 10^16)
    (p : ℂ → ℝ) (t d : ℝ) (hd : 0 < d) :
    ∃ j ∈ Finset.range (10^16), ∀ b ∈ T, 3*d ≤ |p b - (t + 6*j*d)| := by
  classical
  by_contra! h
  choose! f hf hg using h
  have hc : T.card < (Finset.range (10^16)).card := by simpa using hT
  obtain ⟨x, hx, y, hy, hxy, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := f) hf
  have h₁ := abs_lt.mp (hg x hx)
  have h₂ := abs_lt.mp (hg y hy)
  rw [he] at h₁
  rcases lt_or_gt_of_ne hxy with h | h
  · have hh : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hh hd.le]
  · have hh : (y : ℝ) + 1 ≤ x := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hh hd.le]

private theorem triangle (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private theorem point_shift (a A : ℂ) (hA : A ≠ 0) (x : ℝ) :
    ∃ m : ℂ, A * (m - a) = (x * ‖A‖ : ℝ) ∧ ‖m - a‖ = |x| := by
  refine ⟨a + (x * ‖A‖ : ℝ) / A, ?_, ?_⟩
  · rw [add_sub_cancel_left, mul_div_cancel₀ _ hA]
  · rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (norm_nonneg A), mul_div_cancel_right₀]
    exact norm_ne_zero_iff.mpr hA

private theorem projected (a b c A : ℂ) :
    (A * (b-a)).re - (A * (c-a)).re = (A * (b-c)).re := by
  rw [← Complex.sub_re, ← mul_sub, sub_sub_sub_cancel_right]

private theorem room (a A : ℂ) (n : ℝ) (hn : 10^40 ≤ n) (hA : A ≠ 0)
    (u : ℂ) (hu : A * (u-a) = (-n * ‖A‖ : ℝ))
    (j : ℕ) (hj : j ∈ Finset.range (10^16)) :
    ∃ m : ℂ, (A * (m-a)).re = -n*‖A‖ + 6*j*(‖A‖/n) ∧
      ‖m-u‖ ≤ 1 ∧ (A * (m-a)).re ≤ -(n/2)*‖A‖ := by
  have hp : 0 < n := by linarith
  have hj' : (j:ℝ) < 10^16 := by exact_mod_cast Finset.mem_range.mp hj
  have hy : 6*j / n ≤ (1:ℝ) := by rw [div_le_iff₀ hp]; linarith
  obtain ⟨m, hm, h⟩ := point_shift u A hA (6*j / n)
  have he : (A * (m-a)).re = -n*‖A‖ + 6*j*(‖A‖/n) := by
    rw [← sub_add_sub_cancel m u a, mul_add, hu, hm, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_re]
    ring
  refine ⟨m, he, by rw [h, abs_of_nonneg (by positivity)]; exact hy, ?_⟩
  rw [he, show 6*j*(‖A‖/n) = (6*j/n)*‖A‖ by ring, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end Grid

open Grid in
/-- Translate the center a bounded distance along the descent direction, so that
the thin strip around the new center misses every site. -/
theorem shift (S : Finset ℂ) (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖)
    (a A : ℂ) (n : ℝ) (hn : 10^40 ≤ n) (ha : n^16/10000 ≤ ‖A‖) :
    ∃ m : ℂ, ‖m-a‖ ≤ 2*n ∧ (A*(m-a)).re ≤ -(n^17)/20000 ∧
      (∀ z : ℂ, ‖z-m‖ < 1000000 → |(A*(z-m)).re| < (2/n)*‖A‖ →
        ‖z-a‖ ≤ 2*n ∧ ∀ b ∈ S, 1/n ≤ ‖z-b‖) := by
  have hp : 0 < n := by linarith
  have hA : 0 < ‖A‖ := lt_of_lt_of_le (by positivity) ha
  have he : A ≠ 0 := norm_pos_iff.mp hA
  obtain ⟨u, hu, hu'⟩ := point_shift a A he (-n)
  rw [abs_neg, abs_of_pos hp] at hu'
  let T := S.filter fun b ↦ ‖b-u‖ ≤ 1000002
  have hT : T.card < 10^16 := by
    have hs : T ⊆ S := Finset.filter_subset _ _
    have ht := packing T (fun b hb c hc ↦ hd b (hs hb) c (hs hc)) u 1000002
      (by
        intro b hb
        push_cast
        exact (Finset.mem_filter.mp hb).2)
    exact lt_of_le_of_lt ht (by norm_num)
  obtain ⟨j, hj, hfree⟩ := free_strip T hT (fun b ↦ (A*(b-a)).re)
    (-n * ‖A‖) (‖A‖ / n) (div_pos hA hp)
  obtain ⟨m, hm, hm', hm''⟩ := room a A n hn he u hu j hj
  have hdist : ‖m-a‖ ≤ n+1 := by linarith [triangle m u a]
  refine ⟨m, by linarith, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left ha hp.le]
  intro z hz hq
  refine ⟨by linarith [triangle z m a], ?_⟩
  intro b hb
  by_contra! hclose
  have hnear : b ∈ T := by
    apply Finset.mem_filter.mpr
    have hp' : 1 / n ≤ 1 := by rw [div_le_iff₀ hp]; linarith
    refine ⟨hb, ?_⟩
    rw [norm_sub_rev] at hclose
    linarith [triangle b z u, triangle z m u]
  have hlo := hfree b hnear
  rw [← hm, projected] at hlo
  have hup : |(A * (b-z)).re| < ‖A‖/n := by
    calc
      _ ≤ ‖A*(b-z)‖ := Complex.abs_re_le_norm _
      _ = ‖A‖ * ‖z-b‖ := by rw [norm_mul, norm_sub_rev b]
      _ < ‖A‖ * (1/n) := mul_lt_mul_of_pos_left hclose hA
      _ = _ := by ring
  rw [← sub_add_sub_cancel b z m, mul_add, Complex.add_re] at hlo
  rw [show (2/n)*‖A‖ = 2*(‖A‖/n) by ring] at hq
  linarith [abs_add_le (A * (b-z)).re (A * (z-m)).re]

theorem growth (k : ℕ) (N : ℝ) (hN : 10^40 ≤ N) (he : (k:ℝ) = N^16) :
    (10000*(k:ℝ))^(10*k) ≤ Real.exp (N^17/100000) := by
  have hn : (10:ℝ)^40 ≤ N := hN
  have hk : 0 < (k:ℝ) := by rw [he]; exact pow_pos (by linarith) _
  have hp : 0 < (N : ℝ) := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (N:ℝ)/1000000000 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  have hl : Real.log 10000 + 16 * Real.log N ≤ (N:ℝ)/1000000 := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < (10000:ℝ) by norm_num),
      Real.log_le_sub_one_of_pos (show 0 < (1000000000:ℝ) by norm_num)]
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_exp, Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
  push_cast
  rw [he, Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (N:ℝ)^16)]

theorem smallexp (n : ℝ) (hn : 10^40 ≤ n) : Real.exp (-(n^17)/100000)*n^32 ≤ 1 := by
  have hp : 0 < n := by linarith
  have h₁ : 1 ≤ n := by linarith
  rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_exp, Real.log_pow]
  push_cast
  have hh : 3200000 ≤ n^16 :=
    le_trans (by linarith : (3200000:ℝ) ≤ n) (le_self_pow₀ h₁ (show 16 ≠ 0 by decide))
  linarith [Real.log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_right hh hp.le]

theorem logbound (n : ℝ) (hn : 10^40 ≤ n) : n^14 ≤ (1/(1000000*n))*(n^16/10000) := by
  have hp : 0 < n := by linarith
  field_simp
  linarith
end OrbitPacking
namespace OrbitBasin

open Polynomial Filter Topology Metric

private def basin (Q : ℂ[X]) (p : ℂ) : Set ℂ :=
  {z | Tendsto (fun n : ℕ => Q.eval^[n] z) atTop (𝓝 p)}

private lemma basin_prev {Q : ℂ[X]} {p z : ℂ} (h : Q.eval z ∈ basin Q p) :
    z ∈ basin Q p := by
  change Tendsto (fun n : ℕ => Q.eval^[n] (Q.eval z)) atTop (𝓝 p) at h
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Function.iterate_succ_apply] using h

private lemma basin_bounds {Q : ℂ[X]} {p : ℂ} (hq : 2 ≤ Q.natDegree)
    (hp : Q.eval p = p) (hd : ‖Q.derivative.eval p‖ < 1) :
    ∃ r R : ℝ, 0 < r ∧ ball p r ⊆ basin Q p ∧ basin Q p ⊆ closedBall p R := by
  obtain ⟨P,hP⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := p)
  rw [hp] at hP
  have hfac (x : ℂ) : Q.eval x - p = (x-p) * P.eval x := by
    simpa using congrArg (Polynomial.eval x) hP
  have hP0 : P.eval p = Q.derivative.eval p := by
    simpa using (congrArg (fun a : ℂ[X] => (derivative a).eval p) hP).symm
  have hPpos : 0 < P.degree := by
    have hdeg : Q.natDegree = 1 + P.natDegree := by
      have hne : P ≠ 0 := by
        intro h
        rw [h, mul_zero, sub_eq_zero] at hP
        simp [hP] at hq
      simpa [Polynomial.natDegree_mul (X_sub_C_ne_zero p) hne] using
        congrArg natDegree hP
    exact natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨a, ha, ha'⟩ := exists_between (show ‖P.eval p‖ < 1 by rwa [hP0])
  have ha0 : 0 < a := (norm_nonneg _).trans_lt ha
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp
    ((P.continuous.norm.continuousAt.tendsto).eventually (gt_mem_nhds ha))
  have hbig := (P.tendsto_norm_atTop hPpos tendsto_norm_cobounded_atTop).eventually
    (eventually_ge_atTop 1)
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall p).eventually_iff.mp hbig
  refine ⟨r, max R 1, hr, ?_, ?_⟩
  · intro z hz
    have hstep (n : ℕ) : ‖Q.eval^[n] z - p‖ ≤ a^n * ‖z-p‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', hfac, norm_mul, pow_succ, mul_right_comm _ a]
        refine mul_le_mul ih (le_of_lt (hr' ?_)) (norm_nonneg _) (by positivity)
        rw [dist_eq_norm]
        exact lt_of_le_of_lt (ih.trans (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ ha0.le ha'.le))) (by simpa [mem_ball, dist_eq_norm] using hz)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) hstep ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha').mul_const ‖z-p‖
  · intro z hz
    rw [mem_closedBall, dist_eq_norm]
    by_contra! h
    have hstep (n : ℕ) : max R 1 < ‖Q.eval^[n] z-p‖ := by
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [Function.iterate_succ_apply', hfac, norm_mul]
        refine ih.trans_le (le_mul_of_one_le_right (norm_nonneg _) (hR ?_))
        simpa only [Set.mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] using
          (le_max_left R 1).trans_lt ih
    have hlim : Tendsto (fun n : ℕ => Q.eval^[n] z) atTop (𝓝 p) := hz
    obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp hlim).eventually
      (gt_mem_nhds zero_lt_one)).exists
    exact (lt_irrefl _) ((le_max_right R 1).trans_lt ((hstep n).trans hn))

private lemma basin_lift {Q : ℂ[X]} {p : ℂ} {r : ℝ}
    (hr : 0 < r) (hp : Q.eval p = p)
    (hreg : ∀ z, Q.eval z ∈ basin Q p → Q.derivative.eval z ≠ 0)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball p r))
    (hf0 : f p = p) (hfb : Set.MapsTo f (ball p r) (basin Q p)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball p r) ∧ g p = p ∧
      Set.MapsTo g (ball p r) (basin Q p) ∧
      Q.derivative.eval p * deriv g p = deriv f p := by
  classical
  have hcov : IsCoveringMapOn Q.eval (basin Q p) := by
    apply Q.isCoveringMapOn_eval.mono
    rintro a ha ⟨z, hz, rfl⟩
    exact hreg z ha hz
  let _ := (convex_ball p r).contractibleSpace ⟨p, mem_ball_self hr⟩
  let _ := Convex.locallyPathConnectedSpace ℂ (convex_ball p r)
  let f' : C(↥(ball p r), ℂ) := ⟨_, hf.continuousOn.domRestrict⟩
  obtain ⟨G, ⟨hG, hG'⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f'
    (a₀ := ⟨p, mem_ball_self hr⟩) (e₀ := p) (hp.trans hf0.symm) (fun z => hfb z.2)
  let g : ℂ → ℂ := fun z => if h : z ∈ ball p r then G ⟨z,h⟩ else p
  have hg (z : ℂ) (hz : z ∈ ball p r) : g z = G ⟨z, hz⟩ := dif_pos hz
  have hgc : ContinuousOn g (ball p r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert G.continuous using 1
    exact funext (fun z => hg z.val z.property)
  have hgf (z : ℂ) (hz : z ∈ ball p r) : Q.eval (g z) = f z := by
    rw [hg z hz]
    exact congrFun hG' ⟨z,hz⟩
  have hgp : g p = p := (hg p (mem_ball_self hr)).trans hG
  have hdg (z : ℂ) (hz : z ∈ ball p r) : DifferentiableAt ℂ g z := by
    have hq := Q.hasStrictDerivAt (g z)
    have hneq := hreg (g z) (by rw [hgf z hz]; exact hfb hz)
    have hinv := (hq.to_localInverse hneq).hasDerivAt.differentiableAt
    rw [hgf z hz] at hinv
    apply (hinv.comp z (hf.differentiableAt (isOpen_ball.mem_nhds hz))).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz,
      (hgc.continuousAt (isOpen_ball.mem_nhds hz)).eventually (hq.eventually_left_inverse hneq)]
      with x hx hi
    rw [Function.comp_apply, ← hgf x hx, hi]
  refine ⟨g, fun z hz => (hdg z hz).differentiableWithinAt, hgp, ?_, ?_⟩
  · intro z hz
    apply basin_prev
    rw [hgf z hz]
    exact hfb hz
  · have h := (Q.hasDerivAt (g p)).comp p (hdg p (mem_ball_self hr)).hasDerivAt
    rw [hgp] at h
    exact (h.congr_of_eventuallyEq
      (show f =ᶠ[𝓝 p] Q.eval ∘ g from
        by filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := p) hr)] with x hx using
          (hgf x hx).symm)).deriv.symm

private lemma hitting {Q : ℂ[X]} {p : ℂ} (hq : 2 ≤ Q.natDegree)
    (hp : Q.eval p = p) (hd : ‖Q.derivative.eval p‖ < 1) :
    ∃ z, Q.eval z ∈ basin Q p ∧ Q.derivative.eval z = 0 := by
  by_contra! hreg
  obtain ⟨r, R, hr, hin, hout⟩ := basin_bounds hq hp hd
  have all (n : ℕ) : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball p r) ∧ f p = p ∧
      Set.MapsTo f (ball p r) (basin Q p) ∧ Q.derivative.eval p ^ n * deriv f p = 1 := by
    induction n with
    | zero => exact ⟨id, differentiableOn_id, rfl, fun _ hz => hin hz, by simp⟩
    | succ n ih =>
      obtain ⟨f, hf, hfp, hfb, hder⟩ := ih
      obtain ⟨g,hg,hgp,hgb,hdg⟩ := basin_lift hr hp hreg f hf hfp hfb
      exact ⟨g, hg, hgp, hgb, by rw [pow_succ, mul_assoc, hdg, hder]⟩
  have ht : Tendsto (fun n : ℕ => ‖Q.derivative.eval p‖ ^ n * (R/r)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hd).mul_const (R/r)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨f,hf,hfp,hfb,hder⟩ := all n
  have hbound := Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := R) hf
    (by rw [hfp]; exact fun _ hz => hout (hfb hz)) hr
  have h := congrArg norm hder
  rw [norm_mul, norm_pow, norm_one] at h
  exact lt_irrefl (1 : ℝ) (h.symm.trans_le (mul_le_mul_of_nonneg_left hbound
    (pow_nonneg (norm_nonneg _) n)) |>.trans_lt hn)

theorem fatou (Q : ℂ[X]) (hQ : 2 ≤ Q.natDegree) (C : Finset ℂ)
    (hc : ∀ z : ℂ, Q.derivative.eval z = 0 → Q.eval z ∈ C)
    (S : Finset ℂ) (hs : ∀ z ∈ S, Q.eval z = z ∧ ‖Q.derivative.eval z‖ < 1) :
    S.card ≤ C.card := by
  classical
  have hex : ∀ p : ℂ, p ∈ S → ∃ z, z ∈ C ∧ z ∈ basin Q p := by
    intro p hp
    obtain ⟨z,hz,hz'⟩ := hitting hQ (hs p hp).1 (hs p hp).2
    exact ⟨Q.eval z, hc z hz', hz⟩
  choose! f hf hg using hex
  refine Finset.card_le_card_of_injOn f hf ?_
  intro x hx y hy hxy
  have h := hg x hx
  rw [hxy] at h
  exact tendsto_nhds_unique (show Tendsto (fun n : ℕ => Q.eval^[n] (f y)) atTop (𝓝 x) from h)
    (hg y hy)

end OrbitBasin


namespace OrbitBasin

private lemma linear_bound (z : ℂ) :
    ‖1+z‖ ≤ Real.exp (z.re + ‖z‖^2/2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [pow_two (Real.exp _), ← Real.exp_add]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp
  linarith

private lemma good_bound (S : Finset ℂ) (a m : ℂ) (ha : ∀ b ∈ S, a ≠ b) :
    ‖∏ b ∈ S, (m-b)‖ ≤ ‖∏ b ∈ S, (a-b)‖ *
      Real.exp ((((∑ b ∈ S, (a-b)⁻¹) * (m-a)).re) +
      (∑ b ∈ S, (‖a-b‖⁻¹)^2) * (‖m-a‖^2/2)) := by
  rw [norm_prod, norm_prod, Finset.sum_mul, Finset.sum_mul, Complex.re_sum,
    ← Finset.sum_add_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro b hb
  have h : (a-b) * (1 + (a-b)⁻¹ * (m-a)) = m-b := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (ha b hb))]
    ring
  rw [← h, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [norm_mul, norm_inv, mul_pow, mul_div_assoc] using linear_bound ((a-b)⁻¹ * (m-a))

private lemma extra_bound (T : Multiset ℂ) (a m : ℂ)
    (h : ∀ b ∈ T, ‖m-a‖ ≤ ‖a-b‖) :
    ‖(T.map (fun b => m-b)).prod‖ ≤ ‖(T.map (fun b => a-b)).prod‖ * Real.exp T.card := by
  induction T using Multiset.induction_on with
  | empty => simp
  | @cons b T ih =>
    have hb : ‖m-b‖ ≤ ‖a-b‖ * Real.exp 1 := by
      calc
        _ ≤ ‖m-a‖ + ‖a-b‖ := by simpa [dist_eq_norm] using dist_triangle m a b
        _ ≤ ‖a-b‖ + ‖a-b‖ := by gcongr; exact h b (by simp)
        _ = ‖a-b‖ * (1+1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (norm_nonneg _)
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      norm_mul, norm_mul, Multiset.card_cons, Nat.cast_add, Nat.cast_one, Real.exp_add]
    refine (mul_le_mul hb (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

lemma small (n : ℝ) (hn : 10^40 ≤ n) (S : Finset ℂ) (T : Multiset ℂ) (a m c : ℂ)
    (ha : ∀ b ∈ S, a ≠ b) (ht : ∀ b ∈ T, 10*n^2 ≤ ‖a-b‖)
    (hcard : (T.card : ℝ) ≤ 5*n^16)
    (henergy : (∑ b ∈ S, (‖a-b‖⁻¹)^2) ≤ n^5)
    (hm : ‖m-a‖ ≤ 2*n)
    (hdec : ((∑ b ∈ S, (a-b)⁻¹) * (m-a)).re ≤ -(n^17)/20000)
    (hbase : ‖c * (∏ b ∈ S, (a-b)) * (T.map (fun b => a-b)).prod‖ ≤
      Real.exp (n^17/100000)) :
    ‖c * (m-a) * (∏ b ∈ S, (m-b)) * (T.map (fun b => m-b)).prod‖ ≤
      Real.exp (-(n^17)/100000) := by
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have h1 := good_bound S a m ha
  have h2 := extra_bound T a m (fun b hb =>
    hm.trans ((show 2*n ≤ 10*n^2 by nlinarith).trans (ht b hb)))
  let t : ℝ := -(n^17)/20000 + n^5 * ((2*n)^2/2)
  have h3 : ‖∏ b ∈ S, (m-b)‖ ≤ ‖∏ b ∈ S, (a-b)‖ * Real.exp t := by
    refine h1.trans ?_
    unfold t
    gcongr
  have h4 : ‖m-a‖ ≤ Real.exp (2*n) := hm.trans
    ((show 2*n ≤ 2*n+1 by linarith).trans (Real.add_one_le_exp _))
  have hexp : n^17/100000 + (2*n + t + T.card) ≤ -(n^17)/100000 := by
    have hl : n ≤ n^16 := by simpa using pow_le_pow_right₀ hn1 (show 1 ≤ 16 by decide)
    have hm' : n^7 ≤ n^16 := pow_le_pow_right₀ hn1 (by decide)
    have hlarge := mul_le_mul_of_nonneg_left hn (pow_nonneg hn0.le 16)
    unfold t
    linarith
  calc
    _ ≤ (‖c‖ * Real.exp (2*n) * (‖∏ b ∈ S, (a-b)‖ * Real.exp t)) *
         (‖(T.map (fun b => a-b)).prod‖ * Real.exp T.card) := by
      rw [norm_mul, norm_mul, norm_mul]
      gcongr
    _ = ‖c * (∏ b ∈ S, (a-b)) * (T.map (fun b => a-b)).prod‖ *
        Real.exp (2*n + t + T.card) := by
      rw [norm_mul, norm_mul, Real.exp_add (2*n+t), Real.exp_add (2*n)]
      ring
    _ ≤ Real.exp (n^17/100000) * Real.exp (2*n + t + T.card) :=
      mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp

end OrbitBasin

noncomputable section
namespace Whorl
open Polynomial Finset Filter Metric

/-! A branch of the logarithm on a thin convex strip. -/
def band (m A : ℂ) (n : ℝ) : Set ℂ :=
  {z | ‖z-m‖ < 1000000 ∧ |(A*(z-m)).re| < (2/n)*‖A‖}

lemma band_open (m A : ℂ) (n : ℝ) : IsOpen (band m A n) := by
  exact (isOpen_lt (by fun_prop : Continuous fun z : ℂ => ‖z-m‖) continuous_const).inter
    (isOpen_lt (by fun_prop : Continuous fun z : ℂ => |(A*(z-m)).re|) continuous_const)

lemma band_self {m A : ℂ} {n : ℝ} (ha : A ≠ 0) (hn : 0 < n) :
    m ∈ band m A n := by
  simp only [band, Set.mem_ofPred_eq, sub_self, norm_zero, mul_zero, Complex.zero_re, abs_zero]
  exact ⟨by norm_num, by positivity⟩

lemma band_convex (m A : ℂ) (n : ℝ) : Convex ℝ (band m A n) := by
  intro x hx y hy a b ha hb hab
  have hx' := hx.1
  have hy' := hy.1
  have h₁ : a • x + b • y - m = a • (x-m) + b • (y-m) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  have hsum {u v t : ℝ} (hu : u < t) (hv : v < t) : a*u + b*v < t := by
    have h : a*u+b*v ≤ (a+b)*max u v := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    rw [hab, one_mul] at h
    exact h.trans_lt (max_lt hu hv)
  change ‖_ - m‖ < _ ∧ |(A*(_ - m)).re| < _
  rw [h₁]
  constructor
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact hsum hx' hy'
  · rw [mul_add, mul_smul_comm, mul_smul_comm, Complex.add_re, Complex.smul_re,
        Complex.smul_re]
    refine (abs_add_le _ _).trans_lt ?_
    rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact hsum hx.2 hy.2

lemma log_section (S : Set ℂ) (hs : Convex ℝ S) (ho : IsOpen S) (hne : S.Nonempty)
    (f : ℂ[X]) (hnz : ∀ z ∈ S, f.eval z ≠ 0) :
    ∃ g : ℂ → ℂ, (∀ z ∈ S, Complex.exp (g z) = f.eval z) ∧
      (∀ z ∈ S, HasDerivAt g (f.derivative.eval z / f.eval z) z) := by
  let _ : ContractibleSpace S := hs.contractibleSpace hne
  have hsc : IsSimplyConnected S := by
    change SimplyConnectedSpace S
    infer_instance
  obtain ⟨g,hg,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc ho
    (g := fun z : ℂ => f.eval z) f.continuous.continuousOn (by
      rintro ⟨x,hx,h⟩
      exact hnz x hx h)
  refine ⟨g, fun z hz => he hz, fun z hz => ?_⟩
  have hh : Complex.exp (g z) = f.eval z := he hz
  have hd := HasDerivAt.of_comp_left (hg.continuousAt (ho.mem_nhds hz))
    (Complex.hasDerivAt_exp (g z)) (f.hasDerivAt z) (hh ▸ hnz z hz)
    (he.eventuallyEq_of_mem (ho.mem_nhds hz))
  rwa [hh] at hd


lemma shrink_fixed {S : Set ℂ} {T : ℂ → ℂ} (hc : IsCompact S) (he : S.Nonempty)
    (hT : ContinuousOn T S) (hS : Set.MapsTo T S S)
    (hc' : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖T x - T y‖ < ‖x-y‖) :
    ∃ z ∈ S, T z = z := by
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn he (hT.sub continuousOn_id).norm
  refine ⟨z,hz,?_⟩
  by_contra h
  exact (not_le_of_gt (hc' (T z) (hS hz) z hz h)) (hm (hS hz))

lemma internal_ball {m A v : ℂ} {n : ℝ} (ha : A ≠ 0) (hn : 1 ≤ n)
    (hv : v.re = 0) (hl : ‖v‖ ≤ 300000 * ‖A‖) :
    closedBall (m + v/A) (1/n) ⊆ band m A n := by
  have hn' : 0 < n := by linarith
  have hp : 0 < ‖A‖ := norm_pos_iff.mpr ha
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have he : z-m = z-(m+v/A)+v/A := by abel
  have hv' : ‖v/A‖ ≤ 300000 := by rw [norm_div]; exact (div_le_iff₀ hp).2 hl
  constructor
  · rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    have : 1/n ≤ 1 := by rwa [div_le_iff₀ hn', one_mul]
    linarith
  · rw [he, mul_add, mul_div_cancel₀ _ ha, Complex.add_re, hv, add_zero]
    refine (Complex.abs_re_le_norm _).trans_lt ?_
    rw [norm_mul, mul_comm _ (‖_‖)]
    exact mul_lt_mul_of_pos_right
      (hz.trans_lt ((div_lt_div_iff_of_pos_right hn').2 (by norm_num))) hp


/-- Invert the logarithm on a family of disks transverse to the steep direction. -/
lemma log_target {g d : ℂ → ℂ} {m A v : ℂ} {n : ℝ}
    (ha : A ≠ 0) (hn : 1 ≤ n) (hv : v.re = 0) (hl : ‖v‖ ≤ 300000 * ‖A‖)
    (hg : ∀ z ∈ band m A n, HasDerivAt g (d z) z)
    (hb : ∀ z ∈ band m A n, ‖d z - A‖ ≤ (1/(1000000*n))*‖A‖) :
    ∃ z ∈ band m A n, g z - g m = v := by
  have hn' : 0 < n := by linarith
  have hp : 0 < ‖A‖ := norm_pos_iff.mpr ha
  let T (z : ℂ) := z - (g z - g m - v) / A
  let D := closedBall (m + v/A) (1/n)
  have hD : D ⊆ band m A n := internal_ball ha hn hv hl
  have hT (z) (hz : z ∈ band m A n) : HasDerivAt T (1 - d z/A) z :=
    (hasDerivAt_id' z).sub ((((hg z hz).sub_const _).sub_const _).div_const A)
  have hL (x) (hx : x ∈ band m A n) (y) (hy : y ∈ band m A n) :
      ‖T y - T x‖ ≤ (1/(1000000*n))*‖y-x‖ := by
    refine (band_convex m A n).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun z => 1-d z/A) (fun z hz => (hT z hz).hasDerivWithinAt) ?_ hx hy
    intro z hz
    rw [show 1 - d z / A = (A - d z)/A from by rw [sub_div, div_self ha], norm_div,
      norm_sub_rev]
    exact (div_le_iff₀ hp).2 (hb z hz)
  have hmaps : Set.MapsTo T D D := by
    intro z hz
    have h := hL m (band_self ha hn') z (hD hz)
    have hTm : T m = m + v/A := by simp [T,neg_div]
    rw [hTm] at h
    rw [show D = _ from rfl, mem_closedBall, dist_eq_norm]
    refine h.trans ?_
    have hq := (hD hz).1
    exact (show (1/(1000000*n))*‖z-m‖ ≤ (1/(1000000*n))*1000000 from
      mul_le_mul_of_nonneg_left hq.le (by positivity)).trans (by field_simp; exact le_rfl)
  obtain ⟨z,hz,h⟩ := shrink_fixed (T := T) (isCompact_closedBall _ _)
    (nonempty_closedBall.mpr (by positivity)) (fun z hz => (hT z (hD hz)).continuousAt.continuousWithinAt)
    hmaps (by
      intro x hx y hy hxy
      refine (hL y (hD hy) x (hD hx)).trans_lt ?_
      exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
        ((div_lt_iff₀ (by positivity : 0 < 1000000*n)).2 (by linarith)))
  refine ⟨z,hD hz,?_⟩
  change z - _ = z at h
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sub_eq_self.mp h)).resolve_right ha)


def turn (u : ℂ) (j : ℕ) :=
  Complex.log u + j * (2 * (Real.pi:ℂ) * Complex.I)

lemma turn_inj (u : ℂ) : Function.Injective (turn u) := by
  intro i j h
  have hp : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have he := mul_right_cancel₀ hp (add_left_cancel (show Complex.log u + _ = _ from h))
  exact_mod_cast he

lemma turn_data {u A : ℂ} {k j : ℕ} (hk : 1 ≤ k) (hj : j < 2*k+1)
    (hu : ‖u‖ = 1) (ha : (k:ℝ)/10000 ≤ ‖A‖) :
    Complex.exp (turn u j) = u ∧ (turn u j).re = 0 ∧ ‖turn u j‖ ≤ 300000 * ‖A‖ := by
  have hun : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hlog : Complex.log u = (u.arg:ℂ)*Complex.I := by
    rw [Complex.log, hu, Real.log_one, Complex.ofReal_zero, zero_add]
  constructor
  · rw [turn, Complex.exp_add, Complex.exp_log hun, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  constructor
  · rw [turn, hlog]
    simp [Complex.mul_re, Complex.mul_im]
  · unfold turn
    refine (norm_add_le _ _).trans ?_
    rw [hlog, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        norm_mul, Complex.norm_natCast, norm_mul, Complex.norm_I, mul_one, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h2 : (j:ℝ) ≤ 2*k := by exact_mod_cast (show j ≤ 2*k by omega)
    have h3 := mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by positivity : 0 ≤ (j:ℝ))
    linarith [Complex.abs_arg_le_pi u, Real.pi_lt_four]


lemma attractor {e A d : ℂ} {n : ℝ} (hn : 1 ≤ n)
    (he : e*A = -((‖e‖*‖A‖:ℝ):ℂ)) (hp : 0 < ‖e‖*‖A‖)
    (hu : ‖e‖*‖A‖ ≤ 1) (hd : ‖d - A‖ ≤ (1/(1000000*n))*‖A‖) :
    ‖e*d + 1‖ < 1 := by
  have hna : e ≠ 0 ∧ A ≠ 0 := by
    constructor <;> intro h <;> simp [h] at hp
  have hlt : 1/(1000000*n) < 1 :=
    (div_lt_iff₀ (by linarith : 0 < 1000000*n)).2 (by linarith)
  have hdiff : ‖e * (d-A)‖ < ‖e‖*‖A‖ := by
    rw [norm_mul]
    exact mul_lt_mul_of_pos_left (hd.trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hna.2) hlt)) (norm_pos_iff.mpr hna.1)
  rw [show e*d + 1 = e*(d-A)+(1+e*A) by ring, he, ← sub_eq_add_neg,
    ← Complex.ofReal_one, ← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu)]
  linarith

lemma many_fixed (k : ℕ) (hk : 1 ≤ k) (n : ℝ) (hn : 1 ≤ n)
    (f : ℂ[X]) (m A : ℂ) (ha : (k:ℝ)/10000 ≤ ‖A‖)
    (hsmall : ‖f.eval m‖ * ‖A‖ ≤ 1)
    (hnz : ∀ z ∈ band m A n, f.eval z ≠ 0)
    (hb : ∀ z ∈ band m A n, ‖f.derivative.eval z / f.eval z - A‖ ≤
      (1/(1000000*n))*‖A‖) :
    ∃ (e : ℂ) (s : Finset ℂ), s.card = 2*k+1 ∧
      ∀ z ∈ s, (f + X - C e).eval z = z ∧ ‖(f + X - C e).derivative.eval z‖ < 1 := by
  have hkp : 0 < k := hk
  have hA : A ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < (k:ℝ)/10000).trans_le ha)
  have hm : m ∈ band m A n := band_self hA (by linarith)
  have hf := hnz m hm
  obtain ⟨g,hexp,hg⟩ := log_section _ (band_convex m A n) (band_open _ _ _) ⟨m,hm⟩ f hnz
  let e : ℂ := -((‖f.eval m‖ * ‖A‖ : ℝ):ℂ) / A
  let u := e / f.eval m
  have he : ‖e‖ = ‖f.eval m‖ := by
    rw [show e = _ from rfl, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hA)]
  have hu : ‖u‖ = 1 := by
    rw [show u = _ from rfl, norm_div, he, div_self (norm_ne_zero_iff.mpr hf)]
  have ht (j : ℕ) (hj : j ∈ range (2*k+1)) :
      ∃ z ∈ band m A n, g z - g m = turn u j := by
    have hv := turn_data hk (mem_range.mp hj) hu ha
    exact log_target hA hn hv.2.1 hv.2.2 hg hb
  choose! w hw hw' using ht
  refine ⟨e,(range (2*k+1)).image w, ?_, ?_⟩
  · rw [card_image_of_injOn, card_range]
    intro i hi j hj h
    apply turn_inj u
    rw [← hw' i hi, ← hw' j hj, h]
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have hz := hw j hj
  have hfe : f.eval (w j) = e := by
    have heq := (turn_data hk (mem_range.mp hj) hu ha).1
    rw [← hw' j hj, Complex.exp_sub, hexp (w j) hz, hexp m hm] at heq
    exact (div_left_inj' hf).mp heq
  constructor
  · simp [hfe]
  · have hh : e*A = -((‖e‖*‖A‖:ℝ):ℂ) := by
      rw [he]; exact div_mul_cancel₀ _ hA
    have hpos : 0 < ‖e‖*‖A‖ := by rw [he]; exact mul_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr hA)
    have hq := attractor hn hh hpos (by rwa [he]) (hb _ hz)
    rw [← hfe, mul_div_cancel₀ _ (hnz _ hz)] at hq
    simpa using hq


lemma first_sum_bound {S : Finset ℂ} {a : ℂ} (ha : a ∈ S)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖) :
    ‖∑ b ∈ S.erase a, (a-b)⁻¹‖ ≤ (S.card : ℝ) := by
  calc
    _ ≤ ∑ b ∈ S.erase a, ‖(a-b)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ S.erase a, (1:ℝ) := by
      refine sum_le_sum (fun b hb => ?_)
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (hd a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_erase_le

lemma clear_exception {z a b : ℂ} {n : ℝ} (hn : 1 ≤ n)
    (hz : ‖z-a‖ ≤ 2*n) (hb : 10*n^2 ≤ ‖a-b‖) : z ≠ b := by
  rintro rfl
  rw [norm_sub_rev] at hz
  nlinarith

lemma contradiction_via_strip (k : ℕ) (hk : 10 ≤ k) (N : ℝ) (hn : 10^40 ≤ N) (hkN : (k:ℝ) = N^16)
    (f : ℂ[X]) (S : Finset ℂ) (hf : f.natDegree = k^2)
    (hc : k^2 ≤ S.card + 5*k) (hs : ∀ a ∈ S, f.eval a = 0)
    (hr : ∀ a ∈ S, ‖a‖ ≤ 1000*(N:ℝ)^16)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ ‖a-b‖)
    (hi : ∀ a ∈ S, ‖f.derivative.eval a‖ ≤ Real.exp ((N:ℝ)^17/100000))
    (hv : ∀ e : ℂ, ∃ t : Finset ℂ, t.card ≤ 2*k ∧ ∀ z : ℂ,
      (f + X - C e).derivative.eval z = 0 → (f + X - C e).eval z ∈ t) :
    False := by
  have hn1 : (1:ℝ) ≤ N := by linarith
  have hn0 : (0:ℝ) < N := by linarith
  have hfd : 2 ≤ f.natDegree := by
    rw [hf]
    exact le_trans (by omega : 2 ≤ k) (Nat.le_self_pow (by decide) _)
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hfd
  obtain ⟨T,c,ht,fac⟩ := OrbitPoly.factorize f hf0 S hs
  rw [hf] at ht
  have hu : S.card ≤ k^2 := by omega
  have ht' : T.card ≤ 5*k := by omega
  have hcr : (N^16)^2 ≤ (S.card:ℝ) + 5*N^16 := by
    rw [← hkN]
    exact_mod_cast hc
  have hur : (S.card:ℝ) ≤ (N^16)^2 := by rw [← hkN]; exact_mod_cast hu
  have htR : (T.card:ℝ) ≤ 5*N^16 := by rw [← hkN]; exact_mod_cast ht'
  obtain ⟨a,ha,hex,hA,henergy⟩ := OrbitPacking.center N hn S T.toFinset
    hcr hur ((Nat.cast_le.mpr T.toFinset_card_le).trans htR) hr hd
  have hT (b) (hb : b ∈ T) : 10*(N:ℝ)^2 ≤ ‖a-b‖ := hex b (Multiset.mem_toFinset.mpr hb)
  let A := ∑ b ∈ S.erase a, (a-b)⁻¹
  have hS : ∀ b ∈ S.erase a, a ≠ b := fun _ hb => (ne_of_mem_erase hb).symm
  obtain ⟨m,hm,hdec,hband⟩ := OrbitPacking.shift S hd a A N hn hA
  obtain ⟨hda,he,hquot⟩ := fac a ha
  have hsmall : ‖f.eval m‖ ≤ Real.exp (-((N:ℝ)^17)/100000) := by
    rw [he m]
    apply OrbitBasin.small N hn (S.erase a) T a m c hS hT htR henergy hm hdec
    rw [← hda]
    exact hi a ha
  have hsm : ‖f.eval m‖*‖A‖ ≤ 1 := by
    refine le_trans (mul_le_mul hsmall ?_ (norm_nonneg _) (Real.exp_pos _).le)
      (OrbitPacking.smallexp N hn)
    refine (first_sum_bound ha hd).trans ?_
    rw [show (32:ℕ) = 16*2 by decide, pow_mul]
    exact hur
  have hh (z) (hz : z ∈ band m A N) : f.eval z ≠ 0 ∧
      ‖f.derivative.eval z / f.eval z - A‖ ≤ (1/(1000000*(N:ℝ)))*‖A‖ := by
    obtain ⟨hz₁,hz₂⟩ := hband z hz.1 hz.2
    obtain ⟨h0,heq⟩ := hquot z
      (fun b hb => sub_ne_zero.mp (norm_pos_iff.mp
        ((by positivity : 0 < 1/(N:ℝ)).trans_le (hz₂ b hb))))
      (fun b hb => clear_exception hn1 hz₁ (hT b hb))
    refine ⟨h0,?_⟩
    rw [heq]
    exact (OrbitPoly.logder N hn (S.erase a) T a z hS hT htR henergy hz₁ (hz₂ a ha)
      (fun b hb => hz₂ b (mem_of_mem_erase hb))).trans
      ((OrbitPacking.logbound N hn).trans (mul_le_mul_of_nonneg_left hA (by positivity)))
  obtain ⟨e,s,hcard,hfix⟩ := many_fixed k (by omega) N hn1 f m A
    (by rw [hkN]; exact hA) hsm (fun z hz => (hh z hz).1) (fun z hz => (hh z hz).2)
  obtain ⟨t,hct,hcrit⟩ := hv e
  have hdeg₁ : (f + X).natDegree = f.natDegree :=
    natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)
  have hdeg : 2 ≤ (f + X - C e).natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hdeg₁]; omega), hdeg₁]
    exact hfd
  have hlast := OrbitBasin.fatou _ hdeg t hcrit s hfix
  omega


open OMA.S_mo_513379

/-- For every k ≥ 10^640, even k² − 2k simple disk roots with the stated
spacing are impossible. The cutoff serves only to simplify the estimates. -/
theorem exclusion (k : ℕ) (hk : (10^40)^16 ≤ k)
    (P : ℂ[X]) (hP : P.natDegree = k)
    (hc : k^2 ≤ (diskRoots P).card + 2*k)
    (hn : (diskRoots P).Nodup)
    (hd : ∀ z ∈ diskRoots P, ∀ w ∈ diskRoots P, z ≠ w →
      1 / (1000 * (k:ℝ)) ≤ ‖z-w‖) : False := by
  have hk' : 10 ≤ k := by omega
  let N : ℝ := (k:ℝ)^((16:ℕ):ℝ)⁻¹
  have hkN : (k:ℝ) = N^16 :=
    (Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide : (16:ℕ) ≠ 0)).symm
  have hN : 10^40 ≤ N := by
    apply le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    change (10^40:ℝ)^16 ≤ N^16
    rw [← hkN]
    exact_mod_cast hk
  obtain ⟨f,S,hf,hc',hs,hr,hsep,hi,hv⟩ := OrbitPoly.sites k hk' P hP hc hn hd
  apply contradiction_via_strip k hk' N hN hkN f S hf hc' hs _ hsep _ hv
  · rw [← hkN]; exact hr
  · exact fun a ha => (hi a ha).trans (OrbitPacking.growth k N hN hkN)

end Whorl
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513379.main) := by
  rintro ⟨g,hg,h⟩
  have hp := h.and (hg.bound (show (0:ℝ) < 1 by norm_num))
  obtain ⟨k,hk,⟨P,hP,hcount,hn,hd⟩,hb⟩ := ((Filter.eventually_ge_atTop ((10^40:ℕ)^16)).and hp).exists
  refine Whorl.exclusion k hk P hP ?_ hn hd
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
  have hle := (le_abs_self _).trans hb
  have : (k:ℝ)^2 ≤ ((OMA.S_mo_513379.diskRoots P).card:ℝ) + 2*(k:ℝ) := by
    linarith
  exact_mod_cast this
