/-
SPDX-License-Identifier: Apache-2.0
Formal statement by petepp2 (upstream commit 8fae5f9e77747b489ecfcae2c1aba6c8f6133f14).
Proof from @Halldon (PR #263052, commit 26b87614b9570ef7d1a04643eafa7df1870c49a6).
Source: https://github.com/lefttosolve2/open-math-agents/blob/26b87614b9570ef7d1a04643eafa7df1870c49a6/proofs/mo-499945.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_499945
import Mathlib

-- Problem: Linear independence of composition of polynomials (mo-499945)
-- Credit: @Halldon
/-!
# Generic composition, with no bound on the input degrees

Jet.multivariate_large gives the result for every sufficiently large outer
degree. The open set depends only on the number of inputs and that degree.
In particular it works simultaneously for every dimension of the source.

Source: https://mathoverflow.net/questions/499945, statement by @petepp2.
See also Kohn, Marchetti, Massarenti and Mella, arXiv:2608.27113, Conjecture
1.2, and arXiv:2610.20825 for the version with bounded input degree.
Pinaki's comment on the question suggests the final restriction to a line.
The idea of counting low degree equations on jets was inspired by Siu,
Hyperbolicity of generic high-degree hypersurfaces in complex projective
space, doi:10.1007/s00222-015-0584-x. No hyperbolicity theorem is used.

## Guide

* JetGap.gap isolates a geometric progression by repeated differences and
  rules out a short representation by a dimension count over the real field.
* Jet.Generic takes an ultrafilter limit of a hypothetical dense set of
  counterexamples. Differentiation of the input polynomials lifts pointwise.
  A second family of derivations differentiates the generic outer coefficients
  while preserving the field of constants. They need not commute.
* Jet.Ascend.extra differentiates the bad relation and its jets with respect
  to the outer coefficients. Dependence of these rows modulo the gradients
  of low degree relations would give exactly the forbidden representation.
* Jet.Elim shows how to use the extra independent rows on a band of high
  derivatives. There the equations are linear in the variables to eliminate.
* Jet.Cost keeps track of degrees in the original variables separately from
  degrees in positive order jets. Cramer's rule, ordinary differentiation and
  a count of monomials yield a new low degree relation on the free inputs.
  Jet.exhaust iterates until there is no room left for the extra rows.

In the proof, K denotes the field of constants and E the ambient differential
field. The word "order" refers to the largest derivative index in a polynomial.
-/

namespace JetGap
open Polynomial Finset
noncomputable section

private abbrev StreamPol := ℕ → ℝ[X]

private def delta (q : ℝ[X]) : Module.End ℝ[X] StreamPol where
  toFun f j := f (j+1) - q*f j
  map_add' f g := by ext1 j; simp only [Pi.add_apply]; ring
  map_smul' a f := by ext1 j; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem delta_apply (q : ℝ[X]) (f : StreamPol) (j : ℕ) :
    delta q f j = f (j+1) - q*f j := rfl

private theorem delta_comm (q p : ℝ[X]) : Commute (delta q) (delta p) := by
  show delta q * delta p = delta p * delta q
  ext1 f
  funext j
  simp only [Module.End.mul_apply, delta_apply]
  ring

private def diff (f : StreamPol) : StreamPol := fun j => derivative (f j)

-- The commutator with differentiation gives the product rule for all powers at once.
private theorem delta_diff (q : ℝ[X]) (f : StreamPol) (n : ℕ) :
    (delta q ^ (n+1)) (diff f) =
      diff ((delta q ^ (n+1)) f) +
      ((n+1 : ℕ) : ℝ[X]) • (derivative q • ((delta q ^ n) f)) := by
  induction n with
  | zero =>
    funext j
    simp only [Nat.zero_add, pow_one, pow_zero, Module.End.one_apply, delta_apply, diff,
      map_sub, derivative_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one]
    ring
  | succ n ih =>
    rw [pow_succ' _ (n+1), Module.End.mul_apply, ih, map_add, map_smul, map_smul,
      Module.End.mul_apply, ← Module.End.mul_apply (delta q) (delta q ^ n), ← pow_succ']
    funext j
    simp only [delta_apply, diff, map_sub, derivative_mul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

private def jet (q : ℝ[X]) (n : ℕ) : StreamPol :=
  fun j => (derivative^[n]) (q^j)

private theorem delta_jet (q : ℝ[X]) (n : ℕ) :
    (delta q ^ n) (jet q n) =
      (n.factorial : ℝ[X]) • (derivative q ^ n • jet q 0) ∧
    (delta q ^ (n+1)) (jet q n) = 0 := by
  induction n with
  | zero =>
    constructor
    · simp
    · funext j
      rw [Nat.zero_add, pow_one]
      simp only [delta_apply, jet, Function.iterate_zero_apply, Pi.zero_apply, pow_succ']
      ring
  | succ n ih =>
    have js : jet q (n+1) = diff (jet q n) := by
      funext j
      simp only [jet, diff, Function.iterate_succ_apply']
    have e : (delta q ^ (n+1)) (jet q (n+1)) =
        ((n+1).factorial : ℝ[X]) • (derivative q ^ (n+1) • jet q 0) := by
      rw [js, delta_diff, ih.1, ih.2]
      funext j
      simp only [diff, Pi.zero_apply, map_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    refine ⟨e, ?_⟩
    rw [pow_succ' _ (n+1), Module.End.mul_apply, e, map_smul, map_smul]
    have z : delta q (jet q 0) = 0 := by
      funext j
      simp only [delta_apply, jet, Function.iterate_zero_apply, Pi.zero_apply, pow_succ']
      ring
    rw [z, smul_zero, smul_zero]

private theorem delta_jet_zero (q : ℝ[X]) {n m : ℕ} (h : n < m) :
    (delta q ^ m) (jet q n) = 0 := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h
  rw [ha, add_comm, pow_add, Module.End.mul_apply, (delta_jet q n).2, map_zero]

private def represented {N : ℕ} (R : Fin N → ℝ[X]) (r M : ℕ) (f : StreamPol) : Prop :=
  ∀ j : ℕ, j ≤ r → ∃ b : Fin N → ℝ[X], (∀ a, (b a).natDegree ≤ M) ∧ f j = ∑ a, R a * b a

private theorem represented_delta {N r M d : ℕ} {R : Fin N → ℝ[X]} {f : StreamPol}
    (hf : represented R (r+1) M f) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    represented R r (M+d) (delta q f) := by
  intro j hj
  obtain ⟨b, hb, eb⟩ := hf (j+1) (by omega)
  obtain ⟨a, ha, ea⟩ := hf j (by omega)
  refine ⟨fun i => b i - q*a i, fun i => ?_, ?_⟩
  · apply (natDegree_sub_le _ _).trans
    exact max_le ((hb i).trans (Nat.le_add_right _ _))
      (natDegree_mul_le.trans ((Nat.add_le_add hq (ha i)).trans_eq (Nat.add_comm _ _)))
  · rw [delta_apply, eb, ea, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem represented_pow {N r M d : ℕ} {R : Fin N → ℝ[X]} {f : StreamPol}
    (n : ℕ) (hf : represented R (r+n) M f) {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    represented R r (M+n*d) ((delta q ^ n) f) := by
  induction n generalizing r with
  | zero => simpa using hf
  | succ n ih =>
    rw [show r + (n+1) = r+1 + n by omega] at hf
    rw [pow_succ', Module.End.mul_apply, Nat.succ_mul, ← add_assoc]
    exact represented_delta (ih hf) hq

private theorem eigen (p q : ℝ[X]) (n : ℕ) :
    (delta p ^ n) (jet q 0) = (q-p)^n • jet q 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul]
    funext j
    simp only [delta_apply, jet, Function.iterate_zero_apply, Pi.smul_apply, smul_eq_mul,
      pow_succ]
    ring

-- Apply each unwanted difference T+1 times. Keep track of the degree cost.
private theorem eliminate {k d : ℕ} (q : Fin k → ℝ[X])
    (hq : ∀ i, (q i).natDegree ≤ d) (hq' : Function.Injective q)
    (i : Fin k) (T : ℕ) (s : Finset (Fin k)) (hi : i ∉ s) :
    ∃ P : Module.End ℝ[X] StreamPol,
      (∀ p, Commute P (delta p)) ∧
      (∀ a ∈ s, ∀ l : ℕ, l ≤ T → P (jet (q a) l) = 0) ∧
      (∃ A : ℝ[X], A ≠ 0 ∧ P (jet (q i) 0) = A • jet (q i) 0) ∧
      ∀ {N : ℕ} (R : Fin N → ℝ[X]) (r M : ℕ) (f : StreamPol),
        represented R (r+s.card*(T+1)) M f →
        represented R r (M+s.card*(T+1)*d) (P f) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun _ => Commute.one_left _, by simp, ⟨1, one_ne_zero, by simp⟩, ?_⟩
    intro N R r M f hf
    simpa using hf
  | @insert a s ha ih =>
    have hia : i ≠ a := fun h => hi (mem_insert.mpr (Or.inl h))
    have his : i ∉ s := fun h => hi (mem_insert.mpr (Or.inr h))
    obtain ⟨P,hP,hkill,⟨A,hA,eA⟩,hrep⟩ := ih his
    refine ⟨delta (q a) ^ (T+1) * P, fun p => ((delta_comm _ _).pow_left _).mul_left (hP p),
      ?_, ?_, ?_⟩
    · intro b hb l hl
      rcases mem_insert.mp hb with rfl | hb
      · rw [((hP _).pow_right _).symm.eq, Module.End.mul_apply, delta_jet_zero _ (by omega),
          map_zero]
      · rw [Module.End.mul_apply, hkill _ hb _ hl, map_zero]
    · refine ⟨A * (q i - q a)^(T+1), mul_ne_zero hA
        (pow_ne_zero _ (sub_ne_zero.mpr (hq'.ne hia))), ?_⟩
      rw [Module.End.mul_apply, eA, map_smul, eigen, mul_smul]
    · intro N R r M f hf
      rw [card_insert_of_notMem ha, Nat.succ_mul] at hf ⊢
      rw [show r + (s.card * (T+1) + (T+1)) = r+(T+1) + s.card*(T+1) by omega] at hf
      rw [Module.End.mul_apply, add_mul, ← add_assoc]
      exact represented_pow _ (hrep R (r+(T+1)) M f hf) (hq a)

private def moment {k T : ℕ} (q : Fin k → ℝ[X]) (c : Fin k → ℝ)
    (w : Fin (T+1) → ℝ[X]) : StreamPol :=
  ∑ l, w l • ∑ i, C (c i) • jet (q i) l.val

private theorem represented_mono {N r r' M M' : ℕ} {R : Fin N → ℝ[X]} {f : StreamPol}
    (h : represented R r M f) (hr : r' ≤ r) (hM : M ≤ M') :
    represented R r' M' f := by
  intro j hj
  obtain ⟨b,hb,eb⟩ := h j (hj.trans hr)
  exact ⟨b, fun a => (hb a).trans hM, eb⟩

-- The largest nonzero derivative coefficient leaves one nonzero geometric sequence.
private theorem isolate {k T N r M d : ℕ} {R : Fin N → ℝ[X]}
    (q : Fin k → ℝ[X]) (c : Fin k → ℝ) (w : Fin (T+1) → ℝ[X])
    (i : Fin k) (hi : 0 < (q i).natDegree) (hc : c i ≠ 0)
    (hq : ∀ a, (q a).natDegree ≤ d) (hq' : Function.Injective q)
    (L : Fin (T+1)) (hL : w L ≠ 0) (hmax : ∀ l, w l ≠ 0 → l.val ≤ L.val)
    (hf : represented R (r+k*(T+1)) M (moment q c w)) :
    ∃ A : ℝ[X], A ≠ 0 ∧ represented R r (M+k*(T+1)*d) (A • jet (q i) 0) := by
  let s := Finset.univ.erase i
  obtain ⟨P,hP,hkill,⟨a,ha,ea⟩,hp⟩ :=
    eliminate q hq hq' i T s (Finset.notMem_erase _ _)
  let Q := P * delta (q i) ^ L.val
  have bnd : s.card*(T+1)+L.val ≤ k*(T+1) := by
    have hs : s.card+1 = k := by
      simp only [s, Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      have := i.isLt
      omega
    conv_rhs => rw [← hs, Nat.succ_mul]
    omega
  have hr : represented R r (M+k*(T+1)*d) (Q (moment q c w)) := by
    have h1 := represented_pow (r := r+s.card*(T+1)) L.val
      (represented_mono hf (by omega) le_rfl) (hq i)
    apply represented_mono (hp R r _ _ h1) le_rfl
    have hb := Nat.mul_le_mul_right d bnd
    rw [add_mul] at hb
    omega
  have hsum (l : Fin (T+1)) :
      Q (∑ j, C (c j) • jet (q j) l.val) = C (c i) • Q (jet (q i) l.val) := by
    rw [map_sum, Finset.sum_eq_single i, map_smul]
    · intro j _ hji
      rw [map_smul, show Q = delta (q i)^L.val * P from ((hP _).pow_right _).eq,
        Module.End.mul_apply, hkill j (mem_erase.mpr ⟨hji,mem_univ _⟩) l.val (by omega),
        map_zero, smul_zero]
    · simp
  have hd : derivative (q i) ≠ 0 := fun h => (Nat.ne_of_gt hi) (derivative_eq_zero.mp h)
  let A := w L * (C (c i) * ((L.val.factorial : ℝ[X]) * (derivative (q i) ^ L.val * a)))
  refine ⟨A, ?_, ?_⟩
  · have hfac : (L.val.factorial : ℝ[X]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    exact mul_ne_zero hL (mul_ne_zero (C_ne_zero.mpr hc)
      (mul_ne_zero hfac (mul_ne_zero (pow_ne_zero _ hd) ha)))
  · have e : Q (moment q c w) = A • jet (q i) 0 := by
      rw [moment, map_sum, sum_eq_single L, map_smul, hsum]
      · dsimp only [Q,A]
        rw [Module.End.mul_apply, (delta_jet _ _).1, map_smul, map_smul, ea]
        simp only [mul_smul]
      · intro l _ hne
        rw [map_smul, hsum]
        by_cases hw : w l = 0
        · rw [hw, zero_smul]
        · have lt : l.val < L.val := lt_of_le_of_ne (hmax l hw) (fun h => hne (Fin.ext h))
          dsimp only [Q]
          rw [Module.End.mul_apply, delta_jet_zero _ lt, map_zero, smul_zero, smul_zero]
      · simp
    rw [← e]
    exact hr

private theorem independent {ι : Type} [Fintype ι] (p : ι → ℝ[X]) (hp : ∀ i, p i ≠ 0)
    (hinj : Function.Injective (fun i => (p i).natDegree)) : LinearIndependent ℝ p := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hgj
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (univ.filter fun i => g i ≠ 0)
    (fun i => (p i).natDegree) ⟨j, mem_filter.mpr ⟨mem_univ _,hgj⟩⟩
  have h := congrArg (fun f : ℝ[X] => f.coeff (p i).natDegree) hg
  simp only [finsetSum_coeff, coeff_zero, coeff_smul] at h
  rw [sum_eq_single i, coeff_natDegree] at h
  · exact (mul_ne_zero (mem_filter.mp hi).2 (leadingCoeff_ne_zero.mpr (hp i))) h
  · intro a _ hne
    by_cases hga : g a = 0
    · rw [hga, zero_smul]
    have lt : (p a).natDegree < (p i).natDegree :=
      lt_of_le_of_ne (hmax a (mem_filter.mpr ⟨mem_univ _,hga⟩)) (fun e => hne (hinj e))
    rw [coeff_eq_zero_of_natDegree_lt lt, smul_zero]
  · simp

private theorem rank_bound {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → ℝ[X]) (v : κ → ℝ[X])
    (hind : LinearIndependent ℝ p) (hv : ∀ i, p i ∈ Submodule.span ℝ (Set.range v)) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  let _ : Module.Finite ℝ (Submodule.span ℝ (Set.range v)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range v)
  have hspan : Submodule.span ℝ (Set.range p) ≤ Submodule.span ℝ (Set.range v) :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hv i)
  calc
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range p)) :=
      linearIndependent_iff_card_le_finrank_span.mp hind
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := Submodule.finrank_mono hspan
    _ ≤ _ := by
      have h := finrank_span_le_card (R := ℝ) (Set.range v)
      rw [Set.toFinset_card] at h
      exact h.trans (Fintype.card_range_le v)

private def columns {N : ℕ} (R : Fin N → ℝ[X]) (m : ℕ) :
    Fin N × Fin (2*m+1) → ℝ[X] :=
  fun t => R t.1 * X^t.2.val

private theorem in_columns {N m : ℕ} (R : Fin N → ℝ[X]) (i : Fin N)
    (b : ℝ[X]) (hb : b.natDegree ≤ 2*m) :
    R i * b ∈ Submodule.span ℝ (Set.range (columns R m)) := by
  rw [b.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hb), Finset.mul_sum]
  apply Submodule.sum_mem
  intro j hj
  have hc : R i * X^j ∈ Submodule.span ℝ (Set.range (columns R m)) :=
    Submodule.subset_span ⟨(i,⟨j,mem_range.mp hj⟩),rfl⟩
  rw [← mul_assoc, mul_comm (R i), mul_assoc, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hc

private theorem shifts_in_columns {N m r : ℕ} {R : Fin N → ℝ[X]} {f : StreamPol}
    (hf : represented R r m f) {j v : ℕ} (hj : j ≤ r) (hv : v ≤ m) :
    f j * X^v ∈ Submodule.span ℝ (Set.range (columns R m)) := by
  obtain ⟨b,hb,eb⟩ := hf _ hj
  rw [eb, Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  rw [mul_assoc]
  apply in_columns
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  exact (Nat.add_le_add (hb i) hv).trans_eq (two_mul _).symm

-- The shifts of 2N+1 well-spaced powers have distinct degrees. Their span
-- has more dimensions than the N columns with multipliers of twice the degree.
private theorem gap_contra {N B d : ℕ} {R : Fin N → ℝ[X]} {q A : ℝ[X]}
    (hq : q.natDegree = d) (hd : 0 < d) (ha : A ≠ 0)
    (hf : represented R (2*N*(B+1)) (B*d) (A • jet q 0)) : False := by
  let p : Fin (2*N+1) × Fin (B*d+1) → ℝ[X] :=
    fun t => A * q^(t.1.val*(B+1)) * X^t.2.val
  have hq' : q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hq
    omega
  have hp (t : Fin (2*N+1) × Fin (B*d+1)) : p t ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hq')) (pow_ne_zero _ X_ne_zero)
  have hdeg (t : Fin (2*N+1) × Fin (B*d+1)) :
      (p t).natDegree = A.natDegree + t.1.val*((B+1)*d) + t.2.val := by
    dsimp only [p]
    rw [natDegree_mul (mul_ne_zero ha (pow_ne_zero _ hq')) (pow_ne_zero _ X_ne_zero),
      natDegree_X_pow, natDegree_mul ha (pow_ne_zero _ hq'), natDegree_pow, hq, mul_assoc]
  have hinc (t u : Fin (2*N+1) × Fin (B*d+1)) (hlt : t.1.val < u.1.val) :
      (p t).natDegree < (p u).natDegree := by
    rw [hdeg,hdeg]
    have he := Nat.mul_le_mul_right ((B+1)*d) hlt
    rw [Nat.succ_mul] at he
    have he' : t.2.val < (B+1)*d := by
      rw [Nat.succ_mul B d]
      omega
    omega
  have hinj : Function.Injective (fun t => (p t).natDegree) := by
    intro t u e
    rcases lt_trichotomy t.1.val u.1.val with h | h | h
    · exact (hinc _ _ h).ne e |>.elim
    · apply Prod.ext (Fin.ext h)
      apply Fin.ext
      dsimp only at e
      rw [hdeg,hdeg,h] at e
      omega
    · exact (hinc _ _ h).ne e.symm |>.elim
  have hmem (t : Fin (2*N+1) × Fin (B*d+1)) :
      p t ∈ Submodule.span ℝ (Set.range (columns R (B*d))) := by
    exact shifts_in_columns hf (Nat.mul_le_mul_right (B+1) (show t.1.val ≤ 2*N by omega))
      (show t.2.val ≤ B*d by omega)
  have h := rank_bound p _ (independent p hp hinj) hmem
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  nlinarith

/-- A degree gap for differentiated moments of powers of distinct polynomials. -/
theorem gap (k T N : ℕ) :
    ∃ C₀ : ℕ, ∀ (r B : ℕ), C₀ * (B+1) < r →
    ∀ (q : Fin k → ℝ[X]) (c : Fin k → ℝ)
      (d : ℕ), (0 < d) → (∃ i, (q i).natDegree = d) →
      (∀ i, (q i).natDegree ≤ d) → Function.Injective q → (∀ i, c i ≠ 0) →
    ∀ (w : Fin (T+1) → ℝ[X]) (R : Fin N → ℝ[X])
      (b : Fin (r+1) → Fin N → ℝ[X]),
      (∀ j i, (b j i).natDegree ≤ B*d) →
      (∀ j : Fin (r+1), (∑ l : Fin (T+1), w l *
        ∑ i : Fin k, C (c i) * (derivative^[l.val]) ((q i)^j.val)) =
        ∑ i : Fin N, R i * b j i) → ∀ l, w l = 0 := by
  classical
  let H := k*(T+1)
  refine ⟨2*N*(H+1)+H, ?_⟩
  intro r B hr q c d hd hex hdeg hinj hc w R b hb he l
  by_contra hw
  obtain ⟨i,hi⟩ := hex
  obtain ⟨L,hL,hmax⟩ := Finset.exists_max_image (univ.filter fun a => w a ≠ 0)
    Fin.val ⟨l, mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have hr' : 2*N*(B+H+1)+H ≤ r := by
    apply le_trans _ hr.le
    nlinarith [Nat.zero_le (2*N*H*B), Nat.zero_le (H*B)]
  have hf : represented R (2*N*(B+H+1)+H) (B*d) (moment q c w) := by
    intro j hj
    let u : Fin (r+1) := ⟨j, by omega⟩
    refine ⟨b u,hb u,?_⟩
    simpa only [moment, jet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u] using he u
  obtain ⟨A,hA,hrA⟩ := isolate q c w i (by omega) (hc i) hdeg hinj L (mem_filter.mp hL).2
    (fun a ha => hmax a (mem_filter.mpr ⟨mem_univ _,ha⟩)) hf
  apply gap_contra (B:=B+H) (N:=N) (R:=R) hi hd hA
  rw [add_mul B H d]
  exact hrA

end
end JetGap

open MvPolynomial
noncomputable section
namespace Jet

abbrev Idx (k : ℕ) := Fin k × ℕ

abbrev J (k : ℕ) (K : Type) [CommSemiring K] := MvPolynomial (Idx k) K

variable {k : ℕ} {K E : Type} [Field K] [Field E] [Algebra K E]

def shift : Derivation K (J k K) (J k K) :=
  mkDerivation K (fun i : Idx k => X (i.1, i.2 + 1))

def grad (z : Idx k → E) (P : J k K) (i : Idx k) : E :=
  aeval z (pderiv i P)

def HasOrder (s : ℕ) (P : J k K) : Prop :=
  ∀ i ∈ P.vars, i.2 ≤ s

def Jets (δ : Derivation K E E) (z : Idx k → E) : Prop :=
  ∀ i l, δ (z (i, l)) = z (i, l + 1)

def lead (z : Idx k → E) (s : ℕ) (P : J k K) (i : Fin k) : E :=
  grad z P (i, s)


def Peaks (k r : ℕ) (K E : Type) [Field K] [Field E] [Algebra K E]
    (δ : Derivation K E E) (z : Idx k → E) (c : Fin k → K) : Prop :=
  ∀ (T N C₀ : ℕ),
    (∀ (r' B : ℕ), C₀ * (B+1) < r' →
    ∀ (q : Fin k → Polynomial ℝ) (c : Fin k → ℝ)
      (d : ℕ), (0 < d) → (∃ i, (q i).natDegree = d) →
      (∀ i, (q i).natDegree ≤ d) → Function.Injective q → (∀ i, c i ≠ 0) →
    ∀ (w : Fin (T+1) → Polynomial ℝ) (R : Fin N → Polynomial ℝ)
      (b : Fin (r'+1) → Fin N → Polynomial ℝ),
      (∀ j i, (b j i).natDegree ≤ B*d) →
      (∀ j : Fin (r'+1), (∑ l : Fin (T+1), w l *
        ∑ i : Fin k, Polynomial.C (c i) * (Polynomial.derivative^[l.val]) ((q i)^j.val)) =
        ∑ i : Fin N, R i * b j i) → ∀ l, w l = 0) →
    ∀ (B : ℕ), C₀ * (B+1) < r →
    ∀ (w : Fin (T+1) → E) (R : Fin N → E)
      (b : Fin (r+1) → Fin N → J k K),
      (∀ j i, (b j i).totalDegree ≤ B) →
      (∀ j : Fin (r+1), (∑ l : Fin (T+1), w l *
        ∑ i : Fin k, algebraMap K E (c i) * (δ^[l.val]) ((z (i,0))^j.val)) =
        ∑ i : Fin N, R i * aeval z (b j i)) → ∀ l, w l = 0

def Param {r : ℕ} (a : Fin (r+1) → K) (D : Fin (r+1) → E → E) : Prop :=
  (∀ j x y, D j (x+y) = D j x + D j y) ∧
  (∀ j x y, D j (x*y) = D j x * y + x * D j y) ∧
  (∀ j (x : K), ∃ y : K, D j (algebraMap K E x) = algebraMap K E y) ∧
  ∀ j m, D j (algebraMap K E (a m)) = if j = m then 1 else 0

def Forbidden (k r : ℕ) : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [CharZero K]
    (δ : Derivation K E E) (z : Idx k → E) (a : Fin (r+1) → K) (c : Fin k → K)
    (D : Fin (r+1) → E → E),
    Jets δ z → Param a D → Peaks k r K E δ z c →
    (∑ j : Fin (r+1), algebraMap K E (a j) *
      ∑ i : Fin k, algebraMap K E (c i) * (z (i,0))^j.val) ≠ 0


def Low (z : Idx k → E) (t m : ℕ) : Submodule E (Idx k → E) :=
  Submodule.span E {g | ∃ P : J k K, HasOrder t P ∧ P.totalDegree ≤ m ∧ aeval z P = 0 ∧ g = grad z P}

def Extra (z : Idx k → E) (F : J k K) (t m : ℕ) : Prop :=
  LinearIndependent E (fun l : Fin (t+1) => (Low (K := K) z t m).mkQ (grad z (shift^[l.val] F)))

def Band (k s t : ℕ) : Finset (Idx k) :=
  Finset.univ ×ˢ Finset.Ioc s t

def Cap (K : Type) [Field K] [Algebra K E] (z : Idx k → E) (s A B : ℕ) (y : E) : Prop :=
  ∃ P : J k K, HasOrder s P ∧ P.totalDegree ≤ A ∧
    (∀ d ∈ P.support, Finsupp.weight (fun i : Idx k => if i.2 = 0 then 0 else 1 : Idx k → ℕ) d ≤ B) ∧
    y = aeval z P

def Rows (K : Type) [Field K] [Algebra K E] (z : Idx k → E)
    (s A B : ℕ) (W : Finset (Idx k)) : Submodule E (↥W → E) :=
  Submodule.span E {v | (∀ i : ↥W, Cap K z s A B (v i)) ∧
    Cap K z s A B (∑ i : ↥W, v i * z i.val)}

@[simp] theorem shift_X (i : Idx k) : shift (X i : J k K) = X (i.1, i.2 + 1) := by
  simp [shift]

theorem aeval_shift {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    (P : J k K) : aeval z (shift P) = δ (aeval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add, shift_X, aeval_X, hp]
    rw [← hz]

theorem aeval_iter_shift {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    (n : ℕ) (P : J k K) : aeval z (shift^[n] P) = δ^[n] (aeval z P) := by
  induction n with
  | zero => rfl
  | succ n h => rw [Function.iterate_succ_apply', aeval_shift hz, h, Function.iterate_succ_apply']

theorem shift_sum (P : J k K) : shift P = ∑ i ∈ P.vars, X (i.1,i.2 + 1) * pderiv i P := by
  let D : Derivation K (J k K) (J k K) := ∑ i ∈ P.vars, (X (i.1,i.2 + 1) : J k K) • (pderiv i : Derivation K (J k K) (J k K))
  have eq (Q : J k K) : D Q = ∑ i ∈ P.vars, X (i.1,i.2 + 1) * pderiv i Q := by
    dsimp [D]
    generalize P.vars = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs => simp [Finset.sum_insert hi, hs]
  rw [← eq]
  apply derivation_eq_of_forall_mem_vars
  intro i hi
  rw [eq, Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hji
    rw [pderiv_X_of_ne hji.symm, mul_zero]

theorem derivativeSupport {i : Idx k} {P : J k K} {d : Idx k →₀ ℕ}
    (hd : d ∈ (pderiv i P).support) : d + Finsupp.single i 1 ∈ P.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)

theorem vars_pderiv (i : Idx k) (P : J k K) : (pderiv i P).vars ⊆ P.vars := by
  intro j hj
  obtain ⟨d, hd, hj⟩ := (mem_vars_iff_mem_support j).mp hj
  refine (mem_vars_iff_mem_support j).mpr ⟨_, derivativeSupport hd, ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.add_apply]
  rw [Finsupp.mem_support_iff] at hj
  omega

theorem totalDegree_pderiv_lt {i : Idx k} {P : J k K} (hp : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp) Finsupp.degree
  have h : Finsupp.degree (d + Finsupp.single i 1) ≤ P.totalDegree :=
    le_totalDegree (derivativeSupport hd)
  change Finset.sup _ Finsupp.degree < _
  rw [he]
  rwa [map_add, Finsupp.degree_single] at h

theorem totalDegree_pderiv (i : Idx k) (P : J k K) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  by_cases h : pderiv i P = 0
  · simp [h]
  exact (totalDegree_pderiv_lt h).le

theorem totalDegree_shift (P : J k K) : (shift P).totalDegree ≤ P.totalDegree := by
  rw [shift_sum]
  apply totalDegree_finsetSum_le
  intro i _
  by_cases h : pderiv i P = 0
  · simp [h]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X, add_comm]
  exact totalDegree_pderiv_lt h

theorem HasOrder.shifted {P : J k K} {s : ℕ} (h : HasOrder s P) : HasOrder (s + 1) (shift P) := by
  rw [shift_sum]
  intro j hj
  obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hj)
  rcases Finset.mem_union.mp (vars_mul _ _ hij) with hx | hp
  · simp only [vars_X, Finset.mem_singleton] at hx
    exact hx ▸ (Nat.succ_le_succ (h i hi))
  exact (h _ (vars_pderiv _ _ hp)).trans (Nat.le_succ s)

theorem HasOrder.iter {P : J k K} {s : ℕ} (h : HasOrder s P) (n : ℕ) :
    HasOrder (s + n) (shift^[n] P) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.shifted

theorem totalDegree_iter_shift (P : J k K) (n : ℕ) :
    (shift^[n] P).totalDegree ≤ P.totalDegree := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (totalDegree_shift _).trans ih

theorem HasOrder.grad_zero {P : J k K} {s : ℕ} (h : HasOrder s P) (z : Idx k → E)
    (i : Idx k) (hi : s < i.2) : grad z P i = 0 := by
  rw [grad, pderiv_eq_zero_of_notMem_vars (fun h' => hi.not_ge (h i h')), map_zero]

theorem pderiv_shift_zero (i : Fin k) (P : J k K) :
    pderiv (i, 0) (shift P) = shift (pderiv (i, 0) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have h : (j.1, j.2 + 1) ≠ (i, 0) := by simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, shift_X, hp]
    rw [pderiv_X_of_ne h]
    by_cases h' : j = (i, 0)
    · subst j
      simp only [pderiv_X_self, Derivation.map_one_eq_zero]
      ring
    rw [pderiv_X_of_ne h', map_zero]
    ring

theorem pderiv_shift_succ (i : Fin k) (s : ℕ) (P : J k K) :
    pderiv (i, s + 1) (shift P) = shift (pderiv (i, s + 1) P) + pderiv (i, s) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    have h : pderiv (i, s + 1) (X (j.1, j.2 + 1) : J k K) = pderiv (i,s) (X j) := by
      simp [pderiv_X, Pi.single_apply, Prod.ext_iff]
    have h' : shift (pderiv (i, s + 1) (X j : J k K)) = 0 := by
      simp [pderiv_X, Pi.single_apply, apply_ite shift]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, shift_X, hp, h, h']
    ring

theorem lead_shift {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    {s : ℕ} {P : J k K} (h : HasOrder s P) : lead z (s+1) (shift P) = lead z s P := by
  funext i
  unfold lead grad
  rw [pderiv_shift_succ, map_add, aeval_shift hz]
  change δ (grad z P (i, s+1)) + _ = _
  rw [h.grad_zero _ _ (Nat.lt_succ_self _), map_zero, zero_add]

theorem lead_iter_shift {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    {s : ℕ} {P : J k K} (h : HasOrder s P) (n : ℕ) :
    lead z (s+n) (shift^[n] P) = lead z s P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← add_assoc, lead_shift hz (h.iter n), ih]


namespace Generic
open Filter

private theorem smooth (A L : Type) [CommRing A] [IsDomain A] [CharZero A]
    [Field L] [Algebra A L] (h : Function.Injective (algebraMap A L)) :
    Algebra.FormallySmooth A L := by
  let T := FractionRing A
  let ι : T →+* L := IsFractionRing.lift h
  let : Algebra T L := ι.toAlgebra
  let : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap h x).symm
  have : Algebra.FormallySmooth A T :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis T L
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth T L :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  exact Algebra.FormallySmooth.comp A T L

private theorem liftD {A L : Type} [CommRing A] [IsDomain A] [CharZero A]
    [Field L] (ι : A →+* L) (hi : Function.Injective ι)
    (d : A → L) (ha : ∀ x y, d (x+y) = d x + d y)
    (hm : ∀ x y, d (x*y) = d x * ι y + ι x * d y) :
    ∃ D : L → L, (∀ x y, D (x+y) = D x + D y) ∧
       (∀ x y, D (x*y) = D x * y + x * D y) ∧ ∀ x, D (ι x) = d x := by
  have dz : d 0 = 0 := by
    have h := ha 0 0
    simpa using h.symm
  have do' : d 1 = 0 := by
    have h := hm 1 1
    simpa using h.symm
  let ι' : A →+* DualNumber L :=
    { toFun x := ⟨ι x, d x⟩
      map_zero' := TrivSqZeroExt.ext ι.map_zero dz
      map_one' := TrivSqZeroExt.ext ι.map_one do'
      map_add' x y := TrivSqZeroExt.ext (map_add ι x y) (ha x y)
      map_mul' x y := TrivSqZeroExt.ext (map_mul ι x y) ((hm x y).trans (add_comm _ _)) }
  let : Algebra A L := ι.toAlgebra
  let : Algebra A (DualNumber L) := ι'.toAlgebra
  have : Algebra.FormallySmooth A L := smooth A L hi
  let π : DualNumber L →ₐ[A] L :=
    { (TrivSqZeroExt.fstHom L L L).toRingHom with commutes' := fun _ => rfl }
  have hp : Function.Surjective π := fun x => ⟨⟨x,0⟩,rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := by
    refine ⟨2,?_⟩
    refine (pow_two (RingHom.ker π)).trans ?_
    change _ = (⊥ : Ideal (DualNumber L))
    apply le_antisymm _ bot_le
    apply Ideal.mul_le.mpr
    intro x hx y hy
    have x0 : x.fst = 0 := RingHom.mem_ker.mp hx
    have y0 : y.fst = 0 := RingHom.mem_ker.mp hy
    rw [Ideal.mem_bot]
    exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_mul,x0,zero_mul];rfl)
      (by rw [DualNumber.snd_mul,x0,y0,mul_zero,zero_mul,add_zero];rfl)
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A L) π hp hn
  have hf (x : L) : (f x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A L) π hp hn x
  refine ⟨fun x => (f x).snd,?_,?_,fun x => congrArg TrivSqZeroExt.snd (f.commutes x)⟩
  · intro x y
    dsimp only; rw [map_add,TrivSqZeroExt.snd_add]
  · intro x y
    dsimp only; rw [map_mul,DualNumber.snd_mul,hf,hf,add_comm]

variable {r : ℕ}

private theorem param [CharZero K] (a : Fin (r+1) → K)
    (ι : MvPolynomial (Fin (r+1)) ℝ →+* K) (hi : Function.Injective ι)
    (hx : ∀ j, ι (X j) = a j) : ∃ D : Fin (r+1) → E → E, Param a D := by
  choose d da dm dx using fun j : Fin (r+1) =>
    liftD ι hi (fun p => ι (pderiv j p))
      (by intros; simp only [map_add]) (by intros; simp only [pderiv_mul,map_add,map_mul])
  choose D Da Dm Dx using fun j : Fin (r+1) =>
    liftD (algebraMap K E) (algebraMap K E).injective (fun x => algebraMap K E (d j x))
      (by intros; simp only [da,map_add]) (by intros; simp only [dm,map_add,map_mul])
  refine ⟨D,Da,Dm,fun j x => ⟨d j x,Dx j x⟩,?_⟩
  intro j m
  rw [Dx,← hx,dx,pderiv_X]
  by_cases h : j = m
  · simp [h]
  · simp [h]

variable {S : Type}

private abbrev KU (U : Ultrafilter S) := Germ (U : Filter S) ℝ
private abbrev AU (U : Ultrafilter S) := Germ (U : Filter S) (Polynomial ℝ)

local instance domU (U : Ultrafilter S) : IsDomain (AU U) := by
  let : NoZeroDivisors (AU U) := by
    constructor
    intro x y
    induction x, y using Germ.inductionOn₂ with
    | h f g =>
      intro hfg
      have h : ∀ᶠ s in (U : Filter S), f s = 0 ∨ g s = 0 :=
        (Germ.coe_eq.mp (show (↑(f*g) : AU U) = ↑(0 : S → Polynomial ℝ) from hfg)).mono
          fun _ h => mul_eq_zero.mp h
      exact (Ultrafilter.eventually_or.mp h).imp (fun x => Germ.coe_eq.mpr x)
        (fun y => Germ.coe_eq.mpr y)
  exact NoZeroDivisors.to_isDomain _

private def constants (U : Ultrafilter S) : KU U →+* AU U where
  toFun := Germ.map Polynomial.C
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => Polynomial.C_0)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => Polynomial.C_1)
  map_add' x y := Germ.inductionOn₂ x y fun f g =>
    Germ.coe_eq.mpr (Eventually.of_forall fun i => map_add Polynomial.C (f i) (g i))
  map_mul' x y := Germ.inductionOn₂ x y fun f g =>
    Germ.coe_eq.mpr (Eventually.of_forall fun i => map_mul Polynomial.C (f i) (g i))

local instance charU (U : Ultrafilter S) : CharZero (AU U) := by
  let := (constants U).toAlgebra
  exact charZero_of_injective_algebraMap (constants U).injective

private abbrev EU (U : Ultrafilter S) := FractionRing (AU U)

local instance algU (U : Ultrafilter S) : Algebra (KU U) (EU U) :=
  ((algebraMap (AU U) (EU U)).comp (constants U)).toAlgebra

private abbrev coeffU (U : Ultrafilter S) : (S → ℝ) →+* KU U :=
  Germ.coeRingHom _

private def polyU (U : Ultrafilter S) : (S → Polynomial ℝ) →+* EU U :=
  (algebraMap (AU U) (EU U)).comp (Germ.coeRingHom _)

private theorem polyU_C (U : Ultrafilter S) (f : S → ℝ) :
    polyU U (fun s => Polynomial.C (f s)) = algebraMap (KU U) (EU U) (coeffU U f) :=
  rfl

private theorem polyU_eq (U : Ultrafilter S) {f g : S → Polynomial ℝ} :
    polyU U f = polyU U g ↔ ∀ᶠ s in (U : Filter S), f s = g s :=
  (IsFractionRing.injective (AU U) (EU U)).eq_iff.trans Germ.coe_eq

private theorem mkDelta (U : Ultrafilter S) :
    ∃ δ : Derivation (KU U) (EU U) (EU U), ∀ f : S → Polynomial ℝ,
      δ (polyU U f) = polyU U (fun s => Polynomial.derivative (f s)) := by
  let ι := algebraMap (AU U) (EU U)
  let d : AU U → AU U := Germ.map Polynomial.derivative
  have da : ∀ x y, d (x+y) = d x + d y :=
    fun x y => Germ.inductionOn₂ x y fun f g =>
      Germ.coe_eq.mpr (Eventually.of_forall fun i => map_add Polynomial.derivative (f i) (g i))
  have dm : ∀ x y, d (x*y) = d x * y + x * d y :=
    fun x y => Germ.inductionOn₂ x y fun f g =>
      Germ.coe_eq.mpr (Eventually.of_forall fun _ => Polynomial.derivative_mul)
  obtain ⟨D,Da,Dm,Dx⟩ := liftD ι (IsFractionRing.injective _ _) (fun x => ι (d x))
    (by intros; simp only [da,map_add]) (by intros; simp only [dm,map_add,map_mul])
  have Dc (c : KU U) : D (algebraMap (KU U) (EU U) c) = 0 := by
    change D (ι (constants U c)) = 0
    rw [Dx]
    have hz : d (constants U c) = 0 := Germ.inductionOn c fun f =>
      Germ.coe_eq.mpr (Eventually.of_forall fun _ => Polynomial.derivative_C)
    rw [hz,map_zero]
  refine ⟨{ toFun := D
            map_add' := Da
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ },fun f => Dx _⟩
  · intro c x
    change D (c • x) = c • D x
    rw [Algebra.smul_def, Algebra.smul_def, Dm, Dc, zero_mul, zero_add]
  · change D 1 = 0
    simpa using Dc 1
  · intro x y
    change D (x*y) = x * D y + y * D x
    rw [Dm,mul_comm _ y,add_comm]

private theorem degree_lift (U : Ultrafilter S)
    (d : S → ℕ) (z : Idx k → S → Polynomial ℝ)
    (hz : ∀ i s, (z i s).natDegree ≤ d s) (p : J k (KU U)) :
    ∃ b : S → Polynomial ℝ, polyU U b = aeval (fun i => polyU U (z i)) p ∧
      ∀ s, (b s).natDegree ≤ p.totalDegree * d s := by
  classical
  induction p using MvPolynomial.induction_on'' with
  | C c =>
    rw [aeval_C]
    induction c using Germ.inductionOn with
    | h f =>
      exact ⟨fun s => Polynomial.C (f s),polyU_C U f,fun s => by simp⟩
  | monomial_add a b p ha hb ih im =>
    have hs : (monomial a b + p).support = (monomial a b).support ∪ p.support := by
      apply Finsupp.support_add_eq
      change Disjoint (monomial a b).support p.support
      simpa [support_monomial,hb] using (show a ∉ p.support from ha)
    obtain ⟨f,hf,df⟩ := ih
    obtain ⟨g,hg,dg⟩ := im
    refine ⟨g + f,by rw [map_add,hg,hf,map_add],?_⟩
    intro s
    apply (Polynomial.natDegree_add_le (g s) (f s)).trans
    refine max_le ((dg s).trans <| Nat.mul_le_mul_right _ ?_)
      ((df s).trans <| Nat.mul_le_mul_right _ ?_)
    · apply totalDegree_le_of_support_subset
      rw [hs]
      exact Finset.subset_union_left
    · apply totalDegree_le_of_support_subset
      rw [hs]
      exact Finset.subset_union_right
  | mul_X p n ih =>
    by_cases hp : p = 0
    · exact ⟨0,by simp [hp],fun s => by simp⟩
    obtain ⟨f,hf,df⟩ := ih
    refine ⟨f * z n,by rw [map_mul,hf,map_mul,aeval_X],?_⟩
    intro s
    rw [totalDegree_mul_of_isDomain hp (X_ne_zero _),totalDegree_X,add_mul,one_mul]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (df s) (hz n s))

private theorem clear_denoms (U : Ultrafilter S) {I : Type} [Finite I] (f : I → EU U) :
    ∃ D : EU U, D ≠ 0 ∧ ∃ W : I → S → Polynomial ℝ, ∀ i, polyU U (W i) = D * f i := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (AU U)) f
  let D := algebraMap (AU U) (EU U) d.val
  have hD : D ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero d.2
      (IsFractionRing.injective (AU U) (EU U) (h.trans (map_zero _).symm))
  refine ⟨D,hD,?_⟩
  refine Classical.axiomOfChoice (r := fun i (f' : S → Polynomial ℝ) => polyU U f' = D * f i) ?_
  intro i
  obtain ⟨g,hg⟩ := hd i
  rw [Algebra.smul_def] at hg
  induction g using Germ.inductionOn with
  | h p => exact ⟨p,hg⟩

private theorem polyU_sum (U : Ultrafilter S) {I : Type} [Fintype I]
    (f : S → I → Polynomial ℝ) :
    polyU U (fun s => ∑ i, f s i) = ∑ i, polyU U (fun s => f s i) := by
  rw [← map_sum]
  congr 1
  ext s : 1
  rw [Finset.sum_apply]

private theorem polyU_mul (U : Ultrafilter S) (f g : S → Polynomial ℝ) :
    polyU U (fun s => f s * g s) = polyU U f * polyU U g :=
  map_mul (polyU U) f g

private theorem polyU_pow (U : Ultrafilter S) (f : S → Polynomial ℝ) (n : ℕ) :
    polyU U (fun s => f s ^ n) = polyU U f ^ n :=
  map_pow (polyU U) f n

private theorem polyU_iter (U : Ultrafilter S) (δ : Derivation (KU U) (EU U) (EU U))
    (hδ : ∀ f : S → Polynomial ℝ, δ (polyU U f) = polyU U (fun s => Polynomial.derivative (f s)))
    (f : S → Polynomial ℝ) (l : ℕ) :
    polyU U (fun s => Polynomial.derivative^[l] (f s)) = δ^[l] (polyU U f) := by
  induction l with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',← hδ,ih]

private structure Bad (k r : ℕ) where
  a : Fin (r+1) → ℝ
  q : Fin k → Polynomial ℝ
  c : Fin k → ℝ
  d : ℕ
  dpos : 0 < d
  dmax : ∃ i, (q i).natDegree = d
  dle : ∀ i, (q i).natDegree ≤ d
  inj : Function.Injective q
  nz : ∀ i, c i ≠ 0
  rel : (∑ j : Fin (r+1), Polynomial.C (a j) *
          ∑ i : Fin k, Polynomial.C (c i) * (q i)^j.val) = 0

private def jetRep (i : Idx k) (s : Bad k r) :=
  Polynomial.derivative^[i.2] (s.q i.1)

private theorem jetRep_le (i : Idx k) (s : Bad k r) : (jetRep i s).natDegree ≤ s.d := by
  obtain ⟨i,l⟩ := i
  change (Polynomial.derivative^[l] (s.q i)).natDegree ≤ s.d
  induction l with
  | zero => exact s.dle i
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)

private def zU (U : Ultrafilter (Bad k r)) (i : Idx k) : EU U := polyU U (jetRep i)

private def cU (U : Ultrafilter (Bad k r)) (i : Fin k) : KU U :=
  coeffU U (fun s => s.c i)

private theorem isJets (U : Ultrafilter (Bad k r)) (δ : Derivation (KU U) (EU U) (EU U))
    (hδ : ∀ f : Bad k r → Polynomial ℝ,
      δ (polyU U f) = polyU U (fun s => Polynomial.derivative (f s))) :
    Jets δ (zU U) := by
  intro i l
  unfold zU jetRep
  rw [hδ]
  simp only [Function.iterate_succ_apply']

private theorem isPeaks (U : Ultrafilter (Bad k r)) (δ : Derivation (KU U) (EU U) (EU U))
    (hδ : ∀ f : Bad k r → Polynomial ℝ,
      δ (polyU U f) = polyU U (fun s => Polynomial.derivative (f s))) :
    Peaks k r (KU U) (EU U) δ (zU U) (cU U) := by
  intro T N C₀ gap B hr w R b hb hrel
  obtain ⟨D,hD,F,hF⟩ := clear_denoms U (Sum.elim w R)
  let W (l : Fin (T+1)) := F (.inl l)
  let V (i : Fin N) := F (.inr i)
  have hW (l) : polyU U (W l) = D * w l := hF (.inl l)
  have hV (i) : polyU U (V i) = D * R i := hF (.inr i)
  choose β hβ dβ using fun j i => degree_lift U Bad.d jetRep jetRep_le (b j i)
  have db (s : Bad k r) (j i) : (β j i s).natDegree ≤ B * s.d :=
    (dβ j i s).trans (Nat.mul_le_mul_right _ (hb j i))
  have hz (i) : polyU U (fun s => s.q i) = zU U (i,0) := rfl
  have hev : ∀ᶠ s in (U : Filter (Bad k r)), ∀ j : Fin (r+1),
      (∑ l : Fin (T+1), W l s *
        ∑ i : Fin k, Polynomial.C (s.c i) * Polynomial.derivative^[l.val] ((s.q i)^j.val)) =
      ∑ i : Fin N, V i s * β j i s := by
    rw [eventually_all]
    intro j
    apply (polyU_eq U).mp
    simp only [polyU_sum,polyU_mul,polyU_C,polyU_iter U δ hδ,polyU_pow,hz,hW,hV,hβ]
    simpa only [Finset.mul_sum, ← mul_assoc,cU,zU] using! congrArg (D * ·) (hrel j)
  intro l
  have h0 : polyU U (W l) = polyU U 0 := (polyU_eq U).mpr (hev.mono fun s hs =>
    gap r B hr s.q s.c s.d s.dpos s.dmax s.dle s.inj s.nz
      (fun l => W l s) (fun i => V i s) (fun j i => β j i s) (db s) hs l)
  rw [hW,map_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left hD

private theorem gen_filter (hdense : ∀ p : MvPolynomial (Fin (r+1)) ℝ, p ≠ 0 →
    ∃ s : Bad k r, eval s.a p ≠ 0) :
    ∃ U : Ultrafilter (Bad k r), ∀ p : MvPolynomial (Fin (r+1)) ℝ, p ≠ 0 →
      ∀ᶠ s in (U : Filter (Bad k r)), eval s.a p ≠ 0 := by
  let F : Filter (Bad k r) :=
    { sets := {t | ∃ p : MvPolynomial (Fin (r+1)) ℝ, p ≠ 0 ∧
                    ∀ s : Bad k r, eval s.a p ≠ 0 → s ∈ t}
      univ_sets := ⟨1,one_ne_zero,fun _ _ => trivial⟩
      sets_of_superset := by
        rintro t t' ⟨p,hp,ht⟩ h
        exact ⟨p,hp,fun s hs => h (ht s hs)⟩
      inter_sets := by
        rintro t t' ⟨p,hp,ht⟩ ⟨q,hq,ht'⟩
        refine ⟨p*q,mul_ne_zero hp hq,?_⟩
        intro s hs
        rw [map_mul] at hs
        exact ⟨ht s (left_ne_zero_of_mul hs),ht' s (right_ne_zero_of_mul hs)⟩ }
  have : F.NeBot := by
    rw [neBot_iff]
    intro h
    have he : (∅ : Set (Bad k r)) ∈ F := by rw [h]; exact mem_bot
    obtain ⟨p,hp,ht⟩ := he
    obtain ⟨s,hs⟩ := hdense p hp
    exact ht s hs
  exact ⟨Ultrafilter.of F, fun p hp => Ultrafilter.of_le F ⟨p,hp,fun _ h => h⟩⟩

private theorem open_full (h : Forbidden k r) :
    ∃ p : MvPolynomial (Fin (r+1)) ℝ, p ≠ 0 ∧ ∀ s : Bad k r, eval s.a p = 0 := by
  by_contra! hdense
  obtain ⟨U,hU⟩ := gen_filter hdense
  let ι : MvPolynomial (Fin (r+1)) ℝ →+* KU U :=
    (coeffU U).comp (RingHom.pi fun s : Bad k r => eval s.a)
  have hi : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hn
    have h0 : ∀ᶠ s in (U : Filter (Bad k r)), eval s.a p = 0 := Germ.coe_eq.mp hp
    exact (h0.and (hU p hn)).exists.elim fun _ hs => hs.2 hs.1
  let a : Fin (r+1) → KU U := fun j => coeffU U (fun s => s.a j)
  have hx (j) : ι (X j) = a j :=
    Germ.coe_eq.mpr (Eventually.of_forall fun _ => eval_X j)
  obtain ⟨D,hD⟩ := param (E := EU U) a ι hi hx
  obtain ⟨δ,hδ⟩ := mkDelta U
  apply h (KU U) (EU U) δ (zU U) a (cU U) D (isJets U δ hδ) hD (isPeaks U δ hδ)
  have hr := (polyU_eq U (f := fun s =>
    ∑ j : Fin (r+1), Polynomial.C (s.a j) *
          ∑ i : Fin k, Polynomial.C (s.c i) * (s.q i)^j.val) (g := 0)).mpr
      (Eventually.of_forall Bad.rel)
  have hz (i) : polyU U (fun s => s.q i) = zU U (i,0) := rfl
  simpa only [polyU_sum,polyU_mul,polyU_C,polyU_pow,hz,map_zero,a,cU] using hr

private theorem make_bad {a : Fin (r + 1) → ℝ} {q : Fin k → Polynomial ℝ}
    (hinj : Function.Injective fun i => (q i).eval 1)
    (hnc : ∀ i, (q i).eval 1 ≠ (q i).eval 0)
    (hdep : ¬ LinearIndependent ℝ fun i => Polynomial.aeval (q i)
      (∑ j : Fin (r + 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ))) :
    ∃ m : Fin (k+1), ∃ s : Bad (max 1 m.val) r, s.a = a := by
  classical
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c,hc,i₀,hc₀⟩ := hdep
  let t := Finset.univ.filter fun i => c i ≠ 0
  have ht : t.Nonempty := ⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc₀⟩⟩
  have htk : t.card ≤ k := (Finset.card_le_univ t).trans (by simp)
  refine ⟨⟨t.card,Nat.lt_succ_of_le htk⟩,?_⟩
  dsimp only
  rw [max_eq_right (Finset.card_pos.mpr ht)]
  let e : Fin t.card ≃ ↥t := t.equivFin.symm
  let Q (i : Fin t.card) := q (e i)
  let C' (i : Fin t.card) := c (e i)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => (Q j).natDegree)
    ⟨e.symm ⟨i₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc₀⟩⟩,Finset.mem_univ _⟩
  have hpos : 0 < (Q i).natDegree := by
    by_contra! h
    obtain ⟨x,hx⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    apply hnc (e i)
    change (Q i).eval 1 = (Q i).eval 0
    rw [← hx,Polynomial.eval_C,Polynomial.eval_C]
  have inj : Function.Injective Q := fun x y hxy => e.injective <|
    Subtype.ext <| hinj (congrArg (Polynomial.eval 1) hxy)
  have nz : ∀ i, C' i ≠ 0 := fun i => (Finset.mem_filter.mp (e i).property).2
  refine ⟨⟨a,Q,C',(Q i).natDegree,hpos,⟨i,rfl⟩,fun j => hi j (Finset.mem_univ _),
    inj,nz,?_⟩,rfl⟩
  let P := ∑ j : Fin (r+1), Polynomial.C (a j) * Polynomial.X ^ j.val
  let f (i : Fin k) := c i • Polynomial.aeval (q i) P
  have hsum : ∑ j, C' j • Polynomial.aeval (Q j) P = 0 := calc
    _ = ∑ i : ↥t, f i := e.sum_comp (fun i => f i)
    _ = ∑ i ∈ t, f i := Finset.sum_attach t f
    _ = ∑ i, f i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi h
      have h0 : c i = 0 := by simpa [t,hi] using h
      simp [f,h0]
    _ = 0 := hc
  simp only [P,map_sum,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
    Polynomial.algebraMap_eq, Algebra.smul_def, Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  simp only [Finset.mul_sum]
  simpa only [mul_left_comm (Polynomial.C (C' _)) (Polynomial.C (a _))] using hsum

end Generic

theorem generic_large (h : ∀ k : ℕ, 0 < k → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Forbidden k r)
    (k : ℕ) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
    h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
      ∀ q : Fin k → Polynomial ℝ, Function.Injective (fun i => (q i).eval 1) →
        (∀ i, (q i).eval 1 ≠ (q i).eval 0) →
        LinearIndependent ℝ fun i => Polynomial.aeval (q i)
          (∑ j : Fin (r + 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)) := by
  classical
  choose f hf using fun i : Fin (k+1) => h (max 1 i.val) (by omega)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f ⟨0,Finset.mem_univ _⟩
  refine ⟨f i,?_⟩
  intro r hi'
  have hr (j : Fin (k+1)) : f j ≤ r := (hi j (Finset.mem_univ _)).trans hi'
  choose P hp hP using fun j => Generic.open_full (hf j r (hr j))
  refine ⟨∏ j, P j,Finset.prod_ne_zero_iff.mpr (fun j _ => hp j),?_⟩
  intro a ha _ q hinj hnc
  by_contra hdep
  obtain ⟨m,s,hs⟩ := Generic.make_bad (a := a) hinj hnc hdep
  rw [map_prod] at ha
  apply Finset.prod_ne_zero_iff.mp ha m (Finset.mem_univ _)
  rw [← hs]
  exact hP m s

theorem generic_open (h : ∀ k : ℕ, 0 < k → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Forbidden k r)
    (k : ℕ) (_hk : 0 < k) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
    h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
      ∀ q : Fin k → Polynomial ℝ, Function.Injective (fun i => (q i).eval 1) →
        (∀ i, (q i).eval 1 ≠ (q i).eval 0) →
        LinearIndependent ℝ fun i => Polynomial.aeval (q i)
          (∑ j : Fin (r + 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)) := by
  obtain ⟨r₀,hr⟩ := generic_large h k
  exact ⟨max 1 r₀,le_max_left _ _,hr _ (le_max_right _ _)⟩


/- The filtration counts total degree and degree away from order zero separately. -/
namespace Cost

def wt (i : Idx k) : ℕ := if i.2 = 0 then 0 else 1

def Box (K : Type) [Field K] [Algebra K E] (z : Idx k → E)
    (T : Finset (Idx k)) (a b : ℕ) (x : E) : Prop :=
  ∃ P : J k K, (∀ i ∈ P.vars, i.2 = 0 ∨ i ∈ T) ∧ P.totalDegree ≤ a ∧
    (∀ d ∈ P.support, Finsupp.weight wt d ≤ b) ∧ x = aeval z P

variable {z : Idx k → E} {T U : Finset (Idx k)}
  {a b a' b' m s t : ℕ} {x y : E}

theorem Box.mono (h : Box K z T a b x) (ha : a ≤ a') (hb : b ≤ b') :
    Box K z T a' b' x := by
  obtain ⟨P,hv,hd,hw,rfl⟩ := h
  exact ⟨P,hv,hd.trans ha,fun d h => (hw d h).trans hb,rfl⟩

theorem Box.more (h : Box K z T a b x) (hT : T ⊆ U) : Box K z U a b x := by
  obtain ⟨P,hv,hd,hw,rfl⟩ := h
  exact ⟨P,fun i hi => (hv i hi).imp_right (fun h => hT h),hd,hw,rfl⟩

theorem Box.const (c : K) : Box K z T a b (algebraMap K E c) := by
  classical
  refine ⟨C c,by simp,by simp,?_,by simp⟩
  intro d hd
  by_cases hx : c = 0
  · simp [hx] at hd
  · simp only [support_C, if_neg hx, Finset.mem_singleton] at hd
    subst d
    simp

theorem Box.zero : Box K z T a b 0 := by simpa using (Box.const (E:=E) (z:=z)
    (a:=a) (b:=b) (T:=T) (0:K))

theorem Box.one : Box K z T a b 1 := by simpa using (Box.const (E:=E) (z:=z)
    (a:=a) (b:=b) (T:=T) (1:K))

theorem Box.var (i : Idx k) (hi : i.2 = 0 ∨ i ∈ T) : Box K z T 1 (wt i) (z i) := by
  refine ⟨X i,?_,by simp,?_,by simp⟩
  · simpa using hi
  · simp [support_X, Finsupp.weight_single]

theorem Box.base (i : Fin k) : Box K z T 1 0 (z (i,0)) :=
  Box.var (i,0) (.inl rfl)

theorem Box.free {i : Idx k} (hi : i ∈ T) : Box K z T 1 1 (z i) :=
  (Box.var i (.inr hi)).mono le_rfl (by unfold wt; split <;> simp)

theorem Box.add (h : Box K z T a b x) (h' : Box K z T a b y) :
    Box K z T a b (x+y) := by
  obtain ⟨P,hv,hd,hw,rfl⟩ := h
  obtain ⟨Q,hv',hd',hw',rfl⟩ := h'
  refine ⟨P+Q,?_,(totalDegree_add _ _).trans (max_le hd hd'),?_,by simp⟩
  · intro i hi
    exact (Finset.mem_union.mp (vars_add_subset P Q hi)).elim (hv i) (hv' i)
  · intro d he
    exact (Finset.mem_union.mp (support_add he)).elim (hw d) (hw' d)

theorem Box.neg (h : Box K z T a b x) : Box K z T a b (-x) := by
  obtain ⟨P,hv,hd,hw,rfl⟩ := h
  refine ⟨-P,by rw [vars_neg]; exact hv, by simpa,by rw [support_neg]; exact hw,by simp⟩

theorem Box.sub (h : Box K z T a b x) (h' : Box K z T a b y) :
    Box K z T a b (x-y) := by simpa [sub_eq_add_neg] using h.add h'.neg

theorem Box.mul (h : Box K z T a b x) (h' : Box K z T a' b' y) :
    Box K z T (a+a') (b+b') (x*y) := by
  obtain ⟨P,hv,hd,hw,rfl⟩ := h
  obtain ⟨Q,hv',hd',hw',rfl⟩ := h'
  refine ⟨P*Q,?_,(totalDegree_mul _ _).trans (Nat.add_le_add hd hd'),?_,by simp⟩
  · intro i hi
    exact (Finset.mem_union.mp (vars_mul P Q hi)).elim (hv i) (hv' i)
  · intro d he
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul P Q he)
    rw [map_add]
    exact Nat.add_le_add (hw u hu) (hw' v hv)


theorem Box.pow (h : Box K z T a b x) (n : ℕ) : Box K z T (n*a) (n*b) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Box.one
  | succ n ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact ih.mul h

theorem Box.sum {ι : Type} {f : ι → E} (V : Finset ι)
    (h : ∀ i ∈ V, Box K z T a b (f i)) : Box K z T a b (∑ i ∈ V, f i) := by
  classical
  induction V using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Box.zero
  | insert i V hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Box.prod {ι : Type} {f : ι → E} (V : Finset ι)
    (u v : ι → ℕ) (h : ∀ i ∈ V, Box K z T (u i) (v i) (f i)) :
    Box K z T (∑ i ∈ V, u i) (∑ i ∈ V, v i) (∏ i ∈ V, f i) := by
  classical
  induction V using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Box.one
  | insert i V hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Box.det {n : ℕ} (A : Matrix (Fin n) (Fin n) E)
    (h : ∀ i j, Box K z T a b (A i j)) : Box K z T (n*a) (n*b) A.det := by
  rw [Matrix.det_apply]
  apply Box.sum
  intro σ _
  have hp : Box K z T (n*a) (n*b) (∏ i, A (σ i) i) := by
    simpa using (Box.prod (f := fun i => A (σ i) i) Finset.univ
      (fun _ => a) (fun _ => b) (fun i _ => h _ _))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · simpa [hσ] using hp
  · simpa [hσ] using hp.neg



/- Choose independent columns by taking a basis out of the spanning columns. -/
theorem pivots {n : ℕ} {ι : Type} [Fintype ι] (v : Fin n → ι → E)
    (hv : LinearIndependent E v) :
    ∃ j : Fin n → ι, Function.Injective j ∧
      (Matrix.of (fun i l : Fin n => v i (j l))).det ≠ 0 := by
  let A := Matrix.of v
  have hh : Module.finrank E (Submodule.span E (Set.range A.col)) = n := by
    rw [← Matrix.rank_eq_finrank_span_cols, LinearIndependent.rank_matrix (M := A) hv, Fintype.card_fin]
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq E (Set.range A.col)
  have ex : ∃ f : Fin (Module.finrank E (Submodule.span E (Set.range A.col))) → Fin n → E,
      (∀ i, f i ∈ Set.range A.col) ∧ LinearIndependent E f := ⟨f,hf,hi⟩
  rw [hh] at ex
  obtain ⟨w,hw,hli⟩ := ex
  choose j hj using hw
  have heq : w = (Matrix.of (fun i l : Fin n => v i (j l))).col := funext (fun i => (hj i).symm)
  refine ⟨j, ?_, ?_⟩
  · exact fun i l h => hli.injective ((hj i).symm.trans ((congrArg A.col h).trans (hj l)))
  · rw [heq] at hli
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hli)).ne_zero

theorem scaled_rows {n : ℕ} {ι : Type} {v : Fin n → ι → E}
    (hv : LinearIndependent E v) {u : E} (hu : u ≠ 0) :
    LinearIndependent E (fun i j => u * v i j) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg i
  have hh : ∑ j, (g j * u) • v j = 0 := by
    have hscale (j) : (g j * u) • v j = g j • (fun l => u * v j l) := by
      ext l
      simp [mul_assoc]
    simpa only [hscale] using hg
  exact (mul_eq_zero.mp (hv _ hh i)).resolve_right hu


theorem solve {W : Finset (Idx k)} {n : ℕ} (v : Fin n → ↥W → E)
    (hv : LinearIndependent E v)
    (hc : ∀ i j, Box K z T a b (v i j))
    (hr : ∀ i, Box K z T a b (∑ l : ↥W, v i l * z l.val)) :
    ∃ V : Finset (Idx k), V ⊆ W ∧ V.card + n = W.card ∧ ∃ d : E, d ≠ 0 ∧
      Box K z T (n*a) (n*b) d ∧
      ∀ i ∈ W, Box K z (T∪V) (n*(a+1)+1) (n*(b+1)+1) (d * z i) := by
  classical
  obtain ⟨j,hj,hdet⟩ := pivots v hv
  let A := Matrix.of (fun i l : Fin n => v i (j l))
  let S := Finset.univ.image j
  let R := Finset.univ \ S
  let V := R.image (fun l : ↥W => l.val)
  have hV (l : ↥W) (hl : l ∈ R) : l.val ∈ V := Finset.mem_image_of_mem _ hl
  have hinc : T ⊆ T ∪ V := Finset.subset_union_left
  have hA (i l) : Box K z T a b (A i l) := hc i _
  have hd := Box.det A hA
  refine ⟨V, ?_, ?_, A.det, hdet, hd, ?_⟩
  · intro i hi
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hi
    exact m.property
  · have hs : S.card = n := by
      simp [S, Finset.card_image_of_injective _ hj]
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_coe, hs] at hcard
    rwa [show V.card = R.card from Finset.card_image_of_injective _ Subtype.val_injective]
  · let y := fun i => z (j i).val
    have hy (i) : Box K z (T∪V) (a+1) (b+1) (A.mulVec y i) := by
      have he : A.mulVec y i = (∑ l : ↥W, v i l * z l.val) -
          ∑ l ∈ R, v i l * z l.val := by
        have hh : (∑ l ∈ S, v i l * z l.val) + ∑ l ∈ R, v i l * z l.val =
            ∑ l : ↥W, v i l * z l.val := Finset.sum_add_sum_compl S _
        rw [← hh,add_sub_cancel_right]
        exact (Finset.sum_image (f := fun l : ↥W => v i l * z l.val) (s := Finset.univ) hj.injOn).symm
      rw [he]
      refine ((hr i).more hinc |>.mono (Nat.le_succ _) (Nat.le_succ _)).sub (Box.sum R ?_)
      exact fun l hl => ((hc i l).more hinc).mul (Box.free (Finset.mem_union_right _ (hV l hl)))
    intro i hi
    let l : ↥W := ⟨i,hi⟩
    change Box K z _ _ _ (A.det * z l.val)
    by_cases hl : l ∈ S
    · obtain ⟨o,_,ho⟩ := Finset.mem_image.mp hl
      rw [← ho]
      change Box K z _ _ _ (A.det * y o)
      have hh : (A.updateCol o (A.mulVec y)).det = A.det * y o := by
        rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
          Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [←hh]
      refine (Box.det _ ?_).mono (Nat.le_succ _) (Nat.le_succ _)
      intro p q
      rw [Matrix.updateCol_apply]
      split
      · exact hy p
      · exact ((hA p q).more hinc).mono (Nat.le_succ _) (Nat.le_succ _)
    · have hl' : l ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ l,hl⟩
      exact ((hd.more hinc).mul (Box.free (Finset.mem_union_right _ (hV l hl')))).mono
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)



theorem solveRows {W : Finset (Idx k)} {A B p : ℕ}
    (hp : p ≤ Module.finrank E (Rows K z s A B W))
    {u : E} (hu : u ≠ 0)
    (hh : ∀ y : E, Cap K z s A B y → Box K z T a b (u*y)) :
    ∃ V : Finset (Idx k), V ⊆ W ∧ V.card + p ≤ W.card ∧ ∃ d : E, d ≠ 0 ∧
      Box K z T (W.card*(a+1)+1) (W.card*(b+1)+1) d ∧
      ∀ i ∈ W, Box K z (T∪V) (W.card*(a+1)+1) (W.card*(b+1)+1) (d * z i) := by
  let R : Set (↥W → E) :=
    {v | (∀ i : ↥W, Cap K z s A B (v i)) ∧ Cap K z s A B (∑ i : ↥W, v i * z i.val)}
  let n := Module.finrank E (Submodule.span E R)
  obtain ⟨v,hv,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq E R
  obtain ⟨V,hV,hc,d,hd,hq,hn⟩ := solve (z := z) (fun i j => u*v i j) (scaled_rows hi hu)
    (fun i j => hh _ ((hv i).1 j)) (by
      intro i
      simpa only [Finset.mul_sum, mul_assoc] using hh _ (hv i).2)
  change V.card + n = W.card at hc
  change p ≤ n at hp
  have h1 : n ≤ W.card := by omega
  refine ⟨V,hV,by omega,d,hd,hq.mono ?_ ?_,fun i h => (hn i h).mono ?_ ?_⟩
  · exact (Nat.mul_le_mul h1 (Nat.le_succ a)).trans (Nat.le_succ _)
  · exact (Nat.mul_le_mul h1 (Nat.le_succ b)).trans (Nat.le_succ _)
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _

@[simp] theorem size_band (k s t : ℕ) : (Band k s t).card = k*(t-s) := by
  simp [Band]

theorem ofCap (h : Cap K z s a b x) : Box K z (Band k 0 s) a b x := by
  obtain ⟨P,ho,hd,hw,rfl⟩ := h
  refine ⟨P,?_,hd,hw,rfl⟩
  intro i hi
  have he := ho i hi
  simp only [Band,Finset.mem_product,Finset.mem_univ,true_and,Finset.mem_Ioc]
  omega


/- At lower orders the same nonzero denominator serves every jet. -/
def keep (s n : ℕ) (V : Finset (Fin k)) : Finset (Idx k) :=
  Band k 0 s ∪ V ×ˢ Finset.Ioc s n

theorem keep_inc {V : Finset (Fin k)} (s t : ℕ) :
    keep s t V ⊆ keep s (t+1) V :=
  Finset.union_subset_union (Finset.Subset.refl _) (Finset.product_subset_product
    (Finset.Subset.refl _) (Finset.Ioc_subset_Ioc_right (Nat.le_succ _)))

theorem keep_bound (V : Finset (Fin k)) :
    (keep s t V).card ≤ k*s+V.card*(t-s) := by
  unfold keep
  simpa using (Finset.card_union_le (Band k 0 s) (V ×ˢ Finset.Ioc s t))

def Model (K : Type) [Field K] [Algebra K E] (z : Idx k → E)
    (T : Finset (Idx k)) (l d : ℕ) : Prop :=
  ∃ u : E, u ≠ 0 ∧ Box K z T d d u ∧
    ∀ i ∈ Band k 0 l, Box K z T d d (u * z i)

theorem startModel {p M : ℕ}
    (hp : p ≤ Module.finrank E (Rows K z s M M (Band k s (s+1)))) :
    ∃ V : Finset (Fin k), V.card ≤ k-p ∧
      Model K z (keep s (s+1) V) (s+1) (k*(M+1)+2) := by
  have hcap (y : E) (h : Cap K z s M M y) : Box K z (Band k 0 s) M M (1 * y) := by
    rw [one_mul]; exact ofCap h
  obtain ⟨W,hW,hw,u,hu,hd,hN⟩ := solveRows hp one_ne_zero hcap
  rw [size_band, Nat.add_sub_cancel_left, Nat.mul_one] at hw hd hN
  let V := W.image Prod.fst
  have h1 : V.card ≤ W.card := Finset.card_image_le
  have inc : Band k 0 s ∪ W ⊆ keep s (s+1) V := by
    refine Finset.union_subset_union (Finset.Subset.refl _) ?_
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi,(Finset.mem_product.mp (hW hi)).2⟩
  have hb : Band k 0 s ⊆ keep s (s+1) V := Finset.subset_union_left
  have hh := hd.more hb
  refine ⟨V,by omega,u,hu,hh.mono (Nat.le_succ _) (Nat.le_succ _),?_⟩
  intro i hi
  by_cases hi' : i.2 ≤ s
  · have hh' : i ∈ Band k 0 s := by
      simp only [Band,Finset.mem_product,Finset.mem_univ,true_and,Finset.mem_Ioc] at hi ⊢
      exact ⟨hi.1,hi'⟩
    exact hh.mul (Box.free (hb hh'))
  · have hh' : i ∈ Band k s (s+1) := by
      simp only [Band,Finset.mem_product,Finset.mem_univ,true_and,Finset.mem_Ioc] at hi ⊢
      omega
    exact ((hN i hh').more inc).mono (Nat.le_succ _) (Nat.le_succ _)


theorem dBox {δ : Derivation K E E} (hz : Jets δ z) {u : E} (h : Box K z T a a x)
    (hs : ∀ i : Idx k, i.2 = 0 ∨ i ∈ T → Box K z U b b (u * z (i.1,i.2+1)))
    (ht : T ⊆ U) : Box K z U (a+b) (a+b) (u * δ x) := by
  obtain ⟨P,hv,hd,_,rfl⟩ := h
  rw [← aeval_shift hz, shift_sum, map_sum, Finset.mul_sum]
  apply Box.sum
  intro i hi
  rw [map_mul, aeval_X, ← mul_assoc, mul_comm]
  have hp : Box K z U a a (aeval z (pderiv i P)) := by
    have hdeg := (totalDegree_pderiv i P).trans hd
    refine ⟨pderiv i P, ?_, hdeg, ?_, rfl⟩
    · intro j hj
      exact (hv j (vars_pderiv i P hj)).imp_right (fun h => ht h)
    · intro d hd
      apply le_trans _ ((le_totalDegree hd).trans hdeg)
      rw [Finsupp.weight_apply]
      apply Finset.sum_le_sum
      intro l _
      simp only [smul_eq_mul,wt]
      split <;> simp
  exact hp.mul (hs i (hv i hi))


-- Clear one denominator for each occurrence of a positive-order variable.
private theorem substitute_monomial {u : E}
    (hz : ∀ i ∈ Band k 0 s, Box K z T m m (u * z i))
    (d : Idx k →₀ ℕ) (hs : ∀ i ∈ d.support, i.2 ≤ s) :
    Box K z T (Finsupp.degree d + Finsupp.weight wt d * m) (Finsupp.weight wt d * m)
      (u^(Finsupp.weight wt d) * d.prod fun i n => z i ^ n) := by
  have hf (i : Idx k) (hi : i ∈ d.support) :
      Box K z T (d i + d i * wt i * m) (d i * wt i * m)
        (u^(d i * wt i) * z i ^ d i) := by
    by_cases h : i.2 = 0
    · have e : i = (i.1,0) := Prod.ext rfl h
      have hb : Box K z T 1 0 (z i) := e.symm ▸ Box.base i.1
      simpa [wt,h] using hb.pow (d i)
    · have hb := hz i (Finset.mem_product.mpr
        ⟨Finset.mem_univ _,Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h,hs _ hi⟩⟩)
      have h' := (hb.pow (d i)).mono (Nat.le_add_left (d i * m) (d i)) le_rfl
      simpa [wt,h,mul_pow] using h'
  have hp := Box.prod (f := fun i => u^(d i * wt i) * z i ^ d i) d.support
    (fun i => d i + d i * wt i * m) (fun i => d i * wt i * m) hf
  simpa only [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    Finset.sum_mul] using hp

theorem substitute {u : E} (hd : Box K z T m m u)
    (hz : ∀ i ∈ Band k 0 s, Box K z T m m (u * z i)) (hx : Cap K z s a b x) :
    Box K z T (a+b*m) (b*m) (u^b * x) := by
  obtain ⟨P,ho,hdeg,hw,rfl⟩ := hx
  rw [P.as_sum, map_sum, Finset.mul_sum]
  apply Box.sum
  intro d h
  rw [aeval_monomial, mul_left_comm]
  have he : Finsupp.degree d ≤ a := (le_totalDegree h).trans hdeg
  have hb : Finsupp.weight wt d ≤ b := hw d h
  have hp := substitute_monomial hz d (fun i hi =>
    ho i ((mem_vars_iff_mem_support i).mpr ⟨d,h,hi⟩))
  have hpad := (hd.pow (b - Finsupp.weight wt d)).mul hp
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb] at hpad
  have hmul : (b-Finsupp.weight wt d)*m + Finsupp.weight wt d * m = b*m := by
    rw [← add_mul, Nat.sub_add_cancel hb]
  exact ((Box.const (a:=0) (b:=0) (coeff d P)).mul hpad).mono (by omega) (by omega)


private theorem limited_card (D : Finset (Idx k →₀ ℕ)) (T : Finset (Idx k)) (a b : ℕ)
    (ha : ∀ u ∈ D, ∀ i, u i ≤ a)
    (hb : ∀ u ∈ D, Finsupp.weight wt u ≤ b)
    (ht : ∀ u ∈ D, ∀ i ∈ u.support, i.2 = 0 ∨ i ∈ T) :
    D.card ≤ (a+1)^k * (b+1)^T.card := by
  classical
  have hi (u : ↥D) (i : Idx k) : u.val i * wt i ≤ b := by
    apply le_trans _ (hb u u.property)
    by_cases h : i ∈ u.val.support
    · simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul]
      exact Finset.single_le_sum (f := fun j => u.val j * wt j) (fun _ _ => Nat.zero_le _) h
    · simp [Finsupp.notMem_support_iff.mp h]
  let g : ↥D → (Fin k → Fin (a+1)) × (↥T → Fin (b+1)) := fun u =>
    (fun i => ⟨u.val (i,0),Nat.lt_succ_of_le (ha u u.property _)⟩,
     fun i => ⟨u.val i.val * wt i.val,Nat.lt_succ_of_le (hi u i)⟩)
  have inj : Function.Injective g := by
    intro u v huv
    apply Subtype.ext
    ext i
    by_cases h : i.2 = 0
    · obtain ⟨i,j⟩ := i
      change j = 0 at h
      subst j
      exact congrArg Fin.val (congrFun (congrArg Prod.fst huv) i)
    by_cases hT : i ∈ T
    · have eq := congrArg Fin.val (congrFun (congrArg Prod.snd huv) ⟨i,hT⟩)
      simpa only [g,wt,if_neg h,mul_one] using eq
    · have hu (u : ↥D) : u.val i = 0 := by
        by_contra hn
        exact hT ((ht _ u.property i (Finsupp.mem_support_iff.mpr hn)).resolve_left h)
      rw [hu,hu]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective g inj

private theorem box_dep {I : Type} [Fintype I] (f : I → E)
    (hf : ∀ i, Box K z T a b (f i))
    (hs : (a+1)^k * (b+1)^T.card < Fintype.card I) :
    ∃ c : I → K, (∑ i, c i • f i) = 0 ∧ ∃ i, c i ≠ 0 := by
  classical
  choose P hv hd hw he using hf
  let D := Finset.univ.biUnion (fun i => (P i).support)
  have hD : D.card ≤ (a+1)^k * (b+1)^T.card := by
    apply limited_card D T a b
    · intro u hu j
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
      exact (le_degreeOf_of_mem_support j hi).trans
        (((P i).degreeOf_le_totalDegree j).trans (hd i))
    · intro u hu
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
      exact hw i u hi
    · intro u hu j hj
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
      exact hv i j ((mem_vars_iff_mem_support j).mpr ⟨u,hi,hj⟩)
  let v : I → ↥D → K := fun i m => coeff m.val (P i)
  have hdep : ¬ LinearIndependent K v := by
    intro h
    have hl := h.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe] at hl
    exact hs.not_ge (hl.trans hD)
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c,hc,hne⟩ := hdep
  have hP : ∑ i, c i • P i = 0 := by
    ext u
    rw [coeff_sum,coeff_zero]
    by_cases hu : u ∈ D
    · have h := congrFun hc ⟨u,hu⟩
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,coeff_smul,v] using h
    · apply Finset.sum_eq_zero
      intro i hi
      have hx : u ∉ (P i).support := fun h => hu (Finset.mem_biUnion.mpr ⟨i,hi,h⟩)
      rw [coeff_smul,notMem_support_iff.mp hx,smul_zero]
  refine ⟨c,?_,hne⟩
  simpa only [he,map_sum,map_smul,map_zero] using congrArg (aeval z : J k K →ₐ[K] E) hP

private def expo {W : Finset (Idx k)} {n : ℕ} (e : ↥W → Fin n) : Idx k →₀ ℕ :=
  Finsupp.onFinset W (fun i => if h : i ∈ W then (e ⟨i,h⟩).val else 0)
    (fun i hi => by by_contra h; simp [h] at hi)

private theorem expo_sub {W : Finset (Idx k)} {n : ℕ} (e : ↥W → Fin n) :
    (expo e).support ⊆ W := by
  intro i hi
  by_contra h
  simp [Finsupp.mem_support_iff,expo,h] at hi

private theorem expo_inj (W : Finset (Idx k)) (n : ℕ) :
    Function.Injective (expo (W := W) (n := n)) := by
  intro e f h
  funext i
  apply Fin.ext
  simpa [expo,i.property] using congrArg (fun x : Idx k →₀ ℕ => x i.val) h

private theorem expo_le {W : Finset (Idx k)} {n : ℕ} (e : ↥W → Fin n) :
    (∑ i ∈ W, expo e i) ≤ W.card*n := by
  simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul W (expo e) n (fun i hi => by
    simpa only [expo,Finsupp.onFinset_apply,dif_pos hi] using (e ⟨i,hi⟩).isLt.le)

private theorem mon_box {W : Finset (Idx k)} {d : E}
    (h : Box K z T a b d) (hx : ∀ i ∈ W, Box K z T a b (d * z i))
    (M n : ℕ) (hM : W.card*n ≤ M) (e : ↥W → Fin n) :
    Box K z T (M*a) (M*b) (d^M * ∏ i ∈ W, z i ^ expo e i) := by
  let j := ∑ i ∈ W, expo e i
  have hj : j ≤ M := (expo_le e).trans hM
  have hmul := Box.prod (f := fun i => (d * z i)^expo e i) W
    (fun i => expo e i * a) (fun i => expo e i * b)
    (fun i hi => (hx i hi).pow _)
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    ← Finset.sum_mul] at hmul
  have hh := (h.pow (M-j)).mul hmul
  change Box K z T ((M-j)*a + j*a) ((M-j)*b + j*b)
    (d^(M-j) * (d^j * ∏ i ∈ W, z i ^ expo e i)) at hh
  rwa [← add_mul,← add_mul,← mul_assoc,← pow_add,Nat.sub_add_cancel hj] at hh

theorem counted (T W : Finset (Idx k)) (M n a b : ℕ)
    {z : Idx k → E} {d : E} (hd : d ≠ 0)
    (h : Box K z T a b d)
    (hx : ∀ i ∈ W, Box K z T a b (d * z i))
    (hM : W.card*n ≤ M)
    (hb : (M*a+1)^k * (M*b+1)^T.card < n^W.card) :
    ∃ P : J k K, P ≠ 0 ∧ P.vars ⊆ W ∧ P.totalDegree ≤ M ∧ aeval z P = 0 := by
  classical
  let f : (↥W → Fin n) → E := fun e => d^M * ∏ i ∈ W, z i ^ expo e i
  have hs : (M*a+1)^k * (M*b+1)^T.card < Fintype.card (↥W → Fin n) := by
    simpa [Fintype.card_fun] using hb
  obtain ⟨c,hc,e₀,he₀⟩ := box_dep f (mon_box h hx M n hM) hs
  let P : J k K := ∑ e, monomial (expo e) (c e)
  refine ⟨P,?_,?_,?_,?_⟩
  · have hx : coeff (expo e₀) P = c e₀ := by
      simp [P,coeff_sum,coeff_monomial,(expo_inj W n).eq_iff]
    intro hP
    exact he₀ (hx.symm.trans <| by rw [hP,coeff_zero])
  · apply Finset.Subset.trans (vars_sum_subset _ _)
    intro i hi
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hi
    by_cases h' : c e = 0
    · simp [h'] at he
    rw [vars_monomial h'] at he
    exact expo_sub e he
  · apply totalDegree_finsetSum_le
    intro e _
    by_cases h' : c e = 0
    · simp [h']
    rw [totalDegree_monomial _ h',Finsupp.sum_of_support_subset _ (expo_sub e)
      (fun _ j => j) (fun _ _ => rfl)]
    exact (expo_le e).trans hM
  · apply mul_left_cancel₀ (pow_ne_zero M hd)
    simp only [P,map_sum,Finset.mul_sum,mul_zero]
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro e _
    rw [aeval_monomial,Finsupp.prod_of_support_subset _ (expo_sub e)
      (fun i j => z i ^ j) (fun _ _ => pow_zero _)]
    rw [Algebra.smul_def,mul_left_comm]

end Cost
def grow (k : ℕ) := 100 * (k+1)
namespace Cost
private theorem scaleSize (k H e l q M A B : ℕ)
    (hp : 0 < H) (he : (grow k + e + 13)*k ≤ H)
    (hl : l ≤ 3*k*H) (hq : 2*q+H ≤ 2*l)
    (hm : 1 < M) (hM : l ≤ M) (ha : A ≤ M^(e+12)) (hb : B ≤ M^12) :
    ∃ n : ℕ, l*n ≤ M^grow k ∧ (M^grow k*A+1)^k * (M^grow k*B+1)^q < n^l := by
  let u := 100*k+99
  have hg : grow k = u+1 := by unfold grow u; omega
  have bound (x e : ℕ) (h : x ≤ M^e) :
      M^grow k * x + 1 ≤ M^(grow k + e + 1) := by
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt (Nat.mul_le_mul_left (M^grow k) h)
    rw [← pow_add]
    exact Nat.pow_lt_pow_right hm (Nat.lt_succ_self _)
  refine ⟨M^u,?_,?_⟩
  · rw [hg,pow_succ' M u]
    exact Nat.mul_le_mul_right _ hM
  · have ax : M^grow k*A+1 ≤ M^(grow k+e+13) := by
      exact bound _ _ ha
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left ax k)
      (Nat.pow_le_pow_left (bound _ _ hb) q)) ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    apply Nat.pow_lt_pow_right hm
    have hmul := Nat.mul_le_mul_left (grow k + 13) hq
    unfold grow at he hmul ⊢
    unfold u
    nlinarith only [he,hl,hmul,hp,Nat.zero_le (k*H)]

theorem scales (p s t e h₀ : ℕ) (hp : p < k) :
    ∃ H N : ℕ, s+t+1 ≤ H ∧ h₀ ≤ H ∧
    ∀ M A B q : ℕ, N ≤ M → A ≤ M^(e+12) → B ≤ M^12 →
      q ≤ k*s+(k-p)*H+(k-p-1)*(H-s)+t →
    ∃ n : ℕ, (k-p)*(2*H+1)*n ≤ M^grow k ∧
      (M^grow k*A+1)^k * (M^grow k*B+1)^q < n^((k-p)*(2*H+1)) := by
  let H := s+t+1 + h₀ + (grow k + e + 13)*k + 2*(k*s+t)
  let l := (k-p)*(2*H+1)
  have hH : 0 < H := by unfold H; omega
  refine ⟨H,l+2,by unfold H; omega,by unfold H; omega,?_⟩
  intro M A B q hm ha hb hq
  apply scaleSize k H e l q M A B hH (by unfold H; omega) _ _ (by omega) (by omega) ha hb
  · exact (Nat.mul_le_mul (Nat.sub_le k p) (show 2*H+1 ≤ 3*H by omega)).trans
      (le_of_eq (by ring))
  · have h₁ := Nat.mul_le_mul_left (k-p-1) (Nat.sub_le H s)
    have h₂ : (k-p-1)*H + H = (k-p)*H := by
      rw [← Nat.succ_mul]
      exact congrArg (· * H) (by omega)
    have h₃ : 2*(k*s+t) ≤ H := by unfold H; omega
    unfold l
    nlinarith only [h₁,h₂,h₃,hq,Nat.zero_le (k-p)]


variable {z : Idx k → E} {T U : Finset (Idx k)} {s t m : ℕ}

theorem stepModel {δ : Derivation K E E} (hz : Jets δ z) (V : Finset (Fin k))
    (hn : s+1 ≤ t) (hm : Model K z (keep s t V) t m) :
    Model K z (keep s (t+1) V) (t+1) (3*m+1) := by
  obtain ⟨u,hu,hD,hx⟩ := hm
  have hi : keep s t V ⊆ keep s (t+1) V := keep_inc s t
  have hc := hD.more hi
  have hs (i : Idx k) (h : i.2 = 0 ∨ i ∈ keep s t V) :
      Box K z (keep s (t+1) V) (m+1) (m+1) (u * z (i.1,i.2+1)) := by
    by_cases hh : i.2 ≤ s
    · have hl : (i.1,i.2+1) ∈ Band k 0 t := by simp [Band]; omega
      exact ((hx _ hl).more hi).mono (Nat.le_succ _) (Nat.le_succ _)
    · simp only [keep,Band,Finset.mem_union,Finset.mem_product,Finset.mem_univ,true_and,
        Finset.mem_Ioc] at h
      have h' : i.1 ∈ V ∧ s < i.2 ∧ i.2 ≤ t :=
        h.resolve_left (by omega) |>.resolve_left (by omega)
      have hl : (i.1,i.2+1) ∈ keep s (t+1) V := by
        refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h'.1, Finset.mem_Ioc.mpr ?_⟩)
        dsimp; omega
      exact hc.mul (Box.free hl)
  have hdD := dBox hz hD hs hi
  refine ⟨u^3,pow_ne_zero _ hu,(hc.pow 3).mono (by omega) (by omega),?_⟩
  rintro ⟨i,l⟩ hl
  simp [Band] at hl
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  by_cases he : l = 0
  · subst l
    have hv : (i,1) ∈ Band k 0 t := by simp [Band]; omega
    rw [show u^3 * z (i,1) = u^2 * (u*z (i,1)) by ring]
    exact ((hc.pow 2).mul ((hx _ hv).more hi)).mono (by omega) (by omega)
  have hq := hx (i,l) (by simp [Band];omega)
  have hdq := dBox hz hq hs hi
  have hid : u^3 * z (i,l+1) = u*(u*δ (u*z (i,l))) - (u*z (i,l))*(u*δ u) := by
    simp only [Derivation.leibniz, smul_eq_mul, hz i l]
    ring
  rw [hid]
  exact ((hc.mul hdq).sub ((hq.more hi).mul hdD)).mono (by omega) (by omega)



theorem Model.up {a : ℕ} (h : Model K z T t m) (h' : m ≤ a) : Model K z T t a := by
  obtain ⟨u,hu,hb,hz⟩ := h
  exact ⟨u,hu,hb.mono h' h',fun i hi => (hz i hi).mono h' h'⟩

theorem lowModel {δ : Derivation K E E} (hz : Jets δ z) {p M H : ℕ}
    (hp : p ≤ Module.finrank E (Rows K z s M M (Band k s (s+1))))
    (hH : 0 < H) (hM : 4^H * (2*k+2) ≤ M) :
    ∃ T : Finset (Idx k), T.card ≤ k*s + (k-p)*H ∧ Model K z T (H+s) (M^2) := by
  obtain ⟨V,hV,ho⟩ := startModel hp
  have hi (j : ℕ) : 1 ≤ j →
      Model K z (keep s (j+s) V) (j+s) (4^j * (k*(M+1)+2)) := by
    induction j with
    | zero => omega
    | succ j ih =>
      intro _
      by_cases hj : j = 0
      · subst j
        rw [add_comm 1 s]
        exact ho.up (by simp)
      have hm := stepModel hz V (by omega : s+1 ≤ j+s) (ih (by omega))
      rw [Nat.succ_add]
      apply hm.up
      have hh : 0 < 4^j * (k * (M+1) + 2) := by positivity
      rw [pow_succ' _ j, mul_assoc (4 : ℕ) (4^j)]
      omega
  refine ⟨keep s (H+s) V, ?_, (hi H hH).up ?_⟩
  · apply (keep_bound V).trans
    rw [Nat.add_sub_cancel]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right H hV) _
  · have hm : 1 ≤ M := le_trans (show 0 < 4^H*(2*k+2) by positivity) hM
    have hs : k*(M+1)+2 ≤ (2*k+2)*M := by nlinarith
    calc
      _ ≤ 4^H * ((2*k+2)*M) := Nat.mul_le_mul_left _ hs
      _ = 4^H * (2*k+2)*M := (mul_assoc ..).symm
      _ ≤ M^2 := by rw [sq];exact Nat.mul_le_mul_right M hM



/- Substitute for lower variables first. The potentially large degree A is
   charged only on the original k variables. -/
theorem combineRows {n A B : ℕ} (hs : Model K z T s m)
    (hp : n ≤ Module.finrank E (Rows K z s A B (Band k s t))) :
    ∃ V : Finset (Idx k), V.card + n ≤ k*(t-s) ∧
      ∃ d : E, d ≠ 0 ∧
      let a := k*(t-s)*(A+B*m+1)+1+m+1
      let b := k*(t-s)*(B*m+1)+1+m
      Box K z (T∪V) a b d ∧
      ∀ i : Idx k, i.2 ≤ t → Box K z (T∪V) a b (d*z i) := by
  obtain ⟨u,hu,hd,hx⟩ := hs
  obtain ⟨V,hV,hw,v,hv,hb,hz⟩ := solveRows hp (pow_ne_zero B hu) (T := T)
    (a:=A+B*m) (b:=B*m) (fun _ h => substitute hd hx h)
  rw [size_band] at hw hb hz
  have inc : T ⊆ T ∪ V := Finset.subset_union_left
  have hD := hd.more inc
  have hV' := hb.more inc
  refine ⟨V,hw,v*u,mul_ne_zero hv hu,(hV'.mul hD).mono (Nat.le_succ _) le_rfl,?_⟩
  intro i hi
  by_cases ho : s < i.2
  · have h : i ∈ Band k s t := Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_Ioc.mpr ⟨ho,hi⟩⟩
    rw [mul_right_comm v u (z i)]
    exact ((hz i h).mul hD).mono (Nat.le_succ _) le_rfl
  by_cases hi0 : i.2 = 0
  · have hB : Box K z (T ∪ V) 1 0 (z i) := by
      simpa [wt,hi0] using (Box.var (K:=K) (z:=z) (T:=T ∪ V) i (.inl hi0))
    exact (hV'.mul hD).mul hB
  have h : i ∈ Band k 0 s := Finset.mem_product.mpr
    ⟨Finset.mem_univ _,Finset.mem_Ioc.mpr (by omega)⟩
  rw [mul_assoc v u (z i)]
  exact (hV'.mul ((hx i h).more inc)).mono (Nat.le_succ _) le_rfl



theorem sizes {M e r w l : ℕ} (hh : 2 ≤ M) (hw : w ≤ M)
    (hl : l ≤ M) (hr : r ≤ M^e) :
    w*(r+M+(l+M)*M^2+1)+1+M^2+1 ≤ M^(e+12) ∧ w*((l+M)*M^2+1)+1+M^2 ≤ M^12 := by
  have up {u v : ℕ} (h : u ≤ v) : M^u ≤ M^v := Nat.pow_le_pow_right (by omega) h
  have inc {x y i : ℕ} (hx : x ≤ M^i) (hy : y ≤ M^i) : x+y ≤ M^(i+1) := by
    rw [pow_succ]
    nlinarith
  have one (i) : 1 ≤ M^i := Nat.one_le_pow i M (by omega)
  have ha : l+M ≤ M^2 := by simpa only [pow_one] using inc (i:=1) (by simpa) (by simp)
  have hb : (l+M)*M^2 ≤ M^4 := calc
    _ ≤ M^2*M^2 := Nat.mul_le_mul_right _ ha
    _ = M^4 := by ring
  have hc : r+M ≤ M^(e+5) :=
    inc (hr.trans (up (by omega))) (by simpa using up (u:=1) (v:=e+4) (by omega))
  have mulW {x i : ℕ} (hx : x ≤ M^i) : w*x ≤ M^(i+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul hw hx
  constructor
  · have hx := mulW (inc (inc hc (hb.trans (up (by omega)))) (one _))
    have hy := inc (inc (inc hx (one _)) (up (u:=2) (by omega))) (one _)
    exact hy.trans (up (by omega))
  · have hx := mulW (inc hb (one _))
    have hy := inc (inc hx (one _)) (up (u:=2) (by omega))
    exact hy.trans (up (by omega))

end Cost

theorem expand (p s t e : ℕ) (hp : p < k) :
    ∃ H N : ℕ, s+t+1 ≤ H ∧
    ∀ (r M : ℕ), N ≤ M → r ≤ M ^ e →
    ∀ (K E : Type) [Field K] [Field E] [Algebra K E]
      (δ : Derivation K E E) (z : Idx k → E) (U : Finset (Fin k)),
      Jets δ z → U.card = k-p →
      p ≤ Module.finrank E (Rows K z s M M (Band k s (s+1))) →
      p*(2*H-(H+s)) + (2*H-(H+s)-t) ≤
        Module.finrank E (Rows K z (H+s) (r+M) (2*H+M) (Band k (H+s) (2*H))) →
      ∃ P : J k K, P ≠ 0 ∧ (∀ i ∈ P.vars, i.1 ∈ U) ∧
        HasOrder (2*H) P ∧ P.totalDegree ≤ M ^ grow k ∧ aeval z P = 0 := by
  obtain ⟨H,N,hH,_,hsc⟩ := Cost.scales p s t e 0 hp
  let w := k*(2*H-(H+s))
  refine ⟨H,N+4^H*(2*k+2)+w+2*H+2,hH,?_⟩
  intro r M hm hr K E _ _ _ δ z U hz hU hlo hhi
  obtain ⟨T,hT,hmd⟩ := Cost.lowModel hz hlo (H:=H) (by omega) (by omega)
  obtain ⟨V,hV,d,hd,hdB,hVZ⟩ := Cost.combineRows hmd hhi
  have hq : (T∪V).card ≤ k*s+(k-p)*H+(k-p-1)*(H-s)+t := by
    rw [show 2*H-(H+s) = H-s by omega] at hV
    rw [Nat.sub_mul _ 1, Nat.sub_mul k p (H-s), one_mul]
    have h := Finset.card_union_le T V
    omega
  obtain ⟨hA,hB⟩ := Cost.sizes (show 2 ≤ M by omega) (show w ≤ M by omega)
    (show 2*H ≤ M by omega) hr
  obtain ⟨n,hn,hb⟩ := hsc M _ _ _ (by omega) hA hB hq
  let W := U ×ˢ Finset.Iic (2*H)
  have hW : W.card = (k-p)*(2*H+1) := by simp [W,hU]
  rw [← hW] at hn hb
  obtain ⟨P,hP,hv,ht,he⟩ := Cost.counted _ W _ _ _ _ hd hdB
    (fun i h => hVZ i (Finset.mem_Iic.mp (Finset.mem_product.mp h).2)) hn hb
  exact ⟨P,hP,fun _ h => (Finset.mem_product.mp (hv h)).1,
    fun _ h => Finset.mem_Iic.mp (Finset.mem_product.mp (hv h)).2,ht,he⟩



namespace Elim

open Finsupp

def Limited (f : Idx k → ℕ) (B : ℕ) (P : J k K) : Prop :=
  ∀ d ∈ P.support, weight f d ≤ B

def posW (i : Idx k) : ℕ := if i.2 = 0 then 0 else 1

def exc (S : ℕ) (i : Idx k) : ℕ := i.2 - S

variable {f : Idx k → ℕ} {B s t : ℕ} {P : J k K}

lemma extract_one {i : Idx k} {d : Idx k →₀ ℕ} (h : i ∈ d.support) :
    ∃ e, d = e + Finsupp.single i 1 := by
  refine ⟨d - Finsupp.single i 1, (tsub_add_cancel_of_le ?_).symm⟩
  exact Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))

lemma weight_mem {i : Idx k} {d : Idx k →₀ ℕ} (h : i ∈ d.support) :
    f i ≤ weight f d := by
  obtain ⟨e, rfl⟩ := extract_one h
  rw [map_add, weight_single, one_smul]; exact Nat.le_add_left _ _

lemma weight_lower (h : HasOrder s P) : Limited (exc s) 0 P := by
  intro d hd
  change d.sum (fun x n => n • exc s x) ≤ 0
  refine le_of_eq (Finset.sum_eq_zero ?_)
  intro i hi
  change d i • (i.2 - s) = 0
  rw [Nat.sub_eq_zero_of_le (h i ((mem_vars_iff_mem_support i).mpr ⟨_, hd, hi⟩)), smul_zero]

lemma weight_pos (P : J k K) : Limited posW P.totalDegree P := by
  intro d hd
  refine le_trans ?_ (le_totalDegree hd)
  change d.sum (fun x n => n • posW x) ≤ _
  apply Finset.sum_le_sum
  intro i _
  simp only [posW, smul_eq_mul]
  split <;> simp

lemma Limited.mono (h : Limited f B P) (hb : B ≤ t) : Limited f t P :=
  fun d hd => (h d hd).trans hb

lemma Limited.dp (h : Limited f B P) (i : Idx k) : Limited f B (pderiv i P) := by
  intro d hd
  have h' := h _ (derivativeSupport hd)
  rw [map_add] at h'
  exact (Nat.le_add_right _ _).trans h'

lemma Limited.shifted (h : Limited f B P)
    (hf : ∀ i, f (i.1, i.2+1) ≤ f i + 1) : Limited f (B+1) (shift P) := by
  rw [shift_sum]
  intro d hd
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (support_sum hd)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hi)
  rw [support_X, Finset.mem_singleton] at ha
  subst a
  have h' := h _ (derivativeSupport hb)
  rw [map_add, weight_single, one_smul] at h' ⊢
  have h1 := hf i
  omega

lemma Limited.iter (h : Limited f B P)
    (hf : ∀ i, f (i.1, i.2+1) ≤ f i + 1) (n : ℕ) :
    Limited f (B+n) (shift^[n] P) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.shifted hf

lemma limited_exc (h : HasOrder s P) (n : ℕ) :
    Limited (exc s) n (shift^[n] P) := by
  simpa using (weight_lower h).iter (by intro i; simp only [exc]; omega) n

lemma limited_pos (h : HasOrder 0 P) (n : ℕ) : Limited posW n (shift^[n] P) := by
  intro d hd
  apply le_trans _ (limited_exc h n d hd)
  change d.sum (fun x n => n • posW x) ≤ d.sum (fun x n => n • exc 0 x)
  apply Finset.sum_le_sum
  intro i _
  simp only [posW, exc, Nat.sub_zero, smul_eq_mul]
  exact Nat.mul_le_mul_left _ (by split <;> omega)

lemma high_order {u H : ℕ} (h : Limited (exc s) B P) (hh : B < 2*(H+1-s))
    (hi : H < u) (a : Fin k) : HasOrder H (pderiv (a,u) P) := by
  intro j hj
  obtain ⟨d, hd, hj⟩ := (mem_vars_iff_mem_support j).mp hj
  have h1 := h _ (derivativeSupport hd)
  rw [map_add, weight_single, one_smul, exc] at h1
  have h2 := weight_mem (f := exc s) hj
  dsimp [exc] at h1 h2
  omega

lemma pderiv_ne [CharZero K] {i : Idx k} (hi : i ∈ P.vars) : pderiv i P ≠ 0 := by
  obtain ⟨d, hd, hi⟩ := (mem_vars_iff_mem_support i).mp hi
  obtain ⟨e, rfl⟩ := extract_one hi
  have h : coeff e (pderiv i P) ≠ 0 := by
    rw [coeff_pderiv]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hd) (by exact_mod_cast Nat.succ_ne_zero (e i))
  intro h0
  exact h (by simp [h0])

variable [CharZero K]

lemma isolate_order {H L : ℕ} (hL : HasOrder L P)
    (hh : ∀ i : Idx k, H < i.2 → HasOrder H (pderiv i P)) :
    HasOrder H ((∑ i : ↥(Band k H L), pderiv i.val P * X i.val) - P) := by
  intro j hj
  by_contra! h
  have hn := pderiv_ne hj
  have eq (i : ↥(Band k H L)) :
      pderiv j (pderiv i.val P * X i.val) =
        if i.val = j then pderiv j P else 0 := by
    have hi : H < i.val.2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp i.property).2).1
    have hp : pderiv j (pderiv i.val P) = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hj => h.not_ge (hh i.val hi j hj))
    rw [pderiv_mul, hp, zero_mul, zero_add]
    split_ifs with hij
    · rw [hij, pderiv_X_self, mul_one]
    rw [pderiv_X_of_ne hij, mul_zero]
  apply hn
  rw [map_sub, map_sum]
  simp only [eq]
  by_cases hjL : j.2 ≤ L
  · let u : ↥(Band k H L) := ⟨j, Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_Ioc.mpr ⟨h, hjL⟩⟩⟩
    rw [Finset.sum_eq_single u]
    · simp [u]
    · intro i _ hi
      exact if_neg (fun e => hi (Subtype.ext e))
    · simp
  rw [pderiv_eq_zero_of_notMem_vars (show j ∉ P.vars from fun hj => hjL (hL j hj))]
  simp

omit [CharZero K] in
lemma limited_term (h : Limited f B P) (i : Idx k) : Limited f B (pderiv i P * X i) := by
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [support_X, Finset.mem_singleton] at hb
  exact hb.symm ▸ h _ (derivativeSupport ha)

omit [CharZero K] in
lemma limited_side (hw : Limited f B P) (W : Finset (Idx k)) :
    Limited f B ((∑ i : ↥W, pderiv i.val P * X i.val) - P) := by
  intro d hd
  rcases Finset.mem_union.mp (support_sub _ _ P hd) with h | h
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp
      (support_sum (s := Finset.univ) (f := fun i : ↥W => pderiv i.val P * X i.val) h)
    exact limited_term hw i.val d hi
  exact hw d h

lemma in_rows {z : Idx k → E} {H L A : ℕ} (hL : HasOrder L P) (ha : P.totalDegree ≤ A)
    (hw : Limited posW B P) (hh : ∀ i : Idx k, H < i.2 → HasOrder H (pderiv i P))
    (hz : aeval z P = 0) :
    (fun i : ↥(Band k H L) => grad z P i.val) ∈ Rows K z H A B (Band k H L) := by
  apply Submodule.subset_span
  constructor
  · intro i
    have hi := (Finset.mem_Ioc.mp (Finset.mem_product.mp i.property).2).1
    exact ⟨pderiv i.val P, hh _ hi, (totalDegree_pderiv _ P).trans ha, hw.dp _, rfl⟩
  let Q := (∑ i : ↥(Band k H L), pderiv i.val P * X i.val) - P
  refine ⟨Q, isolate_order hL hh, ?_, ?_, ?_⟩
  · apply (totalDegree_sub _ _).trans
    refine max_le (totalDegree_finsetSum_le ?_) ha
    intro i _
    by_cases h : pderiv i.val P = 0
    · simp [h]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; exact (totalDegree_pderiv_lt h).trans_le ha)
  · change Limited posW B Q
    exact limited_side hw _
  · simp [Q, hz, grad]

omit [CharZero K] in
lemma iter_zero {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    (h : aeval z P = 0) (n : ℕ) : aeval z (shift^[n] P) = 0 := by
  rw [aeval_iter_shift hz, h]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma rows_shift {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    {H L S A : ℕ} (hP : HasOrder S P) (hn : aeval z P = 0) (ha : P.totalDegree ≤ A)
    (n : ℕ) (hl : S + n ≤ L) (hh : n < 2*(H+1-S))
    (hw : Limited posW B (shift^[n] P)) :
    (fun i : ↥(Band k H L) => grad z (shift^[n] P) i.val) ∈ Rows K z H A B (Band k H L) :=
  in_rows (fun i hi => (hP.iter n i hi).trans hl)
    ((totalDegree_iter_shift _ _).trans ha) hw
    (fun i hi => high_order (limited_exc hP n) hh hi i.1) (iter_zero hz hn n)
end Elim
namespace Elim

open Module

variable {z : Idx k → E} {δ : Derivation K E E}
variable {r s t m n : ℕ} {F P : J k K}

def Heads (K : Type) [Field K] [Algebra K E] (z : Idx k → E) (s m : ℕ) :
    Submodule E (Fin k → E) :=
  Submodule.span E {v | ∃ P : J k K, ∃ d ≤ s, HasOrder d P ∧
    P.totalDegree ≤ m ∧ aeval z P = 0 ∧ v = lead z d P}

def Allowed (z : Idx k → E) (F : J k K) (s m t : ℕ) : Submodule E (Idx k → E) :=
  Submodule.span E {v | ∃ P : J k K, ∃ d n : ℕ, d+n ≤ t ∧ HasOrder d P ∧
    aeval z P = 0 ∧ ((d ≤ s ∧ P.totalDegree ≤ m) ∨ (d = 0 ∧ P = F)) ∧
    v = grad z (shift^[n] P)}

def Short (h : ℕ) (g : Idx k → E) : Prop := ∀ i : Idx k, h ≤ i.2 → g i = 0

def level (n : ℕ) (g : Idx k → E) (i : Fin k) : E := g (i,n)

lemma low_increase {s' m' : ℕ} (hs : s ≤ s') (hm : m ≤ m') :
    Heads K z s m ≤ Heads K z s' m' := by
  apply Submodule.span_mono
  rintro v ⟨P, d, hd, hp, hM, hv, rfl⟩
  exact ⟨P, d, hd.trans hs, hp, hM.trans hm, hv, rfl⟩

lemma allowed_increase {t' : ℕ} (ht : t ≤ t') :
    Allowed z F s m t ≤ Allowed z F s m t' := by
  apply Submodule.span_mono
  rintro v ⟨P, d, n, hd, hp, hv, hh, rfl⟩
  exact ⟨P, d, n, hd.trans ht, hp, hv, hh, rfl⟩

lemma lift_head (hz : Jets δ z) (hs : s ≤ n) (ht : n ≤ t) (F : J k K)
    {v : Fin k → E} (hv : v ∈ Heads K z s m) :
    ∃ g ∈ Allowed z F s m t, g ∈ Low (K := K) z t m ∧ Short (n+1) g ∧ level n g = v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨P, d, hd, hp, hM, h0, rfl⟩ := hv
    have hn : d + (n-d) = n := Nat.add_sub_of_le (hd.trans hs)
    have hp' : HasOrder n (shift^[n-d] P) := by simpa only [hn] using hp.iter (n-d)
    refine ⟨grad z (shift^[n-d] P), Submodule.subset_span ?_, Submodule.subset_span ?_, ?_, ?_⟩
    · exact ⟨P, d, n-d, hn.le.trans ht, hp, h0, Or.inl ⟨hd, hM⟩, rfl⟩
    · exact ⟨_, fun i hi => (hp' i hi).trans ht, (totalDegree_iter_shift _ _).trans hM,
        iter_zero hz h0 _, rfl⟩
    · exact fun i hi => hp'.grad_zero z i hi
    · change lead z n (shift^[n-d] P) = _
      simpa only [hn] using lead_iter_shift hz hp (n-d)
  | zero => exact ⟨0, zero_mem _, zero_mem _, fun _ _ => rfl, rfl⟩
  | add v w _ _ ih iv =>
    obtain ⟨a, ha, ha', han, rfl⟩ := ih
    obtain ⟨b, hb, hb', hbn, rfl⟩ := iv
    exact ⟨a+b, add_mem ha hb, add_mem ha' hb', fun i hi => by
      simp [han i hi, hbn i hi], rfl⟩
  | smul c v _ ih =>
    obtain ⟨a, ha, ha', han, rfl⟩ := ih
    exact ⟨c • a, Submodule.smul_mem _ _ ha, Submodule.smul_mem _ _ ha',
      fun i hi => by simp [han i hi], rfl⟩

def step (δ : Derivation K E E) (g : Idx k → E) (i : Idx k) : E :=
  δ (g i) + if i.2 = 0 then 0 else g (i.1, i.2 - 1)

lemma step_grad (hz : Jets δ z) (P : J k K) :
    step δ (grad z P) = grad z (shift P) := by
  funext i
  rcases i with ⟨i, _|l⟩
  · simp only [step, grad, pderiv_shift_zero, aeval_shift hz, if_true, add_zero]
  · simp only [step, grad, pderiv_shift_succ, aeval_shift hz, map_add, Nat.succ_ne_zero,
      if_false, Nat.succ_sub_one]

lemma step_smul (δ : Derivation K E E) (c : E) (g : Idx k → E) :
    step δ (c • g) = δ c • g + c • step δ g := by
  funext i
  simp only [step, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz]
  split <;> ring

lemma allowed_step (hz : Jets δ z) {g : Idx k → E} (hg : g ∈ Allowed z F s m t) :
    step δ g ∈ Allowed z F s m (t+1) := by
  induction hg using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨P, d, n, hd, hp, h0, hh, rfl⟩ := hv
    rw [step_grad hz, ← Function.iterate_succ_apply' (⇑shift) n P]
    exact Submodule.subset_span ⟨P, d, n+1, by omega, hp, h0, hh, rfl⟩
  | zero =>
    have h : step δ (0 : Idx k → E) = 0 := by ext; simp [step]
    rw [h]; exact zero_mem _
  | add v w _ _ ih iv =>
    have h : step δ (v+w) = step δ v + step δ w := by
      funext i
      simp only [step, Pi.add_apply, map_add]
      split <;> ring
    rw [h]
    exact add_mem ih iv
  | smul c v h ih =>
    rw [step_smul]
    exact add_mem (Submodule.smul_mem _ _ (allowed_increase (Nat.le_succ _) h))
      (Submodule.smul_mem _ _ ih)

variable {g : Idx k → E}

lemma Short.cut {v w : Idx k → E} (hv : Short (n+1) v) (hw : Short (n+1) w)
    (he : level n v = level n w) : Short n (v-w) := by
  rintro ⟨a,l⟩ hl
  change n ≤ l at hl
  rcases hl.eq_or_lt with rfl | h
  · exact sub_eq_zero.mpr (congrFun he a)
  simp only [Pi.sub_apply, hv (a,l) h, hw (a,l) h, sub_zero]

lemma reduce (hz : Jets δ z)
    (hno : ∀ j ≤ t, ∀ x ∈ Allowed z F s m t, Short (j+1) x → level j x ∈ Heads K z s m)
    (hn : n ≤ t+1) (hg : g ∈ Allowed z F s m t) (hs : Short n g) :
    ∃ w : Idx k → E, Short s w ∧ g - w ∈ Low (K := K) z t m := by
  induction n generalizing g with
  | zero =>
    exact ⟨g, fun i _ => hs i (Nat.zero_le _), by simp⟩
  | succ n ih =>
    by_cases hc : s ≤ n
    · obtain ⟨a, ha, hal, han, hae⟩ :=
        lift_head hz hc (by omega : n ≤ t) F (hno n (by omega) g hg hs)
      have hshort := hs.cut han hae.symm
      obtain ⟨w, hw, hw'⟩ := ih (by omega) (sub_mem hg ha) hshort
      refine ⟨w, hw, ?_⟩
      rw [show g - w = a + (g - a - w) by abel]
      exact add_mem hal hw'
    exact ⟨g, fun i hi => hs i (by omega), by simp⟩

def extendByZero (E : Type) [Field E] (k s : ℕ) :
    (Fin k × Fin s → E) →ₗ[E] (Idx k → E) where
  toFun w i := if h : i.2 < s then w (i.1, ⟨i.2,h⟩) else 0
  map_add' w v := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c w := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

lemma not_all_short {t s : ℕ} (ht : k*s ≤ t) (he : Extra z F t m)
    (hw : ∀ j : Fin (t+1), ∃ w : Idx k → E,
      Short s w ∧ grad z (shift^[j.val] F) - w ∈ Low (K := K) z t m) : False := by
  choose w hw1 hw2 using hw
  let v : Fin (t+1) → Fin k × Fin s → E := fun j i => w j (i.1, i.2.val)
  let f := (Low (K := K) z t m).mkQ.comp (extendByZero E k s)
  have hf : f ∘ v =
      fun j : Fin (t+1) => (Low (K := K) z t m).mkQ (grad z (shift^[j.val] F)) := by
    funext j
    have hv : extendByZero E k s (v j) = w j := by
      funext i
      simp only [extendByZero, LinearMap.coe_mk, AddHom.coe_mk, v]
      split_ifs with h
      · rfl
      exact (hw1 j i (le_of_not_gt h)).symm
    change (Low (K := K) z t m).mkQ (extendByZero E k s (v j)) = _
    rw [hv]
    exact ((Submodule.Quotient.eq _).mpr (hw2 j)).symm
  have hv : LinearIndependent E v := LinearIndependent.of_comp f (by rw [hf]; exact he)
  have hcard := hv.fintype_card_le_finrank
  rw [finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hcard
  omega

lemma extra_head (hz : Jets δ z) (ht : k*s ≤ t) (hF : HasOrder 0 F)
    (h0 : aeval z F = 0) (he : Extra z F t m) :
    ∃ j ≤ t, ∃ x ∈ Allowed z F s m t, Short (j+1) x ∧ level j x ∉ Heads K z s m := by
  by_contra! hno
  apply not_all_short ht he
  intro j
  have hj : 0+j.val ≤ t := by omega
  apply reduce hz hno (n := t+1) le_rfl
  · exact Submodule.subset_span ⟨F, 0, j.val, hj, hF, h0, Or.inr ⟨rfl, rfl⟩, rfl⟩
  intro i hi
  exact (hF.iter j.val).grad_zero z i (by omega)

lemma Short.step_up (hs : Short (n+1) g) (δ : Derivation K E E) :
    Short (n+1+1) (step δ g) ∧ level (n+1) (step δ g) = level n g := by
  constructor
  · intro i hi
    simp only [step, hs i (by omega), map_zero, zero_add, if_neg (by omega : i.2 ≠ 0)]
    exact hs _ (by dsimp; omega)
  · funext a
    simp [step, level, hs (a,n+1) (by simp)]

lemma propagate (hz : Jets δ z) (hg : g ∈ Allowed z F s m t)
    (hs : Short (n+1) g) {u L : ℕ} (hu : n ≤ u) (hL : t+u ≤ L) :
    ∃ x ∈ Allowed z F s m L, Short (u+1) x ∧ level u x = level n g := by
  induction u, hu using Nat.le_induction generalizing L with
  | base => exact ⟨g, allowed_increase (by omega) hg, hs, rfl⟩
  | succ u _ ih =>
    obtain ⟨x,hx,hx',hx''⟩ := ih (L := L-1) (by omega)
    have h := hx'.step_up δ
    exact ⟨step δ x, allowed_increase (by omega) (allowed_step hz hx), h.1, h.2.trans hx''⟩

variable {W : Finset (Idx k)} {a b p : ℕ}

def upto (R : Submodule E (↥W → E)) (n : ℕ) : Submodule E (↥W → E) where
  carrier := {x | x ∈ R ∧ ∀ i : ↥W, n < i.val.2 → x i = 0}
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨add_mem hx hy, fun i hi => by simp [hx' i hi, hy' i hi]⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨R.smul_mem c hx, fun i hi => by simp [hx' i hi]⟩

def readLevel (R : Submodule E (↥W → E)) (n : ℕ) : ↥(upto R n) →ₗ[E] (Fin k → E) where
  toFun w i := if h : (i,n) ∈ W then w.val ⟨(i,n),h⟩ else 0
  map_add' w v := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' c w := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

lemma upto_step (R : Submodule E (↥W → E)) (n : ℕ) :
    finrank E (readLevel R (n+1)).range + finrank E (upto R n) ≤
    finrank E (upto R (n+1)) := by
  have hincl : upto R n ≤ upto R (n+1) :=
    fun _ hx => ⟨hx.1, fun i hi => hx.2 i (by omega)⟩
  have hker (x : ↥(upto R n)) : Submodule.inclusion hincl x ∈ (readLevel R (n+1)).ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    simp only [readLevel, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with h
    · exact x.property.2 _ (show n < ((⟨(i,n+1),h⟩ : ↥W).val.2) by simp)
    rfl
  let inc := (Submodule.inclusion hincl).codRestrict _ hker
  have hinj : Function.Injective inc :=
    fun _ _ h => Submodule.inclusion_injective hincl (congrArg Subtype.val h)
  simpa only [LinearMap.finrank_range_add_finrank_ker] using
    (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hinj)
      (finrank E (readLevel R (n+1)).range))

lemma read_level_mem (R : Submodule E (↥(Band k a b) → E)) {x : Idx k → E}
    (hx : (fun i : ↥(Band k a b) => x i.val) ∈ R) (hh : Short (n+1) x)
    (ha : a < n) (hb : n ≤ b) : level n x ∈ (readLevel R n).range := by
  let v : ↥(upto R n) := ⟨_, hx, fun i hi => hh i.val hi⟩
  refine ⟨v, ?_⟩
  funext i
  have hi : (i,n) ∈ Band k a b :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Ioc.mpr ⟨ha,hb⟩⟩
  simp [readLevel, hi, v, level]

lemma count_rows (R : Submodule E (↥W → E)) {u : ℕ}
    (hr : ∀ n : ℕ, a < n → n ≤ b → p ≤ finrank E (readLevel R n).range)
    (he : ∀ n : ℕ, a < n → n ≤ b → n+u ≤ b → p < finrank E (readLevel R n).range) :
    p*(b-a) + (b-a-u) ≤ finrank E R := by
  have haux (n : ℕ) (hn : n ≤ b) : p*(n-a) + min (n-a) (b-a-u) ≤ finrank E (upto R n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases han : a < n+1
      · specialize ih (by omega)
        have hstep := upto_step R n
        have hm : p*(n+1-a) = p*(n-a) + p := by
          rw [show n+1-a=n-a+1 by omega, Nat.mul_add, Nat.mul_one]
        rw [hm]
        by_cases huu : n+1+u ≤ b
        · have := he _ han hn huu
          omega
        have := hr _ han hn
        omega
      simp [Nat.sub_eq_zero_of_le (le_of_not_gt han)]
  have hb := haux b le_rfl
  rw [min_eq_right (Nat.sub_le _ _)] at hb
  exact hb.trans (Submodule.finrank_mono (show upto R b ≤ R from fun _ hx => hx.1))

variable [CharZero K]

lemma low_bound (hz : Jets δ z) :
    finrank E (Heads K z s m) ≤ finrank E (Rows K z s m m (Band k s (s+1))) := by
  let R := Rows K z s m m (Band k s (s+1))
  have hle : Heads K z s m ≤ (readLevel R (s+1)).range := by
    apply Submodule.span_le.mpr
    rintro v ⟨P, d, hd, hp, hM, h0, rfl⟩
    let n := s+1-d
    have hn : d+n = s+1 := Nat.add_sub_of_le (by omega)
    have hP : HasOrder (s+1) (shift^[n] P) := by simpa only [hn] using hp.iter n
    have hpos := (weight_pos _).mono ((totalDegree_iter_shift P n).trans hM)
    have hr := rows_shift (H := s) (L := s+1) hz hp h0 hM n hn.le
      (by omega) hpos
    have hmem := read_level_mem (n := s+1) R (x := grad z (shift^[n] P)) hr
      (fun i hi => hP.grad_zero _ _ hi) (by omega) le_rfl
    have hl := lead_iter_shift hz hp n
    rw [hn] at hl
    rw [← hl]
    exact hmem
  exact (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le _).trans
      (Submodule.finrank_mono (show upto R (s+1) ≤ R from fun _ hx => hx.1)))

variable {H : ℕ}

lemma allowed_row (hz : Jets δ z) (hF : F.totalDegree ≤ r) (hs : s ≤ H)
    (hg : g ∈ Allowed z F s m (2*H)) :
    (fun i : ↥(Band k (H+s) (2*H)) => g i.val) ∈
      Rows K z (H+s) (r+m) (2*H+m) (Band k (H+s) (2*H)) := by
  induction hg using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨P, d, n, hd, hp, h0, hh, rfl⟩ := hv
    rcases hh with ⟨hd', hm⟩ | ⟨rfl,rfl⟩
    · exact rows_shift hz hp h0 (hm.trans (by omega)) n hd (by omega)
        ((weight_pos _).mono ((totalDegree_iter_shift _ _).trans (hm.trans (by omega))))
    exact rows_shift hz hp h0 (hF.trans (by omega)) n hd (by omega)
      ((limited_pos hp n).mono (by omega))
  | zero => exact zero_mem _
  | add _ _ _ _ ih iv => exact add_mem ih iv
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih

lemma high_bound (hz : Jets δ z) (hs : s+t+1 ≤ H) (ht : k*s ≤ t)
    (hF : HasOrder 0 F) (hf : F.totalDegree ≤ r) (h0 : aeval z F = 0)
    (he : Extra z F t m) :
    finrank E (Heads K z s m)*(2*H-(H+s)) + (2*H-(H+s)-t) ≤
    finrank E (Rows K z (H+s) (r+m) (2*H+m) (Band k (H+s) (2*H))) := by
  let R := Rows K z (H+s) (r+m) (2*H+m) (Band k (H+s) (2*H))
  have hle (n : ℕ) (ha : H+s < n) (hb : n ≤ 2*H) :
      Heads K z s m ≤ (readLevel R n).range := by
    intro v hv
    obtain ⟨a, ha', _, hs', hen⟩ := lift_head hz (by omega : s ≤ n) hb F hv
    rw [← hen]
    exact read_level_mem R (allowed_row hz hf (by omega) ha') hs' ha hb
  apply count_rows R (fun n ha hb => Submodule.finrank_mono (hle n ha hb))
  intro n ha hb hu
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (hle _ ha hb) ?_
  obtain ⟨j, hj, x, hx, hx', hnx⟩ := extra_head hz ht hF h0 he
  obtain ⟨y, hy, hy', hxy⟩ := propagate hz hx hx' (by omega : j ≤ n) (by omega : t+n ≤ 2*H)
  intro h
  apply hnx
  rw [← hxy]
  exact h (read_level_mem R (allowed_row hz hf (by omega) hy) hy' ha hb)

omit [CharZero K] in
lemma pivots (U : Finset (Fin k)) (W : Submodule E (Fin k → E))
    (hU : ∀ x ∈ W, ∀ i ∉ U, x i = 0) (hp : p ≤ U.card) (hr : finrank E W ≤ p) :
    ∃ V ⊆ U, V.card = U.card-p ∧ ∀ x ∈ W, (∀ i ∉ V, x i = 0) → x = 0 := by
  induction p generalizing U W with
  | zero =>
    have h : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact ⟨U, Finset.Subset.refl _, by simp, by simp [h]⟩
  | succ p ih =>
    by_cases hw : W = ⊥
    · obtain ⟨V, hv, h⟩ := Finset.exists_subset_card_eq (Nat.sub_le U.card (p+1))
      exact ⟨V, hv, h, by simp [hw]⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h; exact hx0 (funext h)
    have hii : i ∈ U := by_contra fun hi' => hi (hU x hx i hi')
    let V := W ⊓ LinearMap.ker (LinearMap.proj i)
    have hV : V < W := by
      refine lt_of_le_not_ge inf_le_left fun h => hi ?_
      exact LinearMap.mem_ker.mp (h hx).2
    have hu' : (U.erase i).card = U.card-1 := Finset.card_erase_of_mem hii
    have hs (y) (hy : y ∈ V) (j) (hj : j ∉ U.erase i) : y j = 0 := by
      by_cases he : j = i
      · subst j; exact LinearMap.mem_ker.mp hy.2
      exact hU y hy.1 j (fun hj' => hj (Finset.mem_erase.mpr ⟨he,hj'⟩))
    have hv := Submodule.finrank_lt_finrank_of_lt hV
    obtain ⟨B,hB,hcard,hb⟩ := ih (U.erase i) V hs (by omega) (by omega)
    refine ⟨B, hB.trans (Finset.erase_subset _ _), by omega, ?_⟩
    intro y hy h
    exact hb y ⟨hy, LinearMap.mem_ker.mpr (h i (fun hi' => Finset.notMem_erase _ _ (hB hi')))⟩ h

lemma new_head (U : Finset (Fin k))
    (hp : ∃ P : J k K, P ≠ 0 ∧ (∀ i ∈ P.vars, i.1 ∈ U) ∧
      HasOrder s P ∧ P.totalDegree ≤ m ∧ aeval z P = 0) :
    ∃ v ∈ Heads K z s m, v ≠ 0 ∧ ∀ i ∉ U, v i = 0 := by
  classical
  let Good (d : ℕ) := ∃ P : J k K, P ≠ 0 ∧ (∀ i ∈ P.vars, i.1 ∈ U) ∧
    HasOrder s P ∧ P.totalDegree ≤ d ∧ aeval z P = 0
  have h : ∃ d, Good d := ⟨m,hp⟩
  obtain ⟨P,hP,hU,hs,hdeg,h0⟩ := Nat.find_spec h
  have hne : P.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have he := vars_eq_empty_iff_eq_C.mp h
    apply hP
    rw [he] at h0 ⊢
    rw [aeval_C] at h0
    have hc : P.coeff 0 = 0 := (algebraMap K E).injective (h0.trans (map_zero _).symm)
    rw [hc, map_zero]
  let D := P.vars.image Prod.snd
  have hD : D.Nonempty := hne.image _
  obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp (D.max'_mem hD)
  have horder : HasOrder i.2 P := fun j hj => by
    rw [hi']; exact Finset.le_max' D _ (Finset.mem_image_of_mem _ hj)
  have hpm : P.totalDegree ≤ m := hdeg.trans (Nat.find_min' h (show Good m from hp))
  refine ⟨lead z i.2 P, Submodule.subset_span ⟨P,i.2,hs i hi,horder,hpm,h0,rfl⟩, ?_, ?_⟩
  · intro he
    have hder : pderiv i P ≠ 0 := pderiv_ne hi
    have hd : Good (pderiv i P).totalDegree :=
      ⟨_, hder, fun j hj => hU j (vars_pderiv _ _ hj), fun j hj => hs j (vars_pderiv _ _ hj),
        le_rfl, congrFun he i.1⟩
    exact (totalDegree_pderiv_lt hder).not_ge (hdeg.trans (Nat.find_min' h hd))
  intro j hj
  have hnot : (j,i.2) ∉ P.vars := fun hj' => hj (hU _ hj')
  rw [lead, grad, pderiv_eq_zero_of_notMem_vars hnot, map_zero]

omit [CharZero K] in
lemma small_rank (hz : Jets δ z) (hF : HasOrder 0 F) (h0 : aeval z F = 0)
    (ht : k*s ≤ t) (he : Extra z F t m) : finrank E (Heads K z s m) < k := by
  obtain ⟨j, _, g, _, _, h⟩ := extra_head hz ht hF h0 he
  have hl : Heads K z s m < ⊤ :=
    lt_of_le_not_ge le_top (fun hh => h (hh Submodule.mem_top))
  simpa [finrank_pi] using Submodule.finrank_lt_finrank_of_lt hl

lemma grow_ne (k : ℕ) : grow k ≠ 0 := by unfold grow; omega

lemma room {r m a n k : ℕ} (hc : 2*a+2 ≤ m) (hr : m ^ ((grow k)^n*2) ≤ r) :
    a * (m+1) < r := by
  have ht : 0 < grow k ^ n := Nat.pow_pos (Nat.pos_of_ne_zero (grow_ne k))
  have h2 : m^2 ≤ r := (Nat.pow_le_pow_right (by omega : 0 < m) (by omega : 2 ≤ (grow k)^n*2)).trans hr
  nlinarith

end Elim

open Elim

theorem exhaustAt (k : ℕ) (f : ℕ → ℕ) (p : ℕ) (hp : p ≤ k) (e s : ℕ) :
    ∃ C : ℕ, ∀ r M : ℕ, C ≤ M → r ≤ M ^ e → M ^ ((grow k)^(k-p) * 2) ≤ r →
    ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [CharZero K]
    (δ : Derivation K E E) (z : Idx k → E) (F : J k K),
    Jets δ z → HasOrder 0 F → F.totalDegree ≤ r → aeval z F = 0 →
    (∀ t M' : ℕ, f t * (M'+1) < r → Extra z F t M') →
    p ≤ Module.finrank E (Heads K z s M) → False := by
  induction hp using Nat.decreasingInduction generalizing s with
  | self =>
    refine ⟨2*f (k*s)+2, ?_⟩
    intro r M hc _ hr K E iK iE alg char δ z F hz hF _ h0 ex hdim
    exact (small_rank hz hF h0 le_rfl (ex _ _ (room hc hr))).not_ge hdim
  | of_succ p hp ih =>
    obtain ⟨H,N,hH,hgrow⟩ := expand p s (k*s) e hp
    obtain ⟨C,hC⟩ := ih (2*H)
    refine ⟨C+N+2*f (k*s)+2, ?_⟩
    intro r M hc htop hr K E iK iE alg char δ z F hz hF hf h0 ex hdim
    have hex := ex (k*s) M (room (by omega) hr)
    have hM := Nat.le_self_pow (grow_ne k) M
    have htop' := htop.trans (Nat.pow_le_pow_left hM e)
    have hr' : (M ^ grow k)^((grow k)^(k-(p+1))*2) ≤ r := by
      rw [← pow_mul, ← Nat.mul_assoc, ← pow_succ', show k-(p+1)+1=k-p by omega]
      exact hr
    apply hC r (M ^ grow k) (by omega) htop' hr' K E δ z F hz hF hf h0 ex
    have hle : Heads K z s M ≤ Heads K z (2*H) (M ^ grow k) :=
      low_increase (by omega) hM
    by_cases hdim' : p < Module.finrank E (Heads K z s M)
    · exact hdim'.trans_le (Submodule.finrank_mono hle)
    have heq := le_antisymm hdim (le_of_not_gt hdim')
    obtain ⟨U, _, hu, hfamily⟩ :=
      pivots Finset.univ (Heads K z s M) (by simp) (p := p) (by simpa using hp.le)
        heq.ge
    have hlu := hdim.trans (low_bound hz)
    have hhi := high_bound hz hH le_rfl hF hf h0 hex
    rw [← heq] at hhi
    obtain ⟨v,hv,hv0,hvu⟩ :=
      new_head U (hgrow r M (by omega) htop K E δ z U hz (by simpa using hu) hlu hhi)
    have hlt : Heads K z s M < Heads K z (2*H) (M ^ grow k) :=
      lt_of_le_not_ge hle fun h => hv0 (hfamily v (h hv) hvu)
    exact hdim.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)

theorem exhaust (k : ℕ) (hk : 0 < k) (f : ℕ → ℕ) (e : ℕ) :
    ∃ C : ℕ, ∀ r M : ℕ, C ≤ M → r ≤ M ^ e → M ^ ((grow k)^k * 2) ≤ r →
    ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [CharZero K]
    (δ : Derivation K E E) (z : Idx k → E) (F : J k K),
    Jets δ z → HasOrder 0 F → F.totalDegree ≤ r → aeval z F = 0 →
    (∀ t M' : ℕ, f t * (M'+1) < r → Extra z F t M') → False := by
  obtain ⟨C,hC⟩ := exhaustAt k f 0 hk.le e 0
  refine ⟨C, ?_⟩
  intro r M hc htop hr K E iK iE alg char δ z F hz hF hf h0 ex
  exact hC r M hc htop hr K E δ z F hz hF hf h0 ex (Nat.zero_le _)


namespace Ascend
open Finset
variable {r T N : ℕ}

private abbrev Box (k T : ℕ) := Fin k × Fin (T+1)
private def idx (i : Box k T) : Idx k := (i.1,i.2.val)

private theorem idx_injective : Function.Injective (@idx k T) := by
  intro i j h
  exact Prod.ext (congrArg (fun x : Idx k => x.1) h) (Fin.ext (congrArg (fun x : Idx k => x.2) h))

private def proj (T : ℕ) : (Idx k → E) →ₗ[E] (Box k T → E) where
  toFun g i := g (idx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def dot (v : Box k T → E) : (Box k T → E) →ₗ[E] E where
  toFun g := ∑ i, g i * v i
  map_add' g h := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c g := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

private def gradB (T : ℕ) (z : Idx k → E) (P : J k K) := proj T (grad z P)

private def velocity (T : ℕ) (z : Idx k → E) (D : E → E) (i : Box k T) := D (z (idx i))

private theorem gradB_apply (z : Idx k → E) (P : J k K) (i : Box k T) :
    gradB T z P i = aeval z (pderiv (idx i) P) := rfl

private theorem dot_apply (v g : Box k T → E) :
    dot v g = ∑ i, g i * v i := rfl

-- Subtract the variation of the jet coordinates. This leaves the action on coefficients.
private def change (T : ℕ) (z : Idx k → E) (D : E → E)
    (hd : ∀ x y, D (x+y) = D x + D y) : J k K →+ E where
  toFun P := D (aeval z P) - dot (velocity T z D) (gradB T z P)
  map_zero' := by
    have h0 : D 0 = 0 := by simpa using (hd 0 0).symm
    simp [dot_apply, gradB_apply, h0]
  map_add' P Q := by
    simp only [map_add, hd, dot_apply, gradB_apply, add_mul, sum_add_distrib]
    ring

private theorem change_apply (z : Idx k → E) (D : E → E)
    (hd : ∀ x y, D (x+y) = D x + D y) (P : J k K) :
    change T z D hd P = D (aeval z P) - dot (velocity T z D) (gradB T z P) := rfl

private theorem change_mul (z : Idx k → E) {D : E → E}
    (hd : ∀ x y, D (x+y) = D x + D y) (hm : ∀ x y, D (x*y) = D x * y + x * D y)
    (P Q : J k K) :
    change T z D hd (P*Q) =
      change T z D hd P * aeval z Q + aeval z P * change T z D hd Q := by
  have eg : gradB T z (P*Q) = aeval z P • gradB T z Q + aeval z Q • gradB T z P := by
    funext i
    simp only [gradB_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      Pi.add_apply, Pi.smul_apply]
  simp only [change_apply, map_mul, hm, eg, map_add, map_smul, smul_eq_mul]
  ring

private theorem change_C (z : Idx k → E) (D : E → E)
    (hd : ∀ x y, D (x+y) = D x + D y) (a : K) :
    change T z D hd (C a) = D (algebraMap K E a) := by
  simp [change_apply, dot_apply, gradB_apply]

private theorem change_X (z : Idx k → E) (D : E → E)
    (hd : ∀ x y, D (x+y) = D x + D y) (i : Idx k) (hi : i.2 ≤ T) :
    change T z D hd (X i : J k K) = 0 := by
  let a : Box k T := (i.1, ⟨i.2, by omega⟩)
  have ea : idx a = i := rfl
  rw [change_apply, aeval_X, dot_apply, sum_eq_single a]
  · rw [gradB_apply, ea, pderiv_X_self, map_one, one_mul]
    exact sub_self _
  · intro b _ hba
    have hbi : i ≠ idx b := fun h => hba (idx_injective (h.symm.trans ea.symm))
    rw [gradB_apply, pderiv_X_of_ne hbi, map_zero, zero_mul]
  · simp

private theorem change_one (z : Idx k → E) {D : E → E}
    (hd : ∀ x y, D (x+y) = D x + D y) (hm : ∀ x y, D (x*y) = D x * y + x * D y) :
    change T z D hd (1 : J k K) = 0 := by
  have h := change_mul (T:=T) z hd hm (1 : J k K) 1
  simpa using h.symm

private theorem change_prod (z : Idx k → E) {D : E → E}
    (hd : ∀ x y, D (x+y) = D x + D y) (hm : ∀ x y, D (x*y) = D x * y + x * D y)
    {ι : Type} (s : Finset ι) (p : ι → J k K)
    (hp : ∀ i ∈ s, change T z D hd (p i) = 0) :
    change T z D hd (∏ i ∈ s, p i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, change_one z hd hm]
  | insert a s ha ih =>
    rw [prod_insert ha, change_mul z hd hm, hp _ (mem_insert_self _ _),
      ih (fun i hi => hp i (mem_insert_of_mem hi)), zero_mul, mul_zero, add_zero]

private theorem change_pow (z : Idx k → E) {D : E → E}
    (hd : ∀ x y, D (x+y) = D x + D y) (hm : ∀ x y, D (x*y) = D x * y + x * D y)
    (P : J k K) (hp : change T z D hd P = 0) (n : ℕ) :
    change T z D hd (P^n) = 0 := by
  induction n with
  | zero => rw [pow_zero, change_one z hd hm]
  | succ n ih => rw [pow_succ, change_mul z hd hm, ih, hp, zero_mul, mul_zero, add_zero]

-- Each affected monomial retains its exponent, so the total degree cannot grow.
private theorem change_small (z : Idx k → E) {D : E → E}
    (hd : ∀ x y, D (x+y) = D x + D y) (hm : ∀ x y, D (x*y) = D x * y + x * D y)
    (hc : ∀ x : K, ∃ y : K, D (algebraMap K E x) = algebraMap K E y)
    (P : J k K) (hp : HasOrder T P) :
    ∃ Q : J k K, Q.totalDegree ≤ P.totalDegree ∧ change T z D hd P = aeval z Q := by
  choose c h using hc
  refine ⟨∑ d ∈ P.support, monomial d (c (coeff d P)), totalDegree_finsetSum_le ?_, ?_⟩
  · intro d hd
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
  · conv_lhs => rw [P.as_sum, map_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d hd'
    rw [monomial_eq, monomial_eq, change_mul z hd hm, change_C, h, map_mul, aeval_C]
    have hzero : change T z D hd (d.prod fun i n => (X i : J k K)^n) = 0 := by
      apply change_prod z hd hm
      intro i hi
      apply change_pow z hd hm
      exact change_X z D hd i (hp i ((mem_vars_iff_mem_support i).mpr ⟨d, hd', hi⟩))
    rw [hzero, mul_zero, add_zero, aeval_C]

private theorem iter_add (P Q : J k K) (n : ℕ) :
    shift^[n] (P+Q) = shift^[n] P + shift^[n] Q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem iter_sum {ι : Type} (s : Finset ι) (P : ι → J k K) (n : ℕ) :
    shift^[n] (∑ i ∈ s, P i) = ∑ i ∈ s, shift^[n] (P i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private theorem iter_C_mul (a : K) (P : J k K) (n : ℕ) :
    shift^[n] (C a * P) = C a * shift^[n] P := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih, Derivation.leibniz]


private theorem change_iter_mul (z : Idx k → E) {D : E → E}
    (hd : ∀ x y, D (x+y) = D x + D y) (hm : ∀ x y, D (x*y) = D x * y + x * D y)
    (n : ℕ) (P Q : J k K)
    (hp : ∀ l ≤ n, change T z D hd (shift^[l] P) = 0)
    (hq : ∀ l ≤ n, change T z D hd (shift^[l] Q) = 0) :
    change T z D hd (shift^[n] (P*Q)) = 0 := by
  induction n generalizing P Q with
  | zero =>
    rw [Function.iterate_zero_apply, change_mul z hd hm]
    rw [show change T z D hd P = 0 from hp 0 le_rfl,
      show change T z D hd Q = 0 from hq 0 le_rfl, zero_mul, mul_zero, add_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      iter_add, map_add]
    have aux (P : J k K) (hp : ∀ l ≤ n+1, change T z D hd (shift^[l] P) = 0) :
        ∀ l ≤ n, change T z D hd (shift^[l] (shift P)) = 0 := by
      intro l hl
      rw [← Function.iterate_succ_apply]
      exact hp _ (by omega)
    rw [ih _ _ (fun l hl => hp l (by omega)) (aux Q hq),
        ih _ _ (fun l hl => hq l (by omega)) (aux P hp), add_zero]

private theorem change_iter_X_pow (z : Idx k → E) {D : E → E}
    (hd : ∀ x y, D (x+y) = D x + D y) (hm : ∀ x y, D (x*y) = D x * y + x * D y)
    (i : Fin k) (m n : ℕ) (hn : n ≤ T) :
    change T z D hd (shift^[n] ((X (i,0) : J k K)^m)) = 0 := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero]
    cases n with
    | zero => exact change_one z hd hm
    | succ n =>
      have it (n : ℕ) : shift^[n] (0 : J k K) = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
      rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero, it, map_zero]
  | succ m ih =>
    rw [pow_succ]
    apply change_iter_mul z hd hm _ _ _ (fun l hl => ih l (hl.trans hn))
    intro l hl
    have it (l : ℕ) : shift^[l] (X (i,0) : J k K) = X (i,l) := by
      induction l with
      | zero => rfl
      | succ l ih => rw [Function.iterate_succ_apply', ih, shift_X]
    rw [it]
    exact change_X z D hd _ (hl.trans hn)


private def outer (a : Fin (r+1) → K) (i : Fin k) : J k K :=
  ∑ j, C (a j) * X (i,0)^j.val

private def system (a : Fin (r+1) → K) (c : Fin k → K) : J k K :=
  ∑ i, C (c i) * outer a i

private theorem system_degree (a : Fin (r+1) → K) (c : Fin k → K) :
    (system a c).totalDegree ≤ r := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add, totalDegree_X_pow]
  omega

private theorem system_order (a : Fin (r+1) → K) (c : Fin k → K) :
    HasOrder 0 (system a c) := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (vars_sum_subset _ _ hx)
  obtain hi | hi := mem_union.mp (vars_mul _ _ hi)
  · simp at hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (vars_sum_subset _ _ hi)
  obtain hj | hj := mem_union.mp (vars_mul _ _ hj)
  · simp at hj
  have h := vars_pow _ _ hj
  rw [vars_X, mem_singleton] at h
  rw [h]

private theorem system_eval (z : Idx k → E) (a : Fin (r+1) → K) (c : Fin k → K) :
    aeval z (system a c) =
      ∑ j, algebraMap K E (a j) * ∑ i, algebraMap K E (c i) * z (i,0)^j.val := by
  simp only [system,outer,map_sum,map_mul,aeval_C,map_pow,aeval_X,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

private theorem change_outer {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    {a : Fin (r+1) → K} {D : Fin (r+1) → E → E} (hD : Param a D)
    (i : Fin k) (j : Fin (r+1)) (l : Fin (T+1)) :
    change T z (D j) (hD.1 j) (shift^[l.val] (outer a i)) =
      δ^[l.val] (z (i,0)^j.val) := by
  simp only [outer, iter_sum, map_sum, iter_C_mul]
  rw [sum_eq_single j]
  · rw [change_mul z _ (hD.2.1 j), change_C, hD.2.2.2,
      change_iter_X_pow z _ (hD.2.1 j) _ _ _ (by omega), aeval_iter_shift hz]
    simp
  · intro m _ hm
    rw [change_mul z _ (hD.2.1 j), change_C, hD.2.2.2,
      if_neg hm.symm, change_iter_X_pow z _ (hD.2.1 j) _ _ _ (by omega)]
    ring
  · simp

private theorem change_system {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    {a : Fin (r+1) → K} {D : Fin (r+1) → E → E} (hD : Param a D)
    (c : Fin k → K) (j : Fin (r+1)) (l : Fin (T+1)) :
    change T z (D j) (hD.1 j) (shift^[l.val] (system a c)) =
      (∑ i, D j (algebraMap K E (c i)) * aeval z (shift^[l.val] (outer a i))) +
      ∑ i, algebraMap K E (c i) * δ^[l.val] (z (i,0)^j.val) := by
  simp only [system, iter_sum, map_sum, iter_C_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [change_mul z _ (hD.2.1 j), change_C, change_outer hz hD i j l, aeval_C]


-- Restrict all gradients to a finite box, then use at most k(T+1) original rows.
private theorem restrict_low {m : ℕ} {z : Idx k → E} {g : Idx k → E}
    (hg : g ∈ Low (K:=K) z T m) :
    ∃ n ≤ k*(T+1), ∃ (P : Fin n → J k K) (μ : Fin n → E),
      (∀ i, HasOrder T (P i)) ∧ (∀ i, (P i).totalDegree ≤ m) ∧
      (∀ i, aeval z (P i) = 0) ∧ ∑ i, μ i • gradB T z (P i) = proj T g := by
  classical
  let S : Set (Idx k → E) :=
    {v | ∃ P : J k K, HasOrder T P ∧ P.totalDegree ≤ m ∧ aeval z P = 0 ∧ v = grad z P}
  let U := proj (k:=k) (E:=E) T '' S
  let n := Module.finrank E (Submodule.span E U)
  obtain ⟨f,hf,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq E U
  have hn : n ≤ k*(T+1) := by
    simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Box]
      using (Submodule.span E U).finrank_le
  have hmem : proj T g ∈ Submodule.span E (Set.range f) := by
    rw [hspan, show U = proj T '' S from rfl, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hg
  obtain ⟨μ,hμ⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hmem
  have h (i : Fin n) : ∃ P : J k K, HasOrder T P ∧ P.totalDegree ≤ m ∧
      aeval z P = 0 ∧ gradB T z P = f i := by
    obtain ⟨v,⟨P,hp,hd,he,rfl⟩,eq⟩ := hf i
    exact ⟨P,hp,hd,he,eq⟩
  choose P ho hd he hP using h
  refine ⟨n,hn,P,μ,ho,hd,he,?_⟩
  simpa only [hP] using hμ

private theorem reduce_relation {m : ℕ} {z : Idx k → E} {F : J k K}
    {w : Fin (T+1) → E}
    (hw : ∑ l, w l • (Low (K:=K) z T m).mkQ (grad z (shift^[l.val] F)) = 0) :
    ∃ n ≤ k*(T+1), ∃ (P : Fin n → J k K) (μ : Fin n → E),
      (∀ i, HasOrder T (P i)) ∧ (∀ i, (P i).totalDegree ≤ m) ∧
      (∀ i, aeval z (P i) = 0) ∧
      ∑ i, μ i • gradB T z (P i) = ∑ l, w l • gradB T z (shift^[l.val] F) := by
  have h : (∑ l, w l • grad z (shift^[l.val] F)) ∈ Low (K:=K) z T m := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    simpa only [map_sum,map_smul] using hw
  simpa only [map_sum, map_smul, gradB] using restrict_low h


private theorem change_relation {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    {F : J k K} (hF : aeval z F = 0)
    {w : Fin (T+1) → E} {P : Fin N → J k K} {μ : Fin N → E}
    (he : ∀ i, aeval z (P i) = 0)
    (hrel : ∑ i, μ i • gradB T z (P i) = ∑ l, w l • gradB T z (shift^[l.val] F))
    {D : E → E} (hd : ∀ x y, D (x+y) = D x + D y) :
    ∑ i, μ i * change T z D hd (P i) =
      ∑ l, w l * change T z D hd (shift^[l.val] F) := by
  have h0 : D 0 = 0 := by simpa using (hd 0 0).symm
  have h := congrArg (dot (velocity T z D)) hrel
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simp only [change_apply, he, h0, aeval_iter_shift hz, hF,
    Function.iterate_fixed (map_zero δ), zero_sub, mul_neg, sum_neg_distrib, h]

private def factor (a : Fin (r+1) → K) (z : Idx k → E) (w : Fin (T+1) → E) (i : Fin k) :=
  -(∑ l, w l * aeval z (shift^[l.val] (outer a i)))

-- The velocity terms cancel after applying the parameter derivative.
private theorem moment_relation {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    {a : Fin (r+1) → K} {D : Fin (r+1) → E → E} (hD : Param a D)
    {c : Fin k → K} (hF : aeval z (system a c) = 0)
    {w : Fin (T+1) → E} {P : Fin N → J k K} {μ : Fin N → E}
    (he : ∀ i, aeval z (P i) = 0)
    (hrel : ∑ i, μ i • gradB T z (P i) = ∑ l, w l • gradB T z (shift^[l.val] (system a c)))
    (j : Fin (r+1)) :
    (∑ l, w l * ∑ i, algebraMap K E (c i) * δ^[l.val] (z (i,0)^j.val)) =
      (∑ i, μ i * change T z (D j) (hD.1 j) (P i)) +
      ∑ i, factor a z w i * D j (algebraMap K E (c i)) := by
  rw [change_relation hz hF he hrel]
  simp only [change_system hz hD c j, mul_add, sum_add_distrib]
  have aux : (∑ i, factor a z w i * D j (algebraMap K E (c i))) =
      -(∑ l, w l * ∑ i, D j (algebraMap K E (c i)) * aeval z (shift^[l.val] (outer a i))) := by
    simp only [factor,neg_mul,sum_neg_distrib,sum_mul,mul_sum]
    rw [sum_comm]
    apply congrArg Neg.neg
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro i _
    ring
  rw [aux]
  ring


-- One threshold works for every possible rank n of the auxiliary system.
private def threshold (k T : ℕ) : ℕ :=
  ∑ n ∈ range (k*(T+1)+1), (JetGap.gap k T (n+k)).choose

private theorem extra {δ : Derivation K E E} {z : Idx k → E} (hz : Jets δ z)
    {a : Fin (r+1) → K} {D : Fin (r+1) → E → E} (hD : Param a D)
    {c : Fin k → K} (hF : aeval z (system a c) = 0)
    (hp : Peaks k r K E δ z c)
    (T m : ℕ) (hr : threshold k T * (m+1) < r) :
    Extra z (system a c) T m := by
  classical
  rw [Extra, Fintype.linearIndependent_iff]
  intro w hw
  obtain ⟨n,hn,P,μ,ho,hd,he,hrel⟩ := reduce_relation (z:=z) (F:=system a c) (m:=m) hw
  have ht : (JetGap.gap k T (n+k)).choose ≤ threshold k T := by
    exact Finset.single_le_sum (f:=fun n => (JetGap.gap k T (n+k)).choose)
      (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hn))
  have hch (j : Fin (r+1)) (i : Fin n) :
      ∃ Q : J k K, Q.totalDegree ≤ (P i).totalDegree ∧
      change T z (D j) (hD.1 j) (P i) = aeval z Q := by
    exact change_small z (hD.1 j) (hD.2.1 j) (hD.2.2.1 j) (P i) (ho i)
  choose Q hQ eQ using hch
  have hconst (j : Fin (r+1)) (i : Fin k) :
      ∃ y : K, D j (algebraMap K E (c i)) = algebraMap K E y := hD.2.2.1 j _
  choose y hy using hconst
  let R := Fin.append μ (factor a z w)
  let b (j : Fin (r+1)) := Fin.append (Q j) (fun i => (C (y j i) : J k K))
  apply hp T (n+k) _ (JetGap.gap k T (n+k)).choose_spec m
    ((Nat.mul_le_mul_right _ ht).trans_lt hr) w R b
  · intro j i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp only [b,Fin.append_left]
      exact (hQ j a).trans (hd a)
    · intro a
      simp [b]
  · intro j
    conv_rhs => rw [Fin.sum_univ_add]
    rw [moment_relation hz hD hF he hrel j]
    simp only [b,R,Fin.append_left,Fin.append_right,aeval_C,eQ,hy]


private theorem select_scale {C d r : ℕ} (hd : d ≠ 0) (hr : (C+2)^d ≤ r) :
    ∃ M : ℕ, C ≤ M ∧ r ≤ M^(2*d) ∧ M^d ≤ r := by
  let P := fun m : ℕ => m^d ≤ r
  let M := Nat.findGreatest P r
  have hc := (Nat.le_self_pow hd _).trans hr
  have hM : C+2 ≤ M := Nat.le_findGreatest (P:=P) hc hr
  have ht : r < (M+1)^d := by
    by_contra! h
    have h' : M+1 ≤ M := Nat.le_findGreatest (P:=P) ((Nat.le_self_pow hd _).trans h) h
    omega
  refine ⟨M,by omega,?_,Nat.findGreatest_spec (P:=P) hc hr⟩
  rw [pow_mul]
  apply ht.le.trans
  exact Nat.pow_le_pow_left (by nlinarith) _

end Ascend

/-- The gap lemma and jet elimination rule out a generic relation. -/
theorem jet_forbidden (k : ℕ) (hk : 0 < k) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → Forbidden k r := by
  let d := (grow k)^k * 2
  have hd : d ≠ 0 := by unfold d grow; positivity
  obtain ⟨C,hC⟩ := exhaust k hk (Ascend.threshold k) (2*d)
  refine ⟨(C+2)^d, ?_⟩
  intro r hr K E _ _ _ _ δ z a c D hz hD hp h
  have he : aeval z (Ascend.system a c) = 0 :=
    (Ascend.system_eval z a c).trans h
  obtain ⟨M,hm,hlo,hhi⟩ := Ascend.select_scale hd hr
  exact hC r M hm hlo hhi K E δ z _ hz (Ascend.system_order a c)
    (Ascend.system_degree a c) he (Ascend.extra hz hD he hp)



/- Pinaki suggested restricting the inputs to a generic line in the comments to
MathOverflow 499945. Here we use the line through the origin and a single point
avoiding finitely many polynomial zero sets. -/
namespace Restriction

variable {d : ℕ}

private def along (x : Fin d → ℝ) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval fun i => Polynomial.C (x i) * Polynomial.X

private theorem on_line (x : Fin d → ℝ) (t : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    (along x P).eval t = MvPolynomial.eval (fun i => x i * t) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [along, Polynomial.algebraMap_eq]
  | add _ _ h g => rw [map_add, Polynomial.eval_add, h, g, map_add]
  | mul_X p i h =>
    rw [map_mul, Polynomial.eval_mul, h, map_mul, MvPolynomial.eval_X]
    simp [along]

theorem choose_line (p : Fin k → MvPolynomial (Fin d) ℝ) (hi : Function.Injective p)
    (hn : ∀ i, (p i).totalDegree ≠ 0) :
    ∃ φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial ℝ,
      Function.Injective (fun i => (φ (p i)).eval 1) ∧
      ∀ i, (φ (p i)).eval 1 ≠ (φ (p i)).eval 0 := by
  let B i := p i - MvPolynomial.C (MvPolynomial.eval (0 : Fin d → ℝ) (p i))
  let G i j := p i - p j
  let A := ∏ i, B i * ∏ j ∈ Finset.univ.erase i, G i j
  have ha : A ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply mul_ne_zero
    · intro h
      exact hn i ((congrArg MvPolynomial.totalDegree (sub_eq_zero.mp h)).trans
        (MvPolynomial.totalDegree_C _))
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (hi.ne (Finset.mem_erase.mp hj).1.symm)
  obtain ⟨x,hx⟩ : ∃ x, MvPolynomial.eval x A ≠ 0 := by
    by_contra! h
    exact ha (MvPolynomial.funext (by intro x; simp [h x]))
  unfold A at hx
  rw [map_prod] at hx
  have hv (i : Fin k) := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _)
  simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, B, G, map_sub,
    eval_C, ne_eq, sub_eq_zero] at hv
  refine ⟨along x, ?_, ?_⟩
  · intro i j hij
    by_contra h
    exact (hv i).2 j (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩)
      (by simpa [on_line] using hij)
  intro i
  simpa [on_line, Pi.zero_def] using (hv i).1

end Restriction

/-- One nonempty Zariski open set works in every number of variables, for every
sufficiently large outer degree and without any bound on the inner degrees. -/
theorem multivariate_large (k : ℕ) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
    h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
      ∀ d : ℕ, ∀ p : Fin k → MvPolynomial (Fin d) ℝ,
        Function.Injective p → (∀ i, (p i).totalDegree ≠ 0) →
        LinearIndependent ℝ fun i => Polynomial.aeval (p i)
          (∑ j : Fin (r + 1), Polynomial.C (a j) * Polynomial.X ^ (j : ℕ)) := by
  obtain ⟨r₀,H⟩ := generic_large jet_forbidden k
  refine ⟨r₀, ?_⟩
  intro r hr
  obtain ⟨h, hne, hh⟩ := H r hr
  refine ⟨h, hne, ?_⟩
  intro a ha hl d p hi hn
  obtain ⟨φ,hφ,gφ⟩ := Restriction.choose_line p hi hn
  apply LinearIndependent.of_comp φ.toLinearMap
  simpa only [Function.comp_def, AlgHom.coe_toLinearMap, ← Polynomial.aeval_algHom_apply] using
    hh a ha hl (fun i => φ (p i)) hφ gφ

end Jet
end

theorem OMA.solution : type_of% @OMA.S_mo_499945.main := by
  intro k d _ _
  obtain ⟨r₀, H⟩ := Jet.multivariate_large k
  obtain ⟨h,hne,hh⟩ := H (r₀+1) (Nat.le_succ _)
  exact ⟨r₀+1, Nat.succ_pos _, h, hne, fun a ha hl => hh a ha hl d⟩
