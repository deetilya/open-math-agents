/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Aryan-Poonacha (upstream commit 45de99970fdca85120a64d7070a87bc3d562dadb).
Proof from @Halldon (PR #260699, commit 45b0913420a55447429e89ff6bf38de332fa2550).
Source: https://github.com/lefttosolve2/open-math-agents/blob/45b0913420a55447429e89ff6bf38de332fa2550/proofs/mo-515645.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_515645
import Mathlib

/-!
# Sperner's property for ordered partitions

Source: https://mathoverflow.net/questions/515645
Proof prepared with Codex under @Halldon.

For n labeled elements and k blocks let K=n-k. Work with the K omitted
cuts among the n-1 possible cut positions. We give a normalized flow for
3(n-1) ≥ 10K−6. The key new comparison at a largest potential drop uses
the common part of two rates and pairs the residuals. Averaging one
column of a shifted flow then rules out a zero entry. A slight sharpening
of Rossi's low-rank estimate covers the remaining pairs of levels.

References and credits:
* Giovanni Rossi, Hall's condition between adjacent levels of the face
  lattice of the permutohedron, arXiv:2611.34537, sections 3 and 5.
* qingzhumengxiao-math and qingzhumengxiao, Normalized matching on a
  linear range of levels of the permutohedron, iis:2612.00721, for the
  omitted-cut potential method.
* The counting, Hall lift and unimodality arguments in the last section
  adapt @wispiANt's merged reduction mo-515645.R1, PR #43653. The
  potential and the estimates used here do not require either of its
  capped-flow hypotheses.

For context, a December 4 candidate on The Colony described a separate
approach with finite certificates through n=198 and an analytic tail.
The proof here is independent and uniform in n.
https://thecolony.cc/proving-ground/goals/ordered-partitions/problems/all_orders
-/
open Finset
namespace Fubini
abbrev Cuts := Finset ℕ
def U (n : ℕ) : Cuts := Ico 1 n
def ends (n : ℕ) (S : Cuts) : Cuts := Icc 1 n \ S
def dl (S : Cuts) (i : ℕ) := i - ((range i) \ S).sup id
def dr (n : ℕ) (S : Cuts) (i : ℕ) :=
  (insert n (Ioc i n \ S)).min' (by simp) - i
def W (n : ℕ) (S : Cuts) : ℚ :=
  (n.factorial : ℚ) / ∏ i ∈ ends n S, ((dl S i).factorial : ℚ)
def rate (n : ℕ) (A : Cuts) (i : ℕ) : ℚ :=
  2 / (((dl A i + dr n A i).choose (dl A i)) : ℚ)
def delta (n : ℕ) (T : Cuts) (x : ℕ) : ℚ :=
  ∑ i ∈ U n \ T, (rate n (T.erase x) i - rate n T i)
def UpFlow (n k : ℕ) : Prop :=
  ∃ F : Cuts → ℕ → ℚ,
    (∀ T ⊆ U n, T.card = n - k → ∀ x ∈ T, 0 ≤ F T x) ∧
    (∀ T ⊆ U n, T.card = n - k → W n T ≤ ∑ x ∈ T, F T x) ∧
    (∀ A ⊆ U n, A.card + 1 = n - k → (∑ i ∈ U n \ A, F (insert i A) i) ≤ W n A)
def DownFlow (n k : ℕ) : Prop :=
  ∃ F : Cuts → ℕ → ℚ,
    (∀ T ⊆ U n, T.card = n - k → ∀ x ∈ T, 0 ≤ F T x) ∧
    (∀ T ⊆ U n, T.card = n - k → (∑ x ∈ T, F T x) ≤ W n T) ∧
    (∀ A ⊆ U n, A.card + 1 = n - k → W n A ≤ ∑ i ∈ U n \ A, F (insert i A) i)
end Fubini

open Finset
namespace Fubini
namespace CutLocal

def left (T : Cuts) (x : ℕ) := (range x \ T).sup id
def right (n : ℕ) (T : Cuts) (x : ℕ) :=
  (insert n (Ioc x n \ T)).min' (by simp)

theorem left_lt {T : Cuts} {x : ℕ} (hx : 0 < x) : left T x < x := by
  have h : left T x ≤ x - 1 := by
    refine Finset.sup_le ?_
    intro y hy
    have h := mem_range.mp (mem_sdiff.mp hy).1
    exact (show y ≤ x-1 by omega)
  omega

theorem le_left {T : Cuts} {i x : ℕ} (hix : i < x) (hi : i ∉ T) : i ≤ left T x :=
  Finset.le_sup (f := id) (mem_sdiff.mpr ⟨mem_range.mpr hix, hi⟩)

theorem left_out {n : ℕ} {T : Cuts} {x : ℕ} (ht : T ⊆ U n) (hx : 0 < x) :
    left T x ∉ T := by
  have hn : (range x \ T).Nonempty := by
    refine ⟨0, mem_sdiff.mpr ⟨mem_range.mpr hx, ?_⟩⟩
    intro h
    exact Nat.not_succ_le_zero _ (mem_Ico.mp (ht h)).1
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup _ hn id
  unfold left
  rw [he]
  exact (mem_sdiff.mp hi).2

theorem right_spec {n x : ℕ} {T : Cuts} (hx : x < n) :
    x < right n T x ∧ right n T x ≤ n ∧ (right n T x = n ∨ right n T x ∉ T) := by
  have hm : right n T x ∈ insert n (Ioc x n \ T) := Finset.min'_mem _ _
  rcases mem_insert.mp hm with he | h
  · exact ⟨by omega, by omega, Or.inl he⟩
  obtain ⟨h,ho⟩ := mem_sdiff.mp h
  exact ⟨(mem_Ioc.mp h).1, (mem_Ioc.mp h).2, Or.inr ho⟩

theorem right_out {n x : ℕ} {T : Cuts} (ht : T ⊆ U n) (hx : x < n) :
    right n T x ∉ T := by
  intro h
  have := (mem_Ico.mp (ht h)).2
  exact (right_spec (T:=T) hx).2.2.elim (by omega) (· h)

theorem right_le {n x i : ℕ} {T : Cuts} (hxi : x < i) (hin : i ≤ n) (hi : i ∉ T) :
    right n T x ≤ i :=
  Finset.min'_le _ i (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hxi,hin⟩,hi⟩))

theorem left_eq {T : Cuts} {x : ℕ} (hx : 0 < x) :
    x - dl T x = left T x := by
  have := left_lt (T:=T) hx
  change x - (x - left T x) = left T x
  omega

theorem right_eq {T : Cuts} {n x : ℕ} (hx : x < n) :
    x + dr n T x = right n T x := by
  have := (right_spec (T:=T) hx).1
  change x + (right n T x - x) = right n T x
  omega

end CutLocal
open CutLocal

theorem dl_pos {T : Cuts} {x : ℕ} (hx : 0 < x) : 0 < dl T x :=
  Nat.sub_pos_of_lt (left_lt hx)

theorem dr_pos {n x : ℕ} {T : Cuts} (hx : x < n) : 0 < dr n T x :=
  Nat.sub_pos_of_lt (right_spec hx).1

theorem next_mem {n : ℕ} {T : Cuts} {x : ℕ} (ht : T ⊆ U n) (hx : x ∈ T) :
    x + dr n T x ∈ ends n T := by
  have hn := (mem_Ico.mp (ht hx)).2
  rw [right_eq hn]
  obtain ⟨hm,hb,_⟩ := right_spec (T:=T) hn
  exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hb⟩, right_out ht hn⟩

theorem prev_mem {n : ℕ} {T : Cuts} {x : ℕ} (ht : T ⊆ U n) (hx : x ∈ T)
    (hp : 0 < x - dl T x) : x - dl T x ∈ ends n T := by
  obtain ⟨hx₀,hxn⟩ := mem_Ico.mp (ht hx)
  rw [left_eq hx₀] at hp ⊢
  have := left_lt (T:=T) hx₀
  exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hp,by omega⟩, left_out ht hx₀⟩

namespace CutLocal

theorem left_erase_self (T : Cuts) (x : ℕ) :
    left (T.erase x) x = left T x := by
  unfold left
  congr 1
  ext i
  simp only [mem_sdiff,mem_range,mem_erase]
  by_cases h : i = x <;> simp [h]

theorem right_erase_self (n : ℕ) (T : Cuts) (x : ℕ) :
    right n (T.erase x) x = right n T x := by
  have he : Ioc x n \ T.erase x = Ioc x n \ T := by
    ext i
    simp only [mem_sdiff,mem_Ioc,mem_erase]
    by_cases h : i = x <;> simp [h]
  unfold right
  simp only [he]

theorem left_right {n x : ℕ} {T : Cuts} (ht : T ⊆ U n) (hx : x ∈ T) :
    left T (right n T x) = left T x := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (ht hx)
  obtain ⟨h₃,h₄,_⟩ := right_spec (T:=T) h₂
  refine le_antisymm ?_ (le_left ((left_lt h₁).trans h₃) (left_out ht h₁))
  refine Finset.sup_le ?_
  intro i hi
  obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp hi
  have hi₃ := mem_range.mp hi₁
  have hi₄ : i ≠ x := fun e => hi₂ (e.symm ▸ hx)
  by_cases h : i < x
  · exact le_left h hi₂
  · exact False.elim (hi₃.not_ge (right_le (by omega) (by omega) hi₂))

theorem right_left {n x : ℕ} {T : Cuts} (ht : T ⊆ U n) (hx : x ∈ T) :
    right n T (left T x) = right n T x := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (ht hx)
  have hl := left_lt (T:=T) h₁
  obtain ⟨h₃,h₄,_⟩ := right_spec (T:=T) h₂
  refine le_antisymm (right_le (hl.trans h₃) h₄ (right_out ht h₂)) ?_
  refine Finset.le_min' _ _ _ ?_
  intro i hi
  rcases mem_insert.mp hi with hi | hi
  · exact hi.symm ▸ h₄
  obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp hi
  obtain ⟨hi₃,hi₄⟩ := mem_Ioc.mp hi₁
  have hi₅ : i ≠ x := fun e => hi₂ (e.symm ▸ hx)
  apply right_le _ hi₄ hi₂
  exact lt_of_le_of_ne (le_of_not_gt (fun h => hi₃.not_ge (le_left h hi₂))) hi₅.symm

end CutLocal

theorem erase_dl_dr {n x : ℕ} {T : Cuts} (_hx : x < n) :
    dl (T.erase x) x = dl T x ∧ dr n (T.erase x) x = dr n T x := by
  exact ⟨congrArg (x - ·) (left_erase_self T x), congrArg (· - x) (right_erase_self n T x)⟩

theorem dl_next {n : ℕ} {T : Cuts} {x : ℕ} (ht : T ⊆ U n) (hx : x ∈ T) :
    dl T (x + dr n T x) = dl T x + dr n T x := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (ht hx)
  rw [right_eq h₂]
  change right n T x - left T (right n T x) = (x - left T x) + (right n T x - x)
  rw [left_right ht hx]
  have := left_lt (T:=T) h₁
  have := (right_spec (T:=T) h₂).1
  omega

theorem dr_prev {n : ℕ} {T : Cuts} {x : ℕ} (ht : T ⊆ U n) (hx : x ∈ T) :
    dr n T (x - dl T x) = dl T x + dr n T x := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (ht hx)
  rw [left_eq h₁]
  change right n T (left T x) - left T x = (x - left T x) + (right n T x - x)
  rw [right_left ht hx]
  have := left_lt (T:=T) h₁
  have := (right_spec (T:=T) h₂).1
  omega

namespace CutLocal

theorem dl_erase_next {n x : ℕ} {T : Cuts} (ht : T ⊆ U n) (hx : x ∈ T) :
    dl (T.erase x) (x + dr n T x) = dr n T x := by
  have hxn := (mem_Ico.mp (ht hx)).2
  obtain ⟨h₁,h₂,_⟩ := right_spec (T:=T) hxn
  have he : left (T.erase x) (right n T x) = x := by
    refine le_antisymm (Finset.sup_le ?_) (le_left h₁ (notMem_erase _ _))
    intro i hi
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    have hi' := mem_range.mp hi
    change i ≤ x
    by_contra! h
    have hnot : i ∉ T := fun hm => ho (mem_erase.mpr ⟨h.ne',hm⟩)
    exact hi'.not_ge (right_le h (by omega) hnot)
  rw [right_eq hxn]
  exact congrArg (right n T x - ·) he

theorem dr_erase_prev {n x : ℕ} {T : Cuts} (ht : T ⊆ U n) (hx : x ∈ T) :
    dr n (T.erase x) (x - dl T x) = dl T x := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (ht hx)
  have hl := left_lt (T:=T) h₁
  have he : right n (T.erase x) (left T x) = x := by
    refine le_antisymm (right_le hl h₂.le (notMem_erase _ _)) (Finset.le_min' _ _ _ ?_)
    intro i hi
    rcases mem_insert.mp hi with hi | hi
    · omega
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    have hi' := (mem_Ioc.mp hi).1
    by_contra! h
    have hnot : i ∉ T := fun hm => ho (mem_erase.mpr ⟨h.ne,hm⟩)
    exact hi'.not_ge (le_left h hnot)
  rw [left_eq h₁]
  exact congrArg (· - left T x) he

theorem dl_erase_ne {n x i : ℕ} {T : Cuts} (ht : T ⊆ U n) (hx : x ∈ T)
    (hi : i ∈ ends n T) (hne : i ≠ x + dr n T x) :
    dl (T.erase x) i = dl T i := by
  have hxn := (mem_Ico.mp (ht hx)).2
  rw [right_eq hxn] at hne
  have he : left (T.erase x) i = left T i := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      obtain ⟨hj,ho⟩ := mem_sdiff.mp hj
      have hj' := mem_range.mp hj
      change j ≤ left T i
      by_cases h : j = x
      · subst j
        have hr := right_le hj' (mem_Icc.mp (mem_sdiff.mp hi).1).2 (mem_sdiff.mp hi).2
        exact (right_spec (T:=T) hxn).1.le.trans (le_left (lt_of_le_of_ne hr hne.symm)
          (right_out ht hxn))
      · exact le_left hj' (fun hm => ho (mem_erase.mpr ⟨h,hm⟩))
    · apply Finset.sup_le
      intro j hj
      obtain ⟨hj,ho⟩ := mem_sdiff.mp hj
      exact le_left (mem_range.mp hj) (fun hm => ho (mem_erase.mp hm).2)
  exact congrArg (i - ·) he

theorem dr_erase_ne {n x i : ℕ} {T : Cuts} (ht : T ⊆ U n) (hx : x ∈ T)
    (hi : i ∈ ends n T) (hne : i ≠ x - dl T x) :
    dr n (T.erase x) i = dr n T i := by
  have h₁ := (mem_Ico.mp (ht hx)).1
  rw [left_eq h₁] at hne
  have hin := (mem_Icc.mp (mem_sdiff.mp hi).1).2
  have he : right n (T.erase x) i = right n T i := by
    apply le_antisymm
    · refine Finset.le_min' _ _ _ ?_
      intro j hj
      apply Finset.min'_le
      rcases mem_insert.mp hj with hj | hj
      · exact mem_insert.mpr (.inl hj)
      obtain ⟨hj,ho⟩ := mem_sdiff.mp hj
      exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨hj, fun h => ho (mem_erase.mp h).2⟩))
    · refine Finset.le_min' _ _ _ ?_
      intro j hj
      rcases mem_insert.mp hj with hj | hj
      · exact Finset.min'_le _ _ (mem_insert.mpr (.inl hj))
      obtain ⟨hj,ho⟩ := mem_sdiff.mp hj
      obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
      by_cases h : j = x
      · subst j
        have hl := le_left hj₁ (mem_sdiff.mp hi).2
        exact (right_le (lt_of_le_of_ne hl hne) ((left_lt h₁).le.trans hj₂)
          (left_out ht h₁)).trans (left_lt h₁).le
      · exact right_le hj₁ hj₂ (fun hm => ho (mem_erase.mpr ⟨h,hm⟩))
  exact congrArg (· - i) he

end CutLocal

/-- Restoring an interior cut replaces one factorial by those of its
two pieces, and so multiplies the weight by the corresponding binomial. -/
theorem weight_step {n : ℕ} {T : Cuts} {x : ℕ} (ht : T ⊆ U n) (hx : x ∈ T) :
    W n (T.erase x) * rate n (T.erase x) x = 2 * W n T := by
  obtain ⟨hx₀,hxn⟩ := mem_Ico.mp (ht hx)
  obtain ⟨hl,hr⟩ := erase_dl_dr (T:=T) hxn
  have hs : ends n (T.erase x) = insert x (ends n T) := by
    ext i
    simp only [ends, mem_sdiff, mem_erase, mem_insert, mem_Icc]
    by_cases h : i = x
    · subst i; simp [hx₀,hxn.le]
    · simp [h]
  have hn : x ∉ ends n T := fun hm => (mem_sdiff.mp hm).2 hx
  have hy := next_mem ht hx
  have he :
      (∏ i ∈ (ends n T).erase (x+dr n T x), ((dl (T.erase x) i).factorial : ℚ)) =
      (∏ i ∈ (ends n T).erase (x+dr n T x), ((dl T i).factorial : ℚ)) := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    rw [dl_erase_ne ht hx hm hne]
  have hc :
      (((dl T x + dr n T x).choose (dl T x)) : ℚ) *
        ((dl T x).factorial : ℚ) * ((dr n T x).factorial : ℚ) =
        ((dl T x + dr n T x).factorial : ℚ) := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (dl T x) (dr n T x)
  have hd :
      (∏ i ∈ ends n T, ((dl T i).factorial : ℚ)) =
      (∏ i ∈ ends n (T.erase x), ((dl (T.erase x) i).factorial : ℚ)) *
        (((dl T x + dr n T x).choose (dl T x)) : ℚ) := by
    rw [hs, Finset.prod_insert hn, hl,
      ← Finset.prod_erase_mul _ (fun i => ((dl T i).factorial : ℚ)) hy,
      ← Finset.prod_erase_mul _ (fun i => ((dl (T.erase x) i).factorial : ℚ)) hy,
      he, dl_next ht hx, dl_erase_next ht hx, ← hc]
    ring
  unfold W rate
  rw [hl, hr, hd, div_mul_div_comm]
  ring

namespace CutLocal

/-- The rate at a cut with adjacent block lengths a and b. -/
def R (a b : ℕ) : ℚ := 2 / (((a+b).choose a) : ℚ)

theorem R_symm (a b : ℕ) : R a b = R b a := by
  unfold R
  rw [Nat.choose_symm_add, Nat.add_comm]

theorem R_pos (a b : ℕ) : 0 < R a b := by
  unfold R
  have h : 0 < (a+b).choose a := Nat.choose_pos (by omega)
  positivity

theorem R_anti (c : ℕ) {a b : ℕ} (h : a ≤ b) : R c b ≤ R c a := by
  unfold R
  refine div_le_div_of_nonneg_left (by norm_num) ?_ ?_
  · exact_mod_cast Nat.choose_pos (show c ≤ c+a by omega)
  · exact_mod_cast Nat.choose_le_choose c (show c+a ≤ c+b by omega)

theorem R_one (a : ℕ) : R 1 a = 2/((a:ℚ)+1) := by
  simp [R, add_comm]

theorem R_succ (c a : ℕ) :
    R (c+1) a = R c a * ((c:ℚ)+1) / ((c:ℚ)+a+1) := by
  have h := Nat.choose_mul_succ_eq (c+a) a
  rw [show c+a+1-a = c+1 by omega] at h
  have h' : (((c+a).choose a) : ℚ) * ((c:ℚ)+a+1) =
      (((c+a+1).choose a) : ℚ) * ((c:ℚ)+1) := by exact_mod_cast h
  have ha : 0 < (((c+a).choose a) : ℚ) := by
    exact_mod_cast Nat.choose_pos (show a ≤ c+a by omega)
  have hb : 0 < (((c+a+1).choose a) : ℚ) := by
    exact_mod_cast Nat.choose_pos (show a ≤ c+a+1 by omega)
  unfold R
  rw [Nat.choose_symm_add, Nat.choose_symm_add (a:=c) (b:=a),
    show c+1+a = c+a+1 by omega]
  field_simp
  linarith

theorem R_succ' (c a : ℕ) :
    R c (a+1) = R c a * ((a:ℚ)+1) / ((c:ℚ)+a+1) := by
  rw [R_symm, R_succ, R_symm, add_comm (a:ℚ) c]

/-- The marginal drop on increasing the first size decreases as the
other size grows. After clearing denominators this is c*a ≥ 1. -/
theorem R_mixed {c a : ℕ} (hc : 0 < c) (ha : 0 < a) :
    R c (a+1) - R (c+1) (a+1) ≤ R c a - R (c+1) a := by
  have ha' : (1:ℚ) ≤ a := by exact_mod_cast ha
  have hc' : (1:ℚ) ≤ c := by exact_mod_cast hc
  have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hc' ha')
    (R_pos c a).le
  rw [R_succ c (a+1), R_succ' c a, R_succ c a, Nat.cast_add, Nat.cast_one]
  field_simp
  linarith only [h]

theorem R_mixed_many {c a : ℕ} (hc : 0 < c) (ha : 0 < a) (b : ℕ) :
    R c (a+b) - R (c+1) (a+b) ≤ R c a - R (c+1) a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc]
    exact (R_mixed hc (show 0 < a+b by omega)).trans ih

theorem drop_bound {c a : ℕ} (hc : 0 < c) (ha : 0 < a) (b : ℕ) :
    R c a - R c (a+b) ≤ R 1 a - R 1 (a+b) := by
  induction c, hc using Nat.le_induction with
  | base => exact le_rfl
  | succ c hc ih => linarith only [ih, R_mixed_many hc ha b]

theorem R_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    R a b ≤ 2 / ((a:ℚ)+b) := by
  have h : a+b ≤ (a+b).choose a := by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [← add_assoc, Nat.choose_succ_left _ _ ha]
      have h := Nat.choose_pos (show a-1 ≤ a+b by omega)
      omega
  unfold R
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h)

end CutLocal

namespace CutLocal

def cap (a b : ℕ) : ℚ := R 1 a - R 1 (a+b)

theorem cap_nonneg (a b : ℕ) : 0 ≤ cap a b :=
  sub_nonneg.mpr (R_anti _ (by omega))

/-- At fixed total length the sum of the two bounds is greatest if one
piece has size 1, since (a+1)(b+1) ≥ 2(a+b). -/
theorem cap_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cap a b + cap b a ≤ 1 + 2 / ((a:ℚ)+b) - 4 / ((a:ℚ)+b+1) := by
  have ha' : (1:ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have h : (2:ℚ)/(a+1) + 2/(b+1) ≤ 1 + 2 / ((a:ℚ)+b) := by
    have hprod := mul_nonneg (show 0 ≤ (a:ℚ)+b+2 by positivity)
      (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'))
    field_simp
    linarith only [hprod]
  unfold cap
  simp only [R_one, Nat.cast_add, add_comm (b:ℚ) a]
  rw [show (4:ℚ) / ((a:ℚ)+b+1) = 2 * (2 / ((a:ℚ)+b+1)) by ring]
  linarith only [h]

theorem scalar_bounds {s r d : ℚ} (hs : 2 ≤ s) (hr : r ≤ 2/s)
    (hd : d ≤ 1 + 2/s - 4/(s+1)) :
    d ≤ 1 ∧ 9*r + 24*d ≤ 25 ∧ 3*(r+d) ≤ 5 := by
  have hs' : 0 < s := by linarith
  have h₁ : 1 + 2/s - 4/(s+1) ≤ 1 := by
    field_simp
    linarith
  have h₂ : 9*(2/s) + 24*(1+2/s-4/(s+1)) ≤ 25 := by
    have h := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s+33 by positivity)
    field_simp
    linarith only [h]
  have h₃ : 3*(2/s + (1+2/s-4/(s+1))) ≤ 5 := by
    have h := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s+3 by positivity)
    field_simp
    linarith only [h]
  exact ⟨hd.trans h₁, by linarith only [h₂,hr,hd], by linarith only [h₃,hr,hd]⟩

theorem single_bound (S : Cuts) (j : ℕ) {c : ℚ} (hc : 0 ≤ c) :
    (∑ i ∈ S, if i = j then c else 0) ≤ c := by
  rw [Finset.sum_ite_eq' _ _ (fun _ => c)]
  split
  · exact le_rfl
  · exact hc

/-- Only the two adjacent cut positions can change rate. -/
theorem pointwise_drop {n : ℕ} {T : Cuts} {x : ℕ} (ht : T ⊆ U n) (hx : x ∈ T)
    {i : ℕ} (hi : i ∈ U n \ T) :
    0 ≤ rate n (T.erase x) i - rate n T i ∧
    rate n (T.erase x) i - rate n T i ≤
      (if i = x - dl T x then cap (dl T x) (dr n T x) else 0) +
      (if i = x + dr n T x then cap (dr n T x) (dl T x) else 0) := by
  obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp (ht hx)
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp (mem_sdiff.mp hi).1
  have hi' : i ∈ ends n T :=
    mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hi₁,hi₂.le⟩,(mem_sdiff.mp hi).2⟩
  have ha := dl_pos (T:=T) hx₁
  have hb := dr_pos (T:=T) hx₂
  change 0 ≤ R (dl (T.erase x) i) (dr n (T.erase x) i) - R (dl T i) (dr n T i) ∧
    R (dl (T.erase x) i) (dr n (T.erase x) i) - R (dl T i) (dr n T i) ≤ _
  by_cases hl : i = x - dl T x
  · have hr : i ≠ x + dr n T x := by omega
    rw [if_pos hl, if_neg hr, add_zero, dl_erase_ne ht hx hi' hr, hl,
      dr_erase_prev ht hx, dr_prev ht hx]
    subst i
    exact ⟨sub_nonneg.mpr (R_anti _ (by omega)), drop_bound (dl_pos hi₁) ha _⟩
  rw [if_neg hl, zero_add, dr_erase_ne ht hx hi' hl]
  by_cases hr : i = x + dr n T x
  · rw [if_pos hr, hr, dl_erase_next ht hx, dl_next ht hx]
    subst i
    rw [R_symm (dr n T x), R_symm (dl T x + dr n T x), add_comm (dl T x) (dr n T x)]
    exact ⟨sub_nonneg.mpr (R_anti _ (by omega)), drop_bound (dr_pos hi₂) hb _⟩
  rw [if_neg hr, dl_erase_ne ht hx hi' hr, sub_self]
  exact ⟨le_rfl,le_rfl⟩

end CutLocal

theorem local_drop {n : ℕ} {T : Cuts} {x : ℕ} (ht : T ⊆ U n) (hx : x ∈ T) :
    (∀ i ∈ U n \ T, rate n T i ≤ rate n (T.erase x) i) ∧
    delta n T x ≤ 1 ∧
    9 * rate n (T.erase x) x + 24 * delta n T x ≤ 25 ∧
    3 * (rate n (T.erase x) x + delta n T x) ≤ 5 := by
  obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp (ht hx)
  have ha := dl_pos (T:=T) hx₁
  have hb := dr_pos (T:=T) hx₂
  refine ⟨fun i hi => sub_nonneg.mp (pointwise_drop ht hx hi).1, ?_⟩
  have hsum : delta n T x ≤ cap (dl T x) (dr n T x) + cap (dr n T x) (dl T x) := by
    unfold delta
    refine le_trans (Finset.sum_le_sum (fun i hi => (pointwise_drop ht hx hi).2)) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (single_bound _ _ (cap_nonneg _ _)) (single_bound _ _ (cap_nonneg _ _))
  have hs : (2:ℚ) ≤ (dl T x:ℚ)+dr n T x := by
    exact_mod_cast (show 2 ≤ dl T x + dr n T x by omega)
  have hr : rate n (T.erase x) x ≤ 2/((dl T x:ℚ)+dr n T x) := by
    obtain ⟨hl,hr⟩ := erase_dl_dr (T:=T) hx₂
    unfold rate
    rw [hl,hr]
    exact R_bound ha hb
  exact scalar_bounds hs hr (hsum.trans (cap_sum ha hb))

end Fubini

open Finset
namespace Fubini

/-! The coarse-to-fine flow of Rossi (arXiv:2611.34537, Section 3),
with the increase in the normalizing sum at a merge retained. -/
namespace RossiLow

noncomputable section

private def w (s : ℕ) : ℚ := if s ≤ 2 then 11 else if s = 3 then 12 else 14
private def eps (s : ℕ) : ℚ := (↑(s - 1) : ℚ) * (14 - w s)

private lemma w_lower (s : ℕ) : 11 ≤ w s := by
  unfold w
  split_ifs <;> norm_num

private lemma w_upper (s : ℕ) : w s ≤ 14 := by
  unfold w
  split_ifs <;> norm_num

private lemma w_mono : Monotone w := by
  intro a b hab
  unfold w
  split_ifs <;> norm_num <;> omega

private lemma eps_bounds (s : ℕ) : 0 ≤ eps s ∧ eps s ≤ 4 := by
  by_cases hs : s ≤ 3
  · interval_cases s <;> norm_num [eps, w]
  · have hs2 : ¬s ≤ 2 := by omega
    have hs3 : s ≠ 3 := by omega
    norm_num [eps, w, hs2, hs3]

private lemma eps_zero {s : ℕ} (hs : 3 < s) : eps s = 0 := by
  have h2 : ¬s ≤ 2 := by omega
  have h3 : s ≠ 3 := by omega
  simp [eps, w, h2, h3]

private lemma choose_lower {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x+y ≤ (x+y).choose x := by
  induction y, hy using Nat.le_induction with
  | base => rw [Nat.choose_succ_self_right]
  | succ y _ ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    rw [← Nat.add_assoc, Nat.choose_succ_succ']
    have hc := Nat.choose_pos (show a ≤ a+1+y by omega)
    simp only [Nat.succ_eq_add_one] at ih ⊢
    omega

private lemma pair {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    w (x+y) * (2 / ((x+y).choose x : ℚ)) ≤ 11 - eps x - eps y := by
  by_cases h : x ≤ 3 ∧ y ≤ 3
  · obtain ⟨h1,h2⟩ := h
    interval_cases x <;> interval_cases y <;> norm_num [w,eps,Nat.choose]
  · have hs : 5 ≤ x+y := by omega
    have hc : (5 : ℚ) ≤ ((x+y).choose x : ℚ) := by exact_mod_cast hs.trans (choose_lower hx hy)
    have he : eps x + eps y ≤ 4 := by
      rcases not_and_or.mp h with h | h
      · rw [eps_zero (by omega : 3 < x), zero_add]; exact (eps_bounds y).2
      · rw [eps_zero (by omega : 3 < y), add_zero]; exact (eps_bounds x).2
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0 : ℚ) < ((x+y).choose x : ℚ))]
    have hm := mul_le_mul_of_nonneg_right (by linarith : (7 : ℚ) ≤ 11 - eps x - eps y)
      (by linarith : (0 : ℚ) ≤ ((x+y).choose x : ℚ))
    linarith [w_upper (x+y)]

private def wt (n : ℕ) (A : Cuts) (i : ℕ) := w (dl A i + dr n A i)

private def total (n : ℕ) (A : Cuts) : ℚ := ∑ i ∈ A, wt n A i

private lemma wt_eq {n : ℕ} {A : Cuts} {i : ℕ} (hi : i < n) (hiA : i ∉ A) :
    wt n (insert i A) i = wt n A i := by
  obtain ⟨hl,hr⟩ := erase_dl_dr (T := insert i A) hi
  rw [erase_insert hiA] at hl hr
  unfold wt
  rw [hl,hr]

private lemma wt_mono {n : ℕ} {A B : Cuts} (hab : A ⊆ B) (i : ℕ) : wt n A i ≤ wt n B i := by
  apply w_mono
  apply Nat.add_le_add
  · unfold dl
    exact Nat.sub_le_sub_left (sup_mono (sdiff_subset_sdiff (Subset.refl _) hab)) i
  · unfold dr
    apply Nat.sub_le_sub_right
    apply min'_le
    exact insert_subset_insert n (sdiff_subset_sdiff (Subset.refl _) hab)
      (min'_mem _ _)

private lemma total_nonneg (n : ℕ) (A : Cuts) : 0 ≤ total n A :=
  sum_nonneg fun i _ => (show (0 : ℚ) ≤ 11 by norm_num).trans (w_lower _)

private lemma total_insert (n i : ℕ) (A : Cuts) (hi : i ∉ A) :
    total n A + 11 ≤ total n (insert i A) := by
  unfold total
  rw [sum_insert hi, add_comm]
  exact add_le_add (w_lower _) (sum_le_sum fun j _ => wt_mono (subset_insert i A) j)

private lemma total_pos {A : Cuts} (n : ℕ) (ha : A.Nonempty) : 0 < total n A := by
  obtain ⟨i,h⟩ := ha
  have h1 := total_insert n i (A.erase i) (notMem_erase _ _)
  rw [insert_erase h] at h1
  linarith [total_nonneg n (A.erase i)]

private lemma total_identity (n : ℕ) (A : Cuts) :
    (∑ i ∈ A, (14 - wt n A i)) = 14 * A.card - total n A := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm]
  rfl

private lemma charge {n : ℕ} {A : Cuts} {g L : ℕ → ℕ} {e : ℕ}
    (hm : ∀ i ∈ A, g i ∈ insert e (U n \ A)) (he : e ∉ U n \ A)
    (hl : ∀ i ∈ A, L (g i) = dl A i + dr n A i)
    (hc : ∀ j, (A.filter (fun i => g i = j)).card ≤ L j - 1) :
    14 * A.card - total n A ≤ 4 + ∑ j ∈ U n \ A, eps (L j) := by
  rw [← total_identity, ← sum_fiberwise_of_maps_to hm (fun i => 14 - wt n A i)]
  calc
    _ ≤ ∑ j ∈ insert e (U n \ A), eps (L j) := by
      apply sum_le_sum
      intro j _
      have hnon : 0 ≤ 14 - w (L j) := sub_nonneg.mpr (w_upper _)
      calc
        _ = ∑ _i ∈ A.filter (fun i => g i = j), (14 - w (L j)) := by
          refine sum_congr rfl fun i hi => ?_
          obtain ⟨hia,rfl⟩ := mem_filter.mp hi
          rw [hl i hia]
          rfl
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, eps]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc j)) hnon
    _ ≤ _ := by
      rw [sum_insert he]
      exact add_le_add_left (eps_bounds _).2 _

private lemma charge_right {n : ℕ} {A : Cuts} (ha : A ⊆ U n) :
    14 * A.card - total n A ≤ 4 + ∑ j ∈ U n \ A, eps (dl A j) := by
  apply charge (g := fun i => i + dr n A i) (e := n)
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (next_mem ha hi)
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp h1
    rcases hhi.eq_or_lt with heq|hlt
    · exact mem_insert.mpr (Or.inl heq)
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hlo,hlt⟩,h2⟩)
  · simp [U]
  · exact fun i hi => dl_next ha hi
  · intro j
    have hs : A.filter (fun i => i + dr n A i = j) ⊆ Ioo (j-dl A j) j := by
      intro i hi
      obtain ⟨hia,rfl⟩ := mem_filter.mp hi
      obtain ⟨hil,hir⟩ := mem_Ico.mp (ha hia)
      have hl := dl_pos (T := A) hil
      have hr := dr_pos (T := A) hir
      rw [mem_Ioo, dl_next ha hia]
      omega
    have hc := card_le_card hs
    rw [Nat.card_Ioo] at hc
    omega

private lemma charge_left {n : ℕ} {A : Cuts} (ha : A ⊆ U n) :
    14 * A.card - total n A ≤ 4 + ∑ j ∈ U n \ A, eps (dr n A j) := by
  apply charge (g := fun i => i - dl A i) (e := 0)
  · intro i hi
    by_cases h0 : i - dl A i = 0
    · exact mem_insert.mpr (Or.inl h0)
    · have hn := (mem_Ico.mp (ha hi)).2
      have hne := (mem_sdiff.mp (prev_mem ha hi (by omega))).2
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hne⟩)
  · simp [U]
  · exact fun i hi => dr_prev ha hi
  · intro j
    have hs : A.filter (fun i => i - dl A i = j) ⊆ Ioo j (j + dr n A j) := by
      intro i hi
      obtain ⟨hia,rfl⟩ := mem_filter.mp hi
      obtain ⟨hil,hir⟩ := mem_Ico.mp (ha hia)
      have hl := dl_pos (T := A) hil
      have hr := dr_pos (T := A) hir
      rw [mem_Ioo, dr_prev ha hia]
      omega
    have hc := card_le_card hs
    rw [Nat.card_Ioo] at hc
    omega

private lemma cost_bound {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (h : 11*k+14 ≤ 28*(n-k)) {A : Cuts} (ha : A ⊆ U n) (hcard : A.card + 1 = n-k) :
    (∑ i ∈ U n \ A, wt n A i * rate n A i) ≤ 2 * (total n A + 11) := by
  have hsize : (U n \ A).card = k := by
    rw [card_sdiff_of_subset ha, U, Nat.card_Ico]
    omega
  have hr : 11 * (k : ℚ) + 14 ≤ 28 * (A.card + 1 : ℚ) := by
    rw [← hcard] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ i ∈ U n \ A, (11 - eps (dl A i) - eps (dr n A i)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_sdiff.mp hi).1
      exact pair (dl_pos hl) (dr_pos hr)
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize]
      linarith only [hr, charge_left ha, charge_right ha]

private def grant (n : ℕ) (T : Cuts) (i : ℕ) : ℚ :=
  W n T * wt n T i / total n T

private lemma W_nonneg' (n : ℕ) (T : Cuts) : 0 ≤ W n T := by
  unfold W
  positivity

private lemma grant_nonneg (n : ℕ) (T : Cuts) (i : ℕ) : 0 ≤ grant n T i := by
  have hw : 0 ≤ wt n T i := (show (0 : ℚ) ≤ 11 by norm_num).trans (w_lower _)
  exact div_nonneg (mul_nonneg (W_nonneg' _ _) hw) (total_nonneg _ _)

private lemma grant_bound {n : ℕ} {A : Cuts} (ha : A ⊆ U n) {i : ℕ} (hi : i ∈ U n \ A) :
    grant n (insert i A) i ≤
      W n A / (2 * (total n A + 11)) * (wt n A i * rate n A i) := by
  obtain ⟨hi,hiA⟩ := mem_sdiff.mp hi
  have hwt := weight_step (insert_subset hi ha) (mem_insert_self i A)
  rw [erase_insert hiA] at hwt
  have hpos : 0 < total n A + 11 := by linarith [total_nonneg n A]
  have hw : 0 ≤ wt n A i := (show (0 : ℚ) ≤ 11 by norm_num).trans (w_lower _)
  rw [grant, wt_eq (mem_Ico.mp hi).2 hiA]
  calc
    _ ≤ W n (insert i A) * wt n A i / (total n A + 11) :=
      div_le_div_of_nonneg_left (mul_nonneg (W_nonneg' _ _) hw) hpos (total_insert n i A hiA)
    _ = (W n A * rate n A i) * wt n A i / (2 * (total n A + 11)) := by
      rw [hwt]
      field_simp
    _ = _ := by ring

private lemma grant_out (n : ℕ) (T : Cuts) (ht : T.Nonempty) :
    W n T ≤ ∑ i ∈ T, grant n T i := by
  simp only [grant, ← sum_div, ← mul_sum]
  exact le_of_eq (mul_div_cancel_right₀ (W n T) (total_pos n ht).ne').symm

private lemma grant_in {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (h : 11*k+14 ≤ 28*(n-k)) {A : Cuts} (ha : A ⊆ U n) (hcard : A.card + 1 = n-k) :
    (∑ i ∈ U n \ A, grant n (insert i A) i) ≤ W n A := by
  have hpos : (0 : ℚ) < 2 * (total n A + 11) := by linarith [total_nonneg n A]
  calc
    _ ≤ ∑ i ∈ U n \ A, W n A / (2*(total n A + 11)) * (wt n A i * rate n A i) :=
      sum_le_sum fun _ hi => grant_bound ha hi
    _ ≤ W n A / (2*(total n A + 11)) * (2*(total n A + 11)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (cost_bound hk hkn h ha hcard)
        (div_nonneg (W_nonneg' n A) hpos.le)
    _ = _ := div_mul_cancel₀ _ hpos.ne'

end
end RossiLow

/-- A merge increases Rossi's total splitting weight by at least 11. Keeping
that increment in the incoming-load estimate improves the endpoint by 22. -/
theorem rossi_up {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (h : 11*k+14 ≤ 28*(n-k)) : UpFlow n k := by
  refine ⟨RossiLow.grant n, fun T _ _ i _ => RossiLow.grant_nonneg n T i,
    ?_, fun A ha hcard => RossiLow.grant_in hk hkn h ha hcard⟩
  intro T _ hcard
  exact RossiLow.grant_out n T (card_pos.mp (by omega))

end Fubini


/-!
Normalized matching on the fine levels of the ordered partition lattice.
We use the omitted-cut representation and the add-delete potential idea of
qingzhumengxiao-math, iis:2612.00721. The key estimates below are a
comparison at the largest single-swap difference and a second comparison
at a first zero, averaging all rows incident with its column.
-/
namespace Fubini.Balance
open Finset
variable {n K : ℕ} {A B T : Cuts} {x y i j : ℕ}

def total (n : ℕ) (S : Cuts) : ℚ := ∑ i ∈ U n \ S, rate n S i
def mean (K : ℕ) (h : Cuts → ℚ) (T : Cuts) : ℚ :=
  (∑ x ∈ T, h (T.erase x)) / K
def grad (K : ℕ) (h : Cuts → ℚ) (A : Cuts) (i : ℕ) : ℚ :=
  h A - mean K h (insert i A)
def flux (K : ℕ) (h : Cuts → ℚ) (A : Cuts) (i : ℕ) : ℚ :=
  1 + grad K h A i
def lap (n K : ℕ) (h : Cuts → ℚ) (A : Cuts) : ℚ :=
  ∑ i ∈ U n \ A, rate n A i * grad K h A i
def row (n K : ℕ) (h : Cuts → ℚ) (A : Cuts) : ℚ :=
  ∑ i ∈ U n \ A, rate n A i * flux K h A i
def Fine (n K : ℕ) (A : Cuts) := A ⊆ U n ∧ A.card + 1 = K
def Wide (n K : ℕ) (T : Cuts) := T ⊆ U n ∧ T.card = K

variable {h : Cuts → ℚ} {c D : ℚ}
lemma row_eq (n K : ℕ) (h : Cuts → ℚ) (A : Cuts) :
    row n K h A = total n A + lap n K h A := by
  simp [row, total, lap, flux, mul_add, sum_add_distrib]

lemma rpos (n : ℕ) (A : Cuts) (i : ℕ) : 0 < rate n A i :=
  div_pos (by decide) (by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _))

lemma wpos (n : ℕ) (A : Cuts) : 0 < W n A := by
  unfold W
  have h : ∀ m : ℕ, 0 < (m.factorial : ℚ) := fun m => by exact_mod_cast Nat.factorial_pos m
  exact div_pos (h _) (prod_pos fun _ _ => h _)

lemma small_drop {n : ℕ} {T : Cuts} {x : ℕ} (ht : T ⊆ U n) (hx : x ∈ T) :
    0 ≤ delta n T x :=
  sum_nonneg fun i hi => sub_nonneg.mpr ((local_drop ht hx).1 i hi)

lemma Fine.ins (ha : Fine n K A) (hi : i ∈ U n \ A) : Wide n K (insert i A) :=
  ⟨insert_subset (mem_sdiff.mp hi).1 ha.1, (card_insert_of_notMem (mem_sdiff.mp hi).2).trans ha.2⟩

lemma Wide.del (ht : Wide n K T) (hx : x ∈ T) : Fine n K (T.erase x) :=
  ⟨(erase_subset _ _).trans ht.1, (card_erase_add_one hx).trans ht.2⟩

lemma complement (ht : T ⊆ U n) (hx : x ∈ T) : U n \ T.erase x = insert x (U n \ T) := by
  ext i
  by_cases h : i = x
  · subst i; simp [ht hx]
  · simp [h]

lemma rate_decomp (ht : T ⊆ U n) (hx : x ∈ T) :
    total n (T.erase x) = total n T + rate n (T.erase x) x + delta n T x := by
  unfold total delta
  rw [complement ht hx, sum_insert (by simp [hx]), sum_sub_distrib]
  ring

lemma total_empty (n : ℕ) : total n ∅ = ((U n).card : ℚ) := by
  unfold total
  rw [sdiff_empty]
  have aux : ∀ i ∈ U n, rate n ∅ i = 1 := by
    intro i hi
    obtain ⟨hi, hn⟩ := mem_Ico.mp hi
    have hl : dl ∅ i = 1 := by
      have he : (range i).sup id = i-1 := by
        apply le_antisymm
        · exact Finset.sup_le fun x hx => by simp only [id_eq]; have := mem_range.mp hx; omega
        · exact le_sup (f := id) (mem_range.mpr (show i-1 < i by omega))
      simp only [dl, sdiff_empty, he]
      omega
    have hr : dr n ∅ i = 1 := by
      let s := insert n (Ioc i n \ (∅ : Cuts))
      have he : s.min' (by simp [s]) = i+1 := by
        apply le_antisymm
        · exact min'_le _ _ (by simp [s,hn])
        · apply le_min'
          intro j hj
          simp only [s,sdiff_empty,mem_insert,mem_Ioc] at hj
          omega
      unfold dr
      rw [he]
      omega
    norm_num [rate, hl, hr]
  rw [sum_congr rfl aux]
  simp

lemma total_floor (ht : T ⊆ U n) :
    ((U n).card : ℚ) - 5 / 3 * T.card ≤ total n T := by
  induction T using Finset.induction_on with
  | empty => simp [total_empty]
  | @insert x T hx ih =>
    have h₁ := rate_decomp ht (mem_insert_self x T)
    have h₂ := (local_drop ht (mem_insert_self x T)).2.2.2
    rw [erase_insert hx] at h₁ h₂
    have h₃ := ih ((subset_insert x T).trans ht)
    rw [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    linarith

lemma mean_mul (hk : 0 < K) (h : Cuts → ℚ) (T : Cuts) :
    (K : ℚ) * mean K h T = ∑ x ∈ T, h (T.erase x) := by
  exact mul_div_cancel₀ _ (by exact_mod_cast hk.ne')

lemma mean_grad (ht : Wide n K T) (hk : 0 < K) (h : Cuts → ℚ) :
    ∑ x ∈ T, grad K h (T.erase x) x = 0 := by
  have e (x) (hx : x ∈ T) : grad K h (T.erase x) x = h (T.erase x) - mean K h T := by
    rw [grad,insert_erase hx]
  rw [sum_congr rfl e, sum_sub_distrib, sum_const, nsmul_eq_mul, ht.2, mean_mul hk, sub_self]

lemma col (ht : Wide n K T) (hk : 0 < K) (h : Cuts → ℚ) :
    ∑ x ∈ T, flux K h (T.erase x) x = K := by
  simp [flux, sum_add_distrib, mean_grad ht hk, ht.2]


/-! The Poisson system on finite sets of omitted cuts. -/

def rows (n K : ℕ) := (U n).powersetCard (K - 1)
lemma in_rows (hk : 0 < K) : A ∈ rows n K ↔ Fine n K A := by
  rw [rows, mem_powersetCard, Fine, and_congr_right_iff]
  intro _
  omega

lemma rows_ne (hk : 0 < K) (hu : K ≤ (U n).card) : (rows n K).Nonempty := by
  rw [← card_pos, rows, card_powersetCard]
  exact Nat.choose_pos (by omega)

lemma scaled_grad (ht : Wide n K T) (hk : 0 < K) (h : Cuts → ℚ) (hx : x ∈ T) :
    (K : ℚ) * grad K h (T.erase x) x = ∑ y ∈ T, (h (T.erase x) - h (T.erase y)) := by
  rw [grad, insert_erase hx, mul_sub, mean_mul hk, sum_sub_distrib, sum_const,
    nsmul_eq_mul, ht.2]

lemma scaled_grad' (ha : Fine n K A) (h : Cuts → ℚ) (hi : i ∈ U n \ A) :
    (K : ℚ) * grad K h A i = ∑ y ∈ insert i A, (h A - h ((insert i A).erase y)) := by
  simpa only [erase_insert (mem_sdiff.mp hi).2] using
    scaled_grad (ha.ins hi) (by have := ha.2; omega) h (mem_insert_self i A)

lemma lap_pos_max (ha : Fine n K A) (hm : ∀ B, Fine n K B → h B ≤ h A) :
    0 ≤ lap n K h A := by
  have kp : 0 < (K : ℚ) := by exact_mod_cast (show 0 < K by have := ha.2; omega)
  refine sum_nonneg fun i hi => mul_nonneg (rpos _ _ _).le ?_
  apply nonneg_of_mul_nonneg_right _ kp
  rw [scaled_grad' ha h hi]
  exact sum_nonneg fun y hy => sub_nonneg.mpr (hm _ ((ha.ins hi).del hy))

lemma lap_neg_min (ha : Fine n K A) (hm : ∀ B, Fine n K B → h A ≤ h B) :
    lap n K h A ≤ 0 := by
  have kp : 0 < (K : ℚ) := by exact_mod_cast (show 0 < K by have := ha.2; omega)
  refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (rpos _ _ _).le ?_
  apply nonpos_of_mul_nonpos_right _ kp
  rw [scaled_grad' ha h hi]
  exact sum_nonpos fun y hy => sub_nonpos.mpr (hm _ ((ha.ins hi).del hy))

lemma max_swap (ha : Fine n K A) (hm : ∀ B, Fine n K B → h B ≤ h A)
    (hz : lap n K h A = 0) (hi : i ∈ U n \ A) (hy : y ∈ A) :
    h ((insert i A).erase y) = h A := by
  have kp : 0 < (K : ℚ) := by exact_mod_cast (show 0 < K by have := ha.2; omega)
  have ge (i) (hi : i ∈ U n \ A) : 0 ≤ rate n A i * grad K h A i := by
    refine mul_nonneg (rpos _ _ _).le ?_
    apply nonneg_of_mul_nonneg_right _ kp
    rw [scaled_grad' ha h hi]
    exact sum_nonneg fun z hz => sub_nonneg.mpr (hm _ ((ha.ins hi).del hz))
  have eq := (sum_eq_zero_iff_of_nonneg ge).mp hz i hi
  have eg := (mul_eq_zero.mp eq).resolve_left (rpos _ _ _).ne'
  have ev := scaled_grad' ha h hi
  rw [eg, mul_zero] at ev
  have all := (sum_eq_zero_iff_of_nonneg (fun z hz =>
    sub_nonneg.mpr (hm _ ((ha.ins hi).del hz)))).mp ev.symm
  exact (sub_eq_zero.mp (all y (mem_insert_of_mem hy))).symm

lemma flat (hk : 0 < K) (hu : K ≤ (U n).card)
    (hc : ∀ A, Fine n K A → lap n K h A = c) :
    c = 0 ∧ ∀ A B, Fine n K A → Fine n K B → h A = h B := by
  obtain ⟨M, hM, hm⟩ := exists_max_image (rows n K) h (rows_ne hk hu)
  obtain ⟨L, hL, hl⟩ := exists_min_image (rows n K) h (rows_ne hk hu)
  have maxh : ∀ B, Fine n K B → h B ≤ h M := fun B hB => hm B ((in_rows hk).mpr hB)
  have minl : ∀ B, Fine n K B → h L ≤ h B := fun B hB => hl B ((in_rows hk).mpr hB)
  have fm := (in_rows hk).mp hM
  have fl := (in_rows hk).mp hL
  have hz : c = 0 := by
    have t := lap_pos_max fm maxh
    have u := lap_neg_min fl minl
    rw [hc M fm] at t
    rw [hc L fl] at u
    exact le_antisymm u t
  have every (B : Cuts) (hb : Fine n K B) : h B = h M := by
    let Z := (rows n K).filter fun A => h A = h M
    obtain ⟨A, hA, hmax⟩ := exists_max_image Z (fun A => (A ∩ B).card)
      ⟨M, mem_filter.mpr ⟨hM,rfl⟩⟩
    obtain ⟨ha,he⟩ := mem_filter.mp hA
    have fa := (in_rows hk).mp ha
    have hh : A.card = B.card := by have := fa.2; have := hb.2; omega
    by_cases ab : A = B
    · exact ab ▸ he
    obtain ⟨i, hi, hia⟩ := Set.not_subset.mp
      (show ¬ (↑B : Set ℕ) ⊆ ↑A from fun h => ab (eq_of_subset_of_card_le h hh.le).symm)
    obtain ⟨y, hy, hyb⟩ := Set.not_subset.mp
      (show ¬ (↑A : Set ℕ) ⊆ ↑B from fun h => ab (eq_of_subset_of_card_le h hh.ge))
    have hI : i ∈ U n \ A := mem_sdiff.mpr ⟨hb.1 hi,hia⟩
    have hE := max_swap fa (fun b h => he.symm ▸ maxh b h)
      ((hc A fa).trans hz) hI (show y ∈ A from hy)
    have hZ : (insert i A).erase y ∈ Z :=
      mem_filter.mpr ⟨(in_rows hk).mpr ((fa.ins hI).del (mem_insert_of_mem hy)), hE.trans he⟩
    have hs : A ∩ B ⊂ (insert i A).erase y ∩ B := by
      constructor
      · intro j hj
        obtain ⟨u,v⟩ := mem_inter.mp hj
        exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => hyb (e ▸ v),mem_insert_of_mem u⟩,v⟩
      · intro incl
        have hne : i ≠ y := fun e => hia (e.symm ▸ hy)
        exact hia (mem_inter.mp (incl (mem_inter.mpr ⟨mem_erase.mpr
          ⟨hne,mem_insert_self i A⟩,hi⟩))).1
    exact False.elim ((not_lt_of_ge (hmax _ hZ)) (card_lt_card hs))
  exact ⟨hz,fun A B ha hb => (every A ha).trans (every B hb).symm⟩


lemma lap_add (n K : ℕ) (h g : Cuts → ℚ) (A : Cuts) :
    lap n K (h+g) A = lap n K h A + lap n K g A := by
  unfold lap
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [grad, mean, Pi.add_apply, sum_add_distrib]
  ring

lemma lap_scale (n K : ℕ) (t : ℚ) (h : Cuts → ℚ) (A : Cuts) :
    lap n K (t • h) A = t * lap n K h A := by
  unfold lap
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [grad, mean, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  ring

theorem potential (hk : 0 < K) (hu : K ≤ (U n).card) :
    ∃ (h : Cuts → ℚ) (c : ℚ), ∀ A, Fine n K A → row n K h A = c := by
  classical
  obtain ⟨B,hb⟩ := rows_ne hk hu
  let V := {S // S ∈ rows n K}
  let b : V := ⟨B,hb⟩
  let lift (g : V → ℚ) (A : Cuts) := if e : A ∈ rows n K then g ⟨A,e⟩ else 0
  have lift_apply (g : V → ℚ) (A : V) : lift g A.val = g A := by simp [lift,A.property]
  let L : (V → ℚ) →ₗ[ℚ] (V → ℚ) :=
    { toFun := fun g A => lap n K (lift g) A.val + g b
      map_add' := by
        intro f g
        have equiv : lift (f + g) = lift f + lift g := by
          funext A
          by_cases h : A ∈ rows n K <;> simp [lift,h]
        ext A
        simp only [Pi.add_apply,equiv,lap_add]
        ring
      map_smul' := by
        intro t f
        have equiv : lift (t • f) = t • lift f := by
          funext A
          by_cases h : A ∈ rows n K <;> simp [lift,h]
        ext A
        simp only [Pi.smul_apply, RingHom.id_apply,equiv,lap_scale,smul_eq_mul]
        ring }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro f hf
    have eq (A) (ha : Fine n K A) : lap n K (lift f) A = - f b := by
      have e := congrFun hf (⟨A,(in_rows hk).mpr ha⟩ : V)
      exact eq_neg_of_add_eq_zero_left e
    obtain ⟨ez,ec⟩ := flat hk hu eq
    funext A
    have e := ec _ _ ((in_rows hk).mp A.property) ((in_rows hk).mp b.property)
    rw [lift_apply, lift_apply] at e
    exact e.trans (neg_eq_zero.mp ez)
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective.mp inj) (fun A => - total n A.val)
  refine ⟨lift f, -f b, fun A ha => ?_⟩
  have e : lap n K (lift f) A + f b = -total n A :=
    congrFun hf (⟨A,(in_rows hk).mpr ha⟩ : V)
  rw [row_eq]
  linarith

def RangeOK (n K : ℕ) : Prop := 10*K ≤ 3*(U n).card + 6

lemma floor_wide (hr : RangeOK n K) (ht : Wide n K T) :
    5 / 3 * (K : ℚ) - 2 ≤ total n T := by
  have e := total_floor ht.1
  rw [ht.2] at e
  have u : 10*(K : ℚ) ≤ 3 * ((U n).card : ℚ) + 6 := by
    unfold RangeOK at hr; exact_mod_cast hr
  linarith

lemma floor_fine (hr : RangeOK n K) (ha : Fine n K A) :
    5 / 3 * (K : ℚ) - 1 / 3 ≤ total n A := by
  have e := total_floor ha.1
  have eq : (A.card : ℚ) + 1 = K := by exact_mod_cast ha.2
  have u : 10*(K : ℚ) ≤ 3 * ((U n).card : ℚ) + 6 := by
    unfold RangeOK at hr; exact_mod_cast hr
  linarith

lemma floor_c (hr : RangeOK n K) (hk : 0 < K) (hu : K ≤ (U n).card)
    (hc : ∀ A, Fine n K A → row n K h A = c) :
    5 / 3 * (K : ℚ) - 1 / 3 ≤ c := by
  obtain ⟨A, ha, hm⟩ := exists_max_image (rows n K) h (rows_ne hk hu)
  have ha' := (in_rows hk).mp ha
  rw [← hc A ha', row_eq]
  exact le_add_of_le_of_nonneg (floor_fine hr ha')
    (lap_pos_max ha' fun B hb => hm B ((in_rows hk).mpr hb))


/-! The comparison at a pair of rows of largest potential difference. -/

def Slope (n K : ℕ) (h : Cuts → ℚ) (D : ℚ) :=
  ∀ T, Wide n K T → ∀ x ∈ T, ∀ y ∈ T, h (T.erase x) - h (T.erase y) ≤ D

lemma swap_bound (hs : Slope n K h D) (ha : Fine n K A)
    (hi : i ∈ U n \ A) (hy : y ∈ A) :
    h A - h ((insert i A).erase y) ≤ D ∧ h ((insert i A).erase y) - h A ≤ D := by
  have ht := ha.ins hi
  have u : i ∈ insert i A := mem_insert_self i A
  have v : y ∈ insert i A := mem_insert_of_mem hy
  simpa only [erase_insert (mem_sdiff.mp hi).2] using
    And.intro (hs _ ht _ u _ v) (hs _ ht _ v _ u)

lemma outer (hi : i ∈ U n \ T) (x : ℕ) : i ∈ U n \ T.erase x :=
  mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun ht => (mem_sdiff.mp hi).2 (mem_erase.mp ht).2⟩

lemma grade (ha : Fine n K A) (hi : i ∈ U n \ A) (h : Cuts → ℚ) :
    (K : ℚ) * grad K h A i = ∑ y ∈ A, (h A - h ((insert i A).erase y)) := by
  rw [scaled_grad' ha h hi, sum_insert (mem_sdiff.mp hi).2, erase_insert (mem_sdiff.mp hi).2,
    sub_self, zero_add]

lemma at_peak (hs : Slope n K h D) (ht : Wide n K T) (hx : x ∈ T) (hy : y ∈ T)
    (he : h (T.erase x) - h (T.erase y) = D) :
    D ≤ (K : ℚ) * grad K h (T.erase x) x ∧
    (K : ℚ) * grad K h (T.erase y) y ≤ -D := by
  have hk : 0 < K := ht.2 ▸ card_pos.mpr ⟨x,hx⟩
  rw [scaled_grad ht hk h hx,scaled_grad ht hk h hy]
  constructor
  · rw [← add_sum_erase T _ hy, he]
    apply le_add_of_nonneg_right
    exact sum_nonneg fun z hz => by linarith only [hs _ ht _ (mem_erase.mp hz).2 _ hy, he]
  · rw [← add_sum_erase T _ hx]
    have hn : ∑ z ∈ T.erase x, (h (T.erase y) - h (T.erase z)) ≤ 0 := by
      exact sum_nonpos fun z hz => by linarith only [hs _ ht _ hx _ (mem_erase.mp hz).2, he]
    linarith

lemma split_grad (ht : Wide n K T) (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y)
    (hi : i ∈ U n \ T) (h : Cuts → ℚ) :
    (K : ℚ) * grad K h (T.erase x) i =
      h (T.erase x) - h (insert i ((T.erase x).erase y)) +
      ∑ z ∈ (T.erase x).erase y, (h (T.erase x) - h ((insert i (T.erase x)).erase z)) := by
  rw [grade (ht.del hx) (outer hi x),← add_sum_erase (T.erase x) _ (mem_erase.mpr ⟨hne.symm,hy⟩),
    erase_insert_of_ne (show i ≠ y from fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hy))]

lemma same_extra (hs : Slope n K h D) (ht : Wide n K T) (hx : x ∈ T) (hy : y ∈ T)
    (hne : x ≠ y) (he : h (T.erase x) - h (T.erase y) = D) (hi : i ∈ U n \ T) :
    D ≤ (K : ℚ) * grad K h (T.erase x) i - (K : ℚ) * grad K h (T.erase y) i := by
  rw [split_grad ht hx hy hne hi,split_grad ht hy hx hne.symm hi,
      erase_right_comm (a := y) (b := x)]
  suffices (∑ z ∈ (T.erase x).erase y, (h (T.erase y) - h ((insert i (T.erase y)).erase z))) ≤
      ∑ z ∈ (T.erase x).erase y, (h (T.erase x) - h ((insert i (T.erase x)).erase z)) by linarith
  apply sum_le_sum
  intro z hz
  have hz' := mem_erase.mp hz
  obtain ⟨hzx,hzt⟩ := mem_erase.mp hz'.2
  have hzi : z ≠ i := fun e => (mem_sdiff.mp hi).2 (e ▸ hzt)
  have hxi : x ≠ i := fun e => (mem_sdiff.mp hi).2 (e ▸ hx)
  have hyi : y ≠ i := fun e => (mem_sdiff.mp hi).2 (e ▸ hy)
  have e := hs _ ((ht.del hzt).ins (outer hi z)) x
    (mem_insert_of_mem (mem_erase.mpr ⟨hzx.symm,hx⟩)) y
    (mem_insert_of_mem (mem_erase.mpr ⟨hz'.1.symm,hy⟩))
  rw [erase_insert_of_ne hxi.symm, erase_insert_of_ne hyi.symm,
    erase_right_comm (a := z) (b := x),erase_right_comm (a := z) (b := y)] at e
  rw [erase_insert_of_ne hzi.symm, erase_insert_of_ne hzi.symm]
  linarith


/-- The unpaired terms cost at most (K-2)D. Even different extra cuts
have the same bound on their difference, since deleting any of the
K-2 common entries puts both new rows one swap from the same row. -/
lemma cross_extra (hs : Slope n K h D) (ht : Wide n K T) (hx : x ∈ T) (hy : y ∈ T)
    (hne : x ≠ y) (he : h (T.erase x) - h (T.erase y) = D)
    (hi : i ∈ U n \ T) (hj : j ∈ U n \ T) :
    let a := (K : ℚ) * grad K h (T.erase x) i
    let b := (K : ℚ) * grad K h (T.erase y) j
    let C := ((K : ℚ) - 2) * D
    (-C ≤ a ∧ b ≤ C ∧ -C ≤ a - b) := by
  let A := T.erase x
  let B := T.erase y
  let Z := (T.erase x).erase y
  have hZ : (Z.card : ℚ) = K - (2 : ℚ) := by
    have p : Z.card + 2 = K := by
      dsimp [Z]
      have e := card_erase_add_one (show y ∈ T.erase x from mem_erase.mpr ⟨hne.symm,hy⟩)
      have d := card_erase_add_one hx
      have v := ht.2
      omega
    have : (Z.card : ℚ) + 2 = K := by exact_mod_cast p
    linarith
  have az : 0 ≤ h A - h (insert i Z) := by
    have e := (swap_bound hs (ht.del hy) (outer hi y) (mem_erase.mpr ⟨hne,hx⟩)).2
    rw [erase_insert_of_ne (show i ≠ x from fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hx)),
      erase_right_comm (a:=y) (b:=x)] at e
    dsimp [A,Z]
    linarith
  have bz : h B - h (insert j Z) ≤ 0 := by
    have e := (swap_bound hs (ht.del hx) (outer hj x) (mem_erase.mpr ⟨hne.symm,hy⟩)).1
    rw [erase_insert_of_ne (show j ≠ y from fun e => (mem_sdiff.mp hj).2 (e.symm ▸ hy))] at e
    dsimp [B,Z]
    linarith
  let f (z : ℕ) := h A - h ((insert i A).erase z)
  let g (z : ℕ) := h B - h ((insert j B).erase z)
  have bounds (z) (hz : z ∈ Z) :
      -D ≤ f z ∧ g z ≤ D ∧ -D ≤ f z - g z := by
    obtain ⟨hzy,hza⟩ := mem_erase.mp hz
    obtain ⟨hzx,hzt⟩ := mem_erase.mp hza
    have hzb : z ∈ T.erase y := mem_erase.mpr ⟨hzy,hzt⟩
    refine ⟨?_,(swap_bound hs (ht.del hy) (outer hj y) hzb).1,?_⟩
    · dsimp [f,A]
      linarith only [(swap_bound hs (ht.del hx) (outer hi x) hza).2]
    · have e₁ := (swap_bound hs (ht.del hzt) (outer hi z) (mem_erase.mpr ⟨hzx.symm,hx⟩)).2
      have e₂ := (swap_bound hs (ht.del hzt) (outer hj z) (mem_erase.mpr ⟨hzy.symm,hy⟩)).1
      rw [erase_insert_of_ne (show i ≠ x from fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hx)),
        erase_right_comm (a:=z) (b:=x)] at e₁
      rw [erase_insert_of_ne (show j ≠ y from fun e => (mem_sdiff.mp hj).2 (e.symm ▸ hy)),
        erase_right_comm (a:=z) (b:=y)] at e₂
      dsimp [f,g,A,B]
      rw [erase_insert_of_ne (show i ≠ z from fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hzt)),
        erase_insert_of_ne (show j ≠ z from fun e => (mem_sdiff.mp hj).2 (e.symm ▸ hzt))]
      linarith only [e₁,e₂,he]
  have hf := sum_le_sum (s:=Z) (fun z hz => (bounds z hz).1)
  have hg := sum_le_sum (s:=Z) (fun z hz => (bounds z hz).2.1)
  have hfg := sum_le_sum (s:=Z) (fun z hz => (bounds z hz).2.2)
  rw [sum_const,nsmul_eq_mul,hZ] at hf hg hfg
  rw [sum_sub_distrib] at hfg
  dsimp only
  rw [split_grad ht hx hy hne hi, split_grad ht hy hx hne.symm hj,
    erase_right_comm (a:=y) (b:=x)]
  change -((K - (2 : ℚ)) * D) ≤ h A - h (insert i Z) + ∑ z ∈ Z, f z ∧
    h B - h (insert j Z) + ∑ z ∈ Z, g z ≤ (K - (2 : ℚ)) * D ∧
    -((K - (2 : ℚ)) * D) ≤ (h A - h (insert i Z) + ∑ z ∈ Z, f z) -
      (h B - h (insert j Z) + ∑ z ∈ Z, g z)
  constructor
  · linarith only [az,hf]
  constructor
  · linarith only [bz,hg]
  · linarith only [az,bz,hfg]


/-- Pair as much mass as possible, leaving only the excess on one side. -/
lemma pair_cost (I : Cuts) (a b d e : ℕ → ℚ) (C : ℚ)
    (hd : ∀ i ∈ I, 0 ≤ d i) (he : ∀ i ∈ I, 0 ≤ e i)
    (hb : ∀ i ∈ I, ∀ j ∈ I, -C ≤ a i ∧ b j ≤ C ∧ -C ≤ a i - b j) :
    -C * max (∑ i ∈ I, d i) (∑ j ∈ I, e j) ≤
      (∑ i ∈ I, d i * a i) - ∑ j ∈ I, e j * b j := by
  let s := ∑ i ∈ I, d i
  let t := ∑ j ∈ I, e j
  let X := ∑ i ∈ I, d i * a i
  let Y := ∑ j ∈ I, e j * b j
  have hX : -C * s ≤ X := by
    dsimp [s,X]
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [mul_comm (-C)]; exact mul_le_mul_of_nonneg_left (hb i hi i hi).1 (hd i hi)
  have hY : Y ≤ C * t := by
    dsimp [t,Y]
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hb i hi i hi).2.1 (he i hi)
  have hp : -C*s*t ≤ t*X - s*Y := by
    dsimp [s,t,X,Y]
    rw [mul_assoc, mul_comm (∑ j ∈ I, e j), sum_mul, sum_mul, sum_mul, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro j hj
    linarith only [mul_le_mul_of_nonneg_left (hb i hi j hj).2.2
      (mul_nonneg (hd i hi) (he j hj))]
  change -C * max s t ≤ X - Y
  rcases le_total t s with hst | hst
  · rw [max_eq_left hst]
    by_cases hz : 0 < s
    · apply le_of_mul_le_mul_left _ hz
      linarith only [hp, mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hst)]
    · have t0 : 0 ≤ t := sum_nonneg he
      have s0 : 0 ≤ s := sum_nonneg hd
      have tt : t = 0 := by linarith
      rw [tt, mul_zero] at hY
      linarith
  · rw [max_eq_right hst]
    by_cases hz : 0 < t
    · apply le_of_mul_le_mul_left _ hz
      linarith only [hp, mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hst)]
    · have s0 : 0 ≤ s := sum_nonneg hd
      have ss : s = 0 := by linarith
      rw [ss, mul_zero] at hX
      linarith


def common (n K : ℕ) (h : Cuts → ℚ) (T : Cuts) (x : ℕ) :=
  ∑ i ∈ U n \ T, rate n T i * ((K : ℚ) * grad K h (T.erase x) i)

def extra (n K : ℕ) (h : Cuts → ℚ) (T : Cuts) (x : ℕ) :=
  ∑ i ∈ U n \ T, (rate n (T.erase x) i - rate n T i) *
    ((K : ℚ) * grad K h (T.erase x) i)

lemma lap_split (ht : Wide n K T) (hx : x ∈ T) (h : Cuts → ℚ) :
    (K : ℚ) * lap n K h (T.erase x) =
    rate n (T.erase x) x * ((K : ℚ) * grad K h (T.erase x) x) +
      common n K h T x + extra n K h T x := by
  rw [lap,complement ht.1 hx, sum_insert (by simp [hx]),mul_add,mul_left_comm,
    add_assoc, common,extra,← sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

lemma slope_estimate (hs : Slope n K h D) (ht : Wide n K T) (hx : x ∈ T) (hy : y ∈ T)
    (hne : x ≠ y) (he : h (T.erase x) - h (T.erase y) = D)
    (hc : ∀ A, Fine n K A → row n K h A = c) :
    (total n T + rate n (T.erase x) x + rate n (T.erase y) y -
      ((K : ℚ)-2) * max (delta n T x) (delta n T y)) * D ≤
      (K : ℚ) * (rate n (T.erase y) y + delta n T y - (rate n (T.erase x) x + delta n T x)) := by
  have h1 : total n T * D ≤ common n K h T x - common n K h T y := by
    rw [total,common,common,← sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro i hi
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (same_extra hs ht hx hy hne he hi) (rpos _ _ _).le
  have h2 : -(((K : ℚ)-2)*D) * max (delta n T x) (delta n T y) ≤
      extra n K h T x - extra n K h T y := by
    apply pair_cost
    · exact fun i hi => sub_nonneg.mpr ((local_drop ht.1 hx).1 i hi)
    · exact fun i hi => sub_nonneg.mpr ((local_drop ht.1 hy).1 i hi)
    · exact fun i hi j hj => cross_extra hs ht hx hy hne he hi hj
  have ex := hc _ (ht.del hx)
  have ey := hc _ (ht.del hy)
  rw [row_eq,rate_decomp ht.1 hx] at ex
  rw [row_eq,rate_decomp ht.1 hy] at ey
  obtain ⟨p,q⟩ := at_peak hs ht hx hy he
  have p' := mul_le_mul_of_nonneg_left p (rpos n (T.erase x) x).le
  have q' := mul_le_mul_of_nonneg_left q (rpos n (T.erase y) y).le
  have ee := congrArg (fun v : ℚ => (K : ℚ)*v) (ex.trans ey.symm)
  rw [mul_add,mul_add (K : ℚ) _ (lap n K h (T.erase y)),
    lap_split ht hx, lap_split ht hy] at ee
  linarith only [ee,h1,h2,p',q']


lemma scalar_bound (k r p q a b d : ℚ)
    (hk : 2 ≤ k) (hr : 5/3*k - 2 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hu : a ≤ 1) (hv : b ≤ 1)
    (hy : 9*q + 24*b ≤ 25) (hz : 3*(q+b) ≤ 5)
    (he : (r+p+q-(k-2)*max a b)*d ≤ k*(q+b-(p+a))) :
    d ≤ 5/3 := by
  have hs : 0 < r+p+q-(k-2)*max a b := by
    have := mul_le_mul_of_nonneg_left (max_le hu hv) (sub_nonneg.mpr hk)
    linarith
  apply le_of_mul_le_mul_left _ hs
  refine he.trans ?_
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    have u := mul_le_mul_of_nonneg_left hy (show 0 ≤ k/15-1/12 by linarith)
    have v := mul_nonneg (show 0 ≤ k by linarith) (add_nonneg hp ha)
    linarith only [u,v,hr,hp,hq]
  · rw [max_eq_left h]
    have u := mul_le_mul_of_nonneg_left hz (show 0 ≤ k/5-1/3 by linarith)
    have v := mul_le_mul_of_nonneg_left hu (show 0 ≤ (2/5)*k by linarith)
    have w := mul_nonneg (show 0 ≤ k by linarith) hp
    linarith only [u,v,w,hr,hp,h,ha,hk]

theorem slope_bound (hr : RangeOK n K)
    (hc : ∀ A, Fine n K A → row n K h A = c) : Slope n K h (5 / 3) := by
  classical
  intro S hS a ha b hb
  let pairs := (((U n).powersetCard K) ×ˢ (U n) ×ˢ (U n)).filter
    (fun p => p.2.1 ∈ p.1 ∧ p.2.2 ∈ p.1)
  have mem (T : Cuts) (x y : ℕ) : (T,x,y) ∈ pairs ↔ Wide n K T ∧ x ∈ T ∧ y ∈ T := by
    simp only [pairs,mem_filter, mem_product, mem_powersetCard,Wide]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.1.1 e.2.1,e.1.1 e.2.2⟩,e.2⟩⟩
  let val (p : Cuts × ℕ × ℕ) := h (p.1.erase p.2.1) - h (p.1.erase p.2.2)
  have init := (mem S a b).mpr ⟨hS,ha,hb⟩
  obtain ⟨⟨T,x,y⟩, hm, hmax⟩ := exists_max_image pairs val ⟨_,init⟩
  refine (hmax _ init).trans ?_
  obtain ⟨ht,hx,hy⟩ := (mem T x y).mp hm
  by_cases hne : x = y
  · norm_num [val,hne]
  have hk : 2 ≤ K := by
    rw [← ht.2]
    exact one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
  have hs : Slope n K h (val (T,x,y)) := fun T hT x hx y hy =>
    hmax _ ((mem T x y).mpr ⟨hT,hx,hy⟩)
  have he := slope_estimate hs ht hx hy hne rfl hc
  obtain ⟨_,hu,_⟩ := local_drop ht.1 hx
  obtain ⟨_,hv,hw,hz⟩ := local_drop ht.1 hy
  exact scalar_bound K _ _ _ _ _ _ (by exact_mod_cast hk)
    (floor_wide hr ht) (rpos _ _ _).le (rpos _ _ _).le
    (small_drop ht.1 hx) hu hv hw hz he

end Fubini.Balance



/-! Positivity at the first zero. Subtracting the minimum edge value m
gives the interpolated flow multiplied by 1-m. This avoids division by
the interpolation parameter. -/
namespace Fubini.Balance
open Finset
variable {n K : ℕ} {A B T : Cuts} {x y i : ℕ}
variable {h : Cuts → ℚ} {c m : ℚ}

private def shifted (K : ℕ) (h : Cuts → ℚ) (m : ℚ) (A : Cuts) (i : ℕ) : ℚ :=
  flux K h A i - m

private def score (n K : ℕ) (h : Cuts → ℚ) (m : ℚ) (A : Cuts) : ℚ :=
  ∑ i ∈ U n \ A, rate n A i * shifted K h m A i

private def coreSum (n K : ℕ) (h : Cuts → ℚ) (m : ℚ) (T A : Cuts) : ℚ :=
  ∑ i ∈ U n \ T, rate n T i * shifted K h m A i

private def Minimum (n K : ℕ) (h : Cuts → ℚ) (m : ℚ) : Prop :=
  ∀ A, Fine n K A → ∀ i ∈ U n \ A, 0 ≤ shifted K h m A i

private lemma score_eq (n K : ℕ) (h : Cuts → ℚ) (m : ℚ) (A : Cuts) :
    score n K h m A = row n K h A - total n A * m := by
  simp only [score,shifted,row,total,mul_sub,sum_sub_distrib,sum_mul]

private lemma same_col {A : Cuts} {i x y : ℕ} (hx : x ∈ A) (hy : y ∉ A) (hi : i ∉ A) :
    insert i ((insert y A).erase x) = insert y ((insert i A).erase x) := by
  have hyx : y ≠ x := fun he => hy (he.symm ▸ hx)
  have hix : i ≠ x := fun he => hi (he.symm ▸ hx)
  rw [erase_insert_of_ne hyx, erase_insert_of_ne hix, insert_comm]

private lemma anchor_sum (ha : Fine n K A) (hy : y ∈ U n \ A)
    (hi : i ∈ U n \ A) (hz : shifted K h m A y = 0) :
    (K : ℚ) * shifted K h m A i =
      ∑ x ∈ A, (h ((insert y A).erase x) - h ((insert i A).erase x)) := by
  have he : shifted K h m A i = grad K h A i - grad K h A y := by
    unfold shifted flux at *
    linarith only [hz]
  rw [he, mul_sub, grade ha hi, grade ha hy, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

private lemma anchor_slope (hs : Slope n K h (5/3))
    (ha : Fine n K A) (hy : y ∈ U n \ A) (hi : i ∈ U n \ insert y A)
    (hz : shifted K h m A y = 0) :
    (K : ℚ) * shifted K h m A i ≤ (A.card : ℚ) * (5/3) := by
  have hy' := (mem_sdiff.mp hy).2
  have hi' : i ∈ U n \ A := mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
    fun h => (mem_sdiff.mp hi).2 (mem_insert_of_mem h)⟩
  rw [anchor_sum ha hy hi' hz, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  have hf := (ha.ins hy).del (mem_insert_of_mem hx)
  have hxi := hf.ins (outer hi x)
  have hyi : y ∈ insert i ((insert y A).erase x) := by
    rw [same_col hx hy' (mem_sdiff.mp hi').2]
    exact mem_insert_self _ _
  have hle := hs _ hxi i (mem_insert_self _ _) y hyi
  rw [erase_insert (mem_sdiff.mp (outer hi x)).2, same_col hx hy' (mem_sdiff.mp hi').2,
      erase_insert (show y ∉ (insert i A).erase x by
        have hne : y ≠ i := fun e => (mem_sdiff.mp hi).2 (e ▸ mem_insert_self _ _)
        simp [hne,hy'])] at hle
  exact hle

private lemma anchor_average (hm : Minimum n K h m)
    (ha : Fine n K A) (hy : y ∈ U n \ A) (hi : i ∈ U n \ insert y A)
    (hz : shifted K h m A y = 0) :
    (K : ℚ) * shifted K h m A i ≤ ∑ x ∈ A, shifted K h m ((insert y A).erase x) i := by
  have hi' : i ∈ U n \ A := mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
    fun h => (mem_sdiff.mp hi).2 (mem_insert_of_mem h)⟩
  have hyi : y ∈ U n \ insert i A := by
    have hne : y ≠ i := fun e => (mem_sdiff.mp hi).2 (e ▸ mem_insert_self _ _)
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,by simp [hne,(mem_sdiff.mp hy).2]⟩
  rw [anchor_sum ha hy hi' hz]
  apply sum_le_sum
  intro x hx
  have hnon := hm _ ((ha.ins hi').del (mem_insert_of_mem hx)) y (outer hyi x)
  unfold shifted flux grad at hnon ⊢
  rw [same_col hx (mem_sdiff.mp hy).2 (mem_sdiff.mp hi').2]
  linarith only [hnon]

private lemma core_le_score (hm : Minimum n K h m) (ht : Wide n K T) (hx : x ∈ T) :
    coreSum n K h m T (T.erase x) ≤ score n K h m (T.erase x) := by
  have hn : x ∈ U n \ T.erase x := mem_sdiff.mpr ⟨ht.1 hx, notMem_erase _ _⟩
  rw [score, complement ht.1 hx, sum_insert (by simp [hx])]
  refine le_add_of_nonneg_of_le (mul_nonneg (rpos _ _ _).le (hm _ (ht.del hx) x hn)) ?_
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    ((local_drop ht.1 hx).1 i hi) (hm _ (ht.del hx) i (outer hi x))

private lemma all_core (hm : Minimum n K h m)
    (ha : Fine n K A) (hy : y ∈ U n \ A) (hz : shifted K h m A y = 0) :
    (K : ℚ) * coreSum n K h m (insert y A) A ≤
      ∑ x ∈ A, score n K h m ((insert y A).erase x) := by
  calc
    _ ≤ ∑ x ∈ A, coreSum n K h m (insert y A) ((insert y A).erase x) := by
      unfold coreSum
      rw [mul_sum, sum_comm (s := A)]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (anchor_average hm ha hy hi hz) (rpos _ _ _).le
    _ ≤ _ := sum_le_sum fun x hx => core_le_score hm (ha.ins hy) (mem_insert_of_mem hx)

private lemma anchor_cost (hs : Slope n K h (5/3))
    (ha : Fine n K A) (hy : y ∈ U n \ A) (hz : shifted K h m A y = 0) :
    (K : ℚ) * score n K h m A ≤
      (K : ℚ) * coreSum n K h m (insert y A) A + (A.card : ℚ) * (5/3) := by
  have ht := ha.ins hy
  have hyT : y ∈ insert y A := mem_insert_self _ _
  have hd := local_drop ht.1 hyT
  have he := hd.1
  have hdrop := hd.2.1
  have hcomp := complement ht.1 hyT
  rw [erase_insert (mem_sdiff.mp hy).2] at he hcomp
  rw [score, hcomp, sum_insert (by simp), hz, mul_zero, zero_add]
  calc
    _ ≤ (K : ℚ) * coreSum n K h m (insert y A) A +
         ((A.card : ℚ) * (5/3)) * delta n (insert y A) y := by
      unfold coreSum delta
      rw [erase_insert (mem_sdiff.mp hy).2, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      have hh := mul_le_mul_of_nonneg_right (anchor_slope hs ha hy hi hz)
        (sub_nonneg.mpr (he i hi))
      linarith only [hh]
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right (by positivity) hdrop) _

private lemma score_diff (hc : ∀ A, Fine n K A → row n K h A = c)
    (hm : m ≤ 0) (ha : Fine n K A) (hy : y ∈ U n \ A) (hx : x ∈ A) :
    score n K h m ((insert y A).erase x) ≤ score n K h m A - m * (5/3) := by
  have ht := ha.ins hy
  have hx' : x ∈ insert y A := mem_insert_of_mem hx
  have hy' : y ∈ insert y A := mem_insert_self _ _
  have e1 := rate_decomp ht.1 hx'
  have e2 := rate_decomp ht.1 hy'
  rw [erase_insert (mem_sdiff.mp hy).2] at e2
  have hu := (local_drop ht.1 hx').2.2.2
  have hl := small_drop ht.1 hy'
  have hd : total n ((insert y A).erase x) ≤ total n A + 5/3 := by
    linarith only [e1,e2,hu,hl,rpos n A y]
  rw [score_eq, score_eq, hc _ (ht.del hx'), hc _ ha]
  linarith only [mul_le_mul_of_nonpos_right hd hm]

private lemma anchor_contradiction (hr : RangeOK n K) (hk : 0 < K) (hu : K ≤ (U n).card)
    (hc : ∀ A, Fine n K A → row n K h A = c) (hs : Slope n K h (5/3))
    (hm : Minimum n K h m) (hm0 : m ≤ 0)
    (ha : Fine n K A) (hy : y ∈ U n \ A) (hz : shifted K h m A y = 0) : False := by
  have hother := sum_le_sum (s := A) (fun x hx => score_diff hc hm0 ha hy hx)
  rw [sum_const,nsmul_eq_mul] at hother
  have hlo : (1-m) * (5/3 * (K : ℚ) - 1/3) ≤ score n K h m A := by
    rw [score_eq, hc _ ha]
    linarith only [floor_c hr hk hu hc, mul_le_mul_of_nonpos_right (floor_fine hr ha) hm0]
  have hcard : (A.card : ℚ) = (K : ℚ) - 1 := by
    have : (A.card : ℚ) + 1 = K := by exact_mod_cast ha.2
    linarith
  have hcost := anchor_cost hs ha hy hz
  have havg := all_core hm ha hy hz
  rw [hcard] at hcost hother
  linarith only [hlo,hcost,havg,hother,hm0]

private theorem flux_pos (hr : RangeOK n K) (hk : 0 < K) (hu : K ≤ (U n).card)
    (hc : ∀ A, Fine n K A → row n K h A = c) (hs : Slope n K h (5/3))
    (ha : Fine n K A) (hi : i ∈ U n \ A) : 0 < flux K h A i := by
  by_contra! hbad
  let E := (rows n K).sigma fun B => U n \ B
  have hai : (⟨A,i⟩ : Σ _ : Cuts, ℕ) ∈ E :=
    mem_sigma.mpr ⟨(in_rows hk).mpr ha,hi⟩
  obtain ⟨⟨B,y⟩,hby,hmin⟩ := exists_min_image E (fun e => flux K h e.1 e.2) ⟨_,hai⟩
  obtain ⟨hb,hy⟩ := mem_sigma.mp hby
  have hm : Minimum n K h (flux K h B y) := by
    intro T ht j hj
    exact sub_nonneg.mpr (hmin ⟨T,j⟩ (mem_sigma.mpr ⟨(in_rows hk).mpr ht,hj⟩))
  exact anchor_contradiction hr hk hu hc hs hm ((hmin _ hai).trans hbad)
    ((in_rows hk).mp hb) hy (sub_self _)

private def edge (n K : ℕ) (h : Cuts → ℚ) (d : ℚ) (T : Cuts) (x : ℕ) : ℚ :=
  2 * W n T * flux K h (T.erase x) x / d

private lemma edge_nonneg {d : ℚ} (hd : 0 < d)
    (hf : ∀ A, Fine n K A → ∀ i ∈ U n \ A, 0 < flux K h A i)
    (ht : Wide n K T) (hx : x ∈ T) : 0 ≤ edge n K h d T x := by
  have he := hf _ (ht.del hx) x (mem_sdiff.mpr ⟨ht.1 hx,notMem_erase _ _⟩)
  have hp := wpos n T
  unfold edge
  positivity

private lemma edge_out (ht : Wide n K T) (hk : 0 < K) (h : Cuts → ℚ) (d : ℚ) :
    (∑ x ∈ T, edge n K h d T x) = W n T * (2*K) / d := by
  unfold edge
  rw [← sum_div, ← mul_sum, col ht hk]
  ring

private lemma edge_in (hc : ∀ A, Fine n K A → row n K h A = c)
    (ha : Fine n K A) (d : ℚ) :
    (∑ i ∈ U n \ A, edge n K h d (insert i A) i) = W n A * c / d := by
  unfold edge
  rw [← sum_div, ← hc A ha, row, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hw := weight_step (ha.ins hi).1 (mem_insert_self i A)
  rw [erase_insert (mem_sdiff.mp hi).2] at hw ⊢
  rw [← hw, mul_assoc]

/-- The common fine-row weight decides which level can send its full mass. -/
theorem normalized {n k K : ℕ} (he : K = n-k) (hk : 0 < K)
    (hu : K ≤ (U n).card) (hr : RangeOK n K) : UpFlow n k ∨ DownFlow n k := by
  have hk' : 0 < K := by omega
  have hkq : (0 : ℚ) < 2*K := by positivity
  obtain ⟨h,c,hc⟩ := potential hk' hu
  have hs := slope_bound hr hc
  have hf : ∀ A, Fine n K A → ∀ i ∈ U n \ A, 0 < flux K h A i :=
    fun _ ha _ hi => flux_pos hr hk' hu hc hs ha hi
  rcases le_total c (2*K : ℚ) with hlo | hhi
  · left
    refine ⟨edge n K h (2*K), ?_, ?_, ?_⟩
    · intro T ht ht' x hx
      exact edge_nonneg hkq hf ⟨ht,ht'.trans he.symm⟩ hx
    · intro T ht ht'
      rw [edge_out (show Wide n K T from ⟨ht,ht'.trans he.symm⟩) hk',
          mul_div_cancel_right₀ _ hkq.ne']
    · intro A ha ha'
      rw [edge_in hc ⟨ha,ha'.trans he.symm⟩, div_le_iff₀ hkq]
      exact mul_le_mul_of_nonneg_left hlo (wpos n A).le
  · right
    have hcpos := hkq.trans_le hhi
    refine ⟨edge n K h c, ?_, ?_, ?_⟩
    · intro T ht ht' x hx
      exact edge_nonneg hcpos hf ⟨ht,ht'.trans he.symm⟩ hx
    · intro T ht ht'
      rw [edge_out (show Wide n K T from ⟨ht,ht'.trans he.symm⟩) hk',div_le_iff₀ hcpos]
      exact mul_le_mul_of_nonneg_left hhi (wpos n T).le
    · intro A ha ha'
      rw [edge_in hc ⟨ha,ha'.trans he.symm⟩, mul_div_cancel_right₀ _ hcpos.ne']

end Fubini.Balance

/-!
## Matching and ranks for ordered partitions

The regular merging lemma, the counting lemmas, and the antichain assembly
in this section are taken from @wispiANt's reduction mo-515645.R1,
https://github.com/lefttosolve2/open-math-agents/pull/43653 .
We adapt its weighted Hall argument to finite supports and inequalities.
The quotient flow below uses missing cuts instead of electrical correction.
-/

namespace Fubini.Lift

lemma fiber_count_comp_perm {D K : Type*} [Fintype D] [DecidableEq K]
    (f : D → K) (e : Equiv.Perm D) (j : K) :
    (univ.filter fun i => f (e i) = j).card = (univ.filter fun i => f i = j).card := by
  classical
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    simpa using hi
  · intro i hi i' hi' he
    exact e.injective he
  · intro i hi
    exact ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩

lemma exists_perm_of_fiber_count_eq {D K : Type*} [Fintype D] [DecidableEq K]
    {f h : D → K}
    (hs : ∀ j, (univ.filter fun i => f i = j).card = (univ.filter fun i => h i = j).card) :
    ∃ e : Equiv.Perm D, ∀ i, f (e i) = h i := by
  classical
  let es (j : K) : {i // h i = j} ≃ {i // f i = j} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using (hs j).symm)
  refine ⟨(Equiv.sigmaFiberEquiv h).symm.trans
    ((Equiv.sigmaCongrRight es).trans (Equiv.sigmaFiberEquiv f)), ?_⟩
  intro i
  exact (es (h i) ⟨i, rfl⟩).2

lemma fiber_count_merge_congr {D K L : Type*} [Fintype D] [DecidableEq K] [DecidableEq L]
    {f h : D → K} (g : K → L)
    (hs : ∀ j, (univ.filter fun i => f i = j).card = (univ.filter fun i => h i = j).card)
    (j : L) :
    (univ.filter fun i => g (f i) = j).card = (univ.filter fun i => g (h i) = j).card := by
  obtain ⟨e, he⟩ := exists_perm_of_fiber_count_eq hs
  simpa only [Function.comp_apply, he] using (fiber_count_comp_perm (g ∘ f) e j).symm

lemma fiber_count_comp_eq_sum {D K L : Type*} [Fintype D] [Fintype K]
    [DecidableEq K] [DecidableEq L] (f : D → K) (g : K → L) (j : L) :
    (univ.filter fun i => g (f i) = j).card =
      ∑ k ∈ univ.filter (fun k => g k = j), (univ.filter fun i => f i = k).card := by
  classical
  have hmap (i : D) (hi : i ∈ univ.filter fun i => g (f i) = j) :
      f i ∈ univ.filter fun k => g k = j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun k hk => congrArg Finset.card ?_
  have hkg : g k = j := (Finset.mem_filter.mp hk).2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun hi => ⟨by rwa [hi], hi⟩⟩

lemma merge_preimage_count_eq {D K L : Type*}
    [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] [DecidableEq L]
    (g : K → L) (s : K → ℕ) {u v : D → L}
    (hs : ∀ j, (univ.filter fun i => u i = j).card = (univ.filter fun i => v i = j).card) :
    (univ.filter fun f : D → K =>
      (∀ j, (univ.filter fun i => f i = j).card = s j) ∧ g ∘ f = u).card =
    (univ.filter fun f : D → K =>
      (∀ j, (univ.filter fun i => f i = j).card = s j) ∧ g ∘ f = v).card := by
  classical
  obtain ⟨e, he⟩ := exists_perm_of_fiber_count_eq hs
  apply Finset.card_bij (fun f _ => f ∘ e)
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    refine ⟨fun j => (fiber_count_comp_perm f e j).trans (hf.1 j), ?_⟩
    funext i
    exact (congrFun hf.2 (e i)).trans (he i)
  · intro f hf f' hf' hff'
    funext i
    simpa only [Function.comp_apply,e.apply_symm_apply] using congrFun hff' (e.symm i)
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    refine ⟨f ∘ e.symm, ⟨fun j => (fiber_count_comp_perm f e.symm j).trans (hf.1 j), ?_⟩, ?_⟩
    · funext i
      have hu : u i = v (e.symm i) := by simpa only [e.apply_symm_apply] using he (e.symm i)
      exact (congrFun hf.2 (e.symm i)).trans hu.symm
    · funext i
      simp only [Function.comp_apply,e.symm_apply_apply]

open scoped Classical in
lemma regular_map_card_ratios {X Y : Type*} [DecidableEq Y]
    (U : Finset X) (V : Finset Y) (g : X → Y) (d : ℕ) (hd : 0 < d)
    (hmap : ∀ x ∈ U, g x ∈ V) (hreg : ∀ y ∈ V, (U.filter fun x => g x = y).card = d) :
    (∀ (A : Finset X) (B : Finset Y), A ⊆ U → B ⊆ V →
      (∀ x ∈ A, g x ∈ B) →
      (A.card : ℚ) / U.card ≤ (B.card : ℚ) / V.card) ∧
    (∀ (A : Finset Y) (B : Finset X), A ⊆ V → B ⊆ U →
      (∀ x ∈ U, g x ∈ A → x ∈ B) →
      (A.card : ℚ) / V.card ≤ (B.card : ℚ) / U.card) := by
  have hcard : U.card = d * V.card := le_antisymm
    (Finset.card_le_mul_card_image_of_maps_to hmap d fun y hy => (hreg y hy).le)
    (Finset.mul_card_image_le_card_of_maps_to hmap d fun y hy => (hreg y hy).ge)
  by_cases hV : 0 < V.card
  · have hVq : 0 < (V.card : ℚ) := by exact_mod_cast hV
    have hUq : 0 < (U.card : ℚ) := by
      rw [hcard, Nat.cast_mul]
      exact mul_pos (by exact_mod_cast hd) hVq
    constructor
    · intro A B hA hB hAB
      have hAB' : A.card ≤ d * B.card := Finset.card_le_mul_card_image_of_maps_to hAB d
        fun y hy => (Finset.card_le_card (Finset.filter_subset_filter _ hA)).trans
          (hreg y (hB hy)).le
      have hq : (A.card : ℚ) ≤ (d : ℚ) * B.card := by exact_mod_cast hAB'
      apply (div_le_div_iff₀ hUq hVq).mpr
      rw [hcard, Nat.cast_mul]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hq hVq.le
    · intro A B hA hB hAB
      let C := U.filter fun x => g x ∈ A
      have hCA : ∀ x ∈ C, g x ∈ A := fun x hx => (Finset.mem_filter.mp hx).2
      have hCB : C ⊆ B := fun x hx =>
        hAB x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
      have hreg' : ∀ y ∈ A, d ≤ (C.filter fun x => g x = y).card := by
        intro y hy
        have hcf : (C.filter fun x => g x = y) = U.filter fun x => g x = y := by
          ext x
          simp only [C, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hy⟩, h.2⟩⟩
        rw [hcf, hreg y (hA hy)]
      have hAB' : d * A.card ≤ B.card :=
        (Finset.mul_card_image_le_card_of_maps_to hCA d hreg').trans
          (Finset.card_le_card hCB)
      have hq : (d : ℚ) * A.card ≤ B.card := by exact_mod_cast hAB'
      apply (div_le_div_iff₀ hVq hUq).mpr
      rw [hcard, Nat.cast_mul]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hq hVq.le
  · have hv : V.card = 0 := by omega
    have hu : U.card = 0 := by simp [hcard, hv]
    simp only [hv, hu, Nat.cast_zero, div_zero, le_refl, implies_true, and_self]

lemma surjective_of_positive_fiber_counts {D K : Type*} [Fintype D] [DecidableEq K]
    (f : D → K) (hf : ∀ j, 0 < (univ.filter fun i => f i = j).card) :
    Function.Surjective f := by
  intro j
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (hf j)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

open scoped Classical in
lemma surjection_shape_transport {D K L : Type*}
    [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (g : K → L) (hg : Function.Surjective g) (s : K → ℕ) (t : L → ℕ)
    (hpush : ∀ j, ∑ k ∈ univ.filter (fun k => g k = j), s k = t j)
    (hs : ∃ f : {f : D → K // Function.Surjective f}, ∀ j,
      (univ.filter fun i => f.1 i = j).card = s j) :
    let X := {f : D → K // Function.Surjective f}
    let Y := {f : D → L // Function.Surjective f}
    let merge (f : X) : Y := ⟨g ∘ f.1, hg.comp f.2⟩
    let fine (f : X) : Prop := ∀ j, (univ.filter fun i => f.1 i = j).card = s j
    let coarse (f : Y) : Prop := ∀ j, (univ.filter fun i => f.1 i = j).card = t j
    (∀ (A : Finset X) (B : Finset Y), (∀ x ∈ A, merge x ∈ B) →
      ((A.filter fine).card : ℚ) / (univ.filter fine).card ≤
      ((B.filter coarse).card : ℚ) / (univ.filter coarse).card) ∧
    (∀ (A : Finset Y) (B : Finset X), (∀ y ∈ A, ∀ x, merge x = y → x ∈ B) →
      ((A.filter coarse).card : ℚ) / (univ.filter coarse).card ≤
      ((B.filter fine).card : ℚ) / (univ.filter fine).card) := by
  intro X Y merge fine coarse
  let U : Finset X := univ.filter fine
  let V : Finset Y := univ.filter coarse
  obtain ⟨f₀, hf₀⟩ := hs
  have hspos (j : K) : 0 < s j := by
    obtain ⟨i, hi⟩ := f₀.2 j
    rw [← hf₀ j]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have mapFine (f : X) (hf : fine f) : coarse (merge f) := by
    intro j
    change (univ.filter fun i => g (f.1 i) = j).card = t j
    rw [fiber_count_comp_eq_sum f.1 g j, ← hpush j]
    exact Finset.sum_congr rfl fun k _ => hf k
  have hmap (f : X) (hf : f ∈ U) : merge f ∈ V :=
    mem_filter.mpr ⟨mem_univ _, mapFine f (mem_filter.mp hf).2⟩
  let d := (U.filter fun f => merge f = merge f₀).card
  have hd : 0 < d := by
    exact Finset.card_pos.mpr ⟨f₀, mem_filter.mpr ⟨by simp [U, fine, hf₀], rfl⟩⟩
  have hraw (y : Y) : (U.filter fun f => merge f = y).card =
      (univ.filter fun f : D → K =>
        (∀ j, (univ.filter fun i => f i = j).card = s j) ∧ g ∘ f = y.1).card := by
    apply Finset.card_bij (fun f _ => f.1)
    · intro f hf
      simp only [U, fine, mem_filter, mem_univ, true_and] at hf ⊢
      exact ⟨hf.1, congrArg Subtype.val hf.2⟩
    · intro f _ f' _ hf
      exact Subtype.ext hf
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      have hfSurj := surjective_of_positive_fiber_counts f (fun j => (hf.1 j).symm ▸ hspos j)
      refine ⟨⟨f, hfSurj⟩, ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf.1⟩, Subtype.ext hf.2⟩
  have hreg (y : Y) (hy : y ∈ V) : (U.filter fun f => merge f = y).card = d := by
    rw [hraw y]
    dsimp only [d]
    rw [hraw]
    have hyc : coarse y := (mem_filter.mp hy).2
    have h0c : coarse (merge f₀) := mapFine f₀ hf₀
    exact merge_preimage_count_eq g s (fun j => (hyc j).trans (h0c j).symm)
  obtain ⟨hdown, hup⟩ := regular_map_card_ratios U V merge d hd hmap hreg
  constructor
  · intro A B hA
    apply hdown (A.filter fine) (B.filter coarse)
      (Finset.filter_subset_filter _ (subset_univ A))
      (Finset.filter_subset_filter _ (subset_univ B))
    intro x hx
    exact mem_filter.mpr ⟨hA x (mem_filter.mp hx).1, mapFine x (mem_filter.mp hx).2⟩
  · intro A B hA
    apply hup (A.filter coarse) (B.filter fine)
      (Finset.filter_subset_filter _ (subset_univ A))
      (Finset.filter_subset_filter _ (subset_univ B))
    intro x hx hxx
    exact mem_filter.mpr ⟨hA (merge x) (mem_filter.mp hxx).1 x rfl, (mem_filter.mp hx).2⟩

lemma exists_function_of_fiber_counts {D K : Type*}
    [Fintype D] [Fintype K] [DecidableEq K] (s : K → ℕ)
    (hs : ∑ j, s j = Fintype.card D) :
    ∃ f : D → K, ∀ j, (univ.filter fun i => f i = j).card = s j := by
  classical
  let e : D ≃ Σ j, Fin (s j) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hs])
  refine ⟨fun i => (e i).1, fun j => ?_⟩
  rw [← Fintype.card_fin (s j), ← Fintype.card_subtype]
  let fiber : {z : Σ j, Fin (s j) // z.1 = j} ≃ Fin (s j) :=
    { toFun := fun z => z.2 ▸ z.1.2
      invFun := fun a => ⟨⟨j, a⟩, rfl⟩
      left_inv := by rintro ⟨⟨i, a⟩, rfl⟩; rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr ((Equiv.subtypeEquiv e fun _ => Iff.rfl).trans fiber)

lemma fiber_word_card_mul_factorial {D K : Type*}
    [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] (f : D → K) :
    (univ.filter fun h : D → K =>
      ∀ j, (univ.filter fun i => h i = j).card = (univ.filter fun i => f i = j).card).card *
      (∏ j : K, ((univ.filter fun i => f i = j).card).factorial) =
    (Fintype.card D).factorial := by
  classical
  let W := {h : D → K // ∀ j,
    (univ.filter fun i => h i = j).card = (univ.filter fun i => f i = j).card}
  let P (h : W) := {e : Equiv.Perm D // f ∘ e = h.1}
  let w (e : Equiv.Perm D) : W := ⟨f ∘ e, fun j => fiber_count_comp_perm f e j⟩
  let total : Equiv.Perm D ≃ Σ h, P h :=
    { toFun := fun e => ⟨w e, ⟨e, rfl⟩⟩
      invFun := fun z => z.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨h, ⟨e, he⟩⟩
        have hh : w e = h := Subtype.ext he
        subst h
        rfl }
  have hc : Fintype.card (Equiv.Perm D) = ∑ h : W, Fintype.card (P h) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr total
  let stable := {p : Equiv.Perm D // f ∘ p = f}
  let S (j : K) := {i // f i = j}
  let restrict (e : stable) (j : K) : Equiv.Perm (S j) :=
    { toFun := fun i => ⟨e.1 i.1, (congrFun e.2 i.1).trans i.2⟩
      invFun := fun i => ⟨e.1.symm i.1, by
        have hp := congrFun e.2 (e.1.symm i.1)
        simpa only [Function.comp_apply, e.1.apply_symm_apply, i.2] using hp.symm⟩
      left_inv := fun i => Subtype.ext (e.1.symm_apply_apply i.1)
      right_inv := fun i => Subtype.ext (e.1.apply_symm_apply i.1) }
  let glue (es : ∀ j, Equiv.Perm (S j)) : stable :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight es).trans (Equiv.sigmaFiberEquiv f)),
      funext fun i => (es (f i) ⟨i, rfl⟩).2⟩
  let stableEquiv : stable ≃ ∀ j, Equiv.Perm (S j) :=
    { toFun := restrict
      invFun := glue
      left_inv := by
        intro e
        apply Subtype.ext
        apply Equiv.ext
        intro i
        rfl
      right_inv := by
        intro es
        funext j
        apply Equiv.ext
        rintro ⟨i, hi⟩
        change f i = j at hi
        subst j
        rfl }
  have hsum (h : W) : Fintype.card (P h) =
      ∏ j : K, ((univ.filter fun i => f i = j).card).factorial := by
    obtain ⟨e, he⟩ := exists_perm_of_fiber_count_eq (fun j => (h.2 j).symm)
    let translate : P h ≃ stable :=
      { toFun := fun p => ⟨e.symm.trans p.1, funext fun i =>
          (congrFun p.2 (e.symm i)).trans
            (by simpa only [e.apply_symm_apply] using (he (e.symm i)).symm)⟩
        invFun := fun p => ⟨e.trans p.1, funext fun i => (congrFun p.2 (e i)).trans (he i)⟩
        left_inv := by intro p; apply Subtype.ext; ext i; simp
        right_inv := by intro p; apply Subtype.ext; ext i; simp }
    rw [Fintype.card_congr translate, Fintype.card_congr stableEquiv, Fintype.card_pi]
    simp only [Fintype.card_perm, S, Fintype.card_subtype]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_subtype, W] at hc
  exact hc.symm

open scoped Classical in
lemma card_surjective_shape_mul_factorial (n k : ℕ) (s : Fin k → ℕ)
    (hs : ∀ j, 0 < s j) (hsum : ∑ j, s j = n) :
    (univ.filter fun f : {f : Fin n → Fin k // Function.Surjective f} =>
      ∀ j, (univ.filter fun i => f.1 i = j).card = s j).card *
      (∏ j, (s j).factorial) = n.factorial := by
  obtain ⟨f, hf⟩ := exists_function_of_fiber_counts (D := Fin n) s (by simpa using hsum)
  have heq : (univ.filter fun g : {g : Fin n → Fin k // Function.Surjective g} =>
      ∀ j, (univ.filter fun i => g.1 i = j).card = s j).card =
    (univ.filter fun g : Fin n → Fin k => ∀ j, (univ.filter fun i => g i = j).card = s j).card := by
    apply Finset.card_bij (fun g _ => g.1)
    · intro g hg
      simpa only [mem_filter, mem_univ, true_and] using (mem_filter.mp hg).2
    · intro g _ g' _ hgg'
      exact Subtype.ext hgg'
    · intro g hg
      have hg' := (mem_filter.mp hg).2
      let gs := surjective_of_positive_fiber_counts g fun j => (hg' j).symm ▸ hs j
      exact ⟨⟨g, gs⟩, mem_filter.mpr ⟨mem_univ _, hg'⟩, rfl⟩
  rw [heq]
  simpa only [hf, Fintype.card_fin] using fiber_word_card_mul_factorial f

end Fubini.Lift

namespace Fubini.Lift.PartitionRank

open scoped Classical in
lemma cardinal_surjections_step (n k : ℕ) :
    Fintype.card {f : Fin (n + 1) → Fin (k + 1) // Function.Surjective f} =
      (k + 1) * (Fintype.card {f : Fin n → Fin (k + 1) // Function.Surjective f} +
        Fintype.card {f : Fin n → Fin k // Function.Surjective f}) := by
  let W := {f : Fin (n + 1) → Fin (k + 1) // Function.Surjective f}
  let Old := {f : Fin n → Fin (k + 1) // Function.Surjective f}
  let New := {f : Fin n → Fin k // Function.Surjective f}
  let lastVal (f : W) := f.1 (Fin.last n)
  have piece (j : Fin (k + 1)) :
      Fintype.card {f : W // lastVal f = j} = Fintype.card Old + Fintype.card New := by
    let put (i : Fin k) : Fin (k + 1) := (finSuccAboveEquiv j i).1
    have put_ne i : put i ≠ j := (finSuccAboveEquiv j i).2
    have put_inj : Function.Injective put := fun _ _ h =>
      (finSuccAboveEquiv j).injective (Subtype.ext h)
    let step : Old ⊕ New → {f : W // lastVal f = j} :=
      fun f => match f with
      | .inl a =>
          ⟨⟨Fin.snoc a.1 j, fun t => by
            obtain ⟨i, hi⟩ := a.2 t
            exact ⟨i.castSucc, by simpa only [Fin.snoc_castSucc] using hi⟩⟩,
           by simpa only [lastVal] using
             (Fin.snoc_last (n := n) (α := fun _ => Fin (k + 1)) j a.1)⟩
      | .inr a =>
          ⟨⟨Fin.snoc (put ∘ a.1) j, fun t => by
            by_cases ht : t = j
            · exact ⟨Fin.last n, by simpa only [Fin.snoc_last] using ht.symm⟩
            · let u := (finSuccAboveEquiv j).symm ⟨t, ht⟩
              obtain ⟨i, hi⟩ := a.2 u
              refine ⟨i.castSucc, ?_⟩
              rw [Fin.snoc_castSucc, Function.comp_apply, hi]
              exact congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨t, ht⟩)⟩,
           by simpa only [lastVal] using
             (Fin.snoc_last (n := n) (α := fun _ => Fin (k + 1)) j (put ∘ a.1))⟩
    have step_inj : Function.Injective step := by
      intro a b h
      have eval (i : Fin n) : (step a).1.1 i.castSucc = (step b).1.1 i.castSucc :=
        congrArg (fun f : {f : W // lastVal f = j} => f.1.1 i.castSucc) h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have hab : a = b := Subtype.ext (funext fun i => by simpa [step] using eval i)
          exact congrArg Sum.inl hab
        | inr b =>
          obtain ⟨i, hi⟩ := a.2 j
          have he : a.1 i = put (b.1 i) := by simpa [step] using eval i
          exact ((put_ne _) (he ▸ hi)).elim
      | inr a =>
        cases b with
        | inl b =>
          obtain ⟨i, hi⟩ := b.2 j
          have he : put (a.1 i) = b.1 i := by simpa [step] using eval i
          exact ((put_ne _) (he.trans hi)).elim
        | inr b =>
          have hab : a = b := Subtype.ext (funext fun i => put_inj (by simpa [step] using eval i))
          exact congrArg Sum.inr hab
    have step_surj : Function.Surjective step := by
      intro f
      let a (i : Fin n) := f.1.1 i.castSucc
      have last_eq : f.1.1 (Fin.last n) = j := f.2
      have snoc_eq : Fin.snoc a j = f.1.1 := calc
        Fin.snoc a j = Fin.snoc a (f.1.1 (Fin.last n)) :=
          congrArg (fun t : Fin (k + 1) => Fin.snoc (α := fun _ => Fin (k + 1)) a t) last_eq.symm
        _ = f.1.1 := Fin.snoc_init_self f.1.1
      by_cases h : Function.Surjective a
      · exact ⟨Sum.inl ⟨a, h⟩, Subtype.ext (Subtype.ext snoc_eq)⟩
      · have hits (t : Fin (k + 1)) (ht : t ≠ j) : ∃ i, a i = t := by
          obtain ⟨i, hi⟩ := f.1.2 t
          have hilast : i ≠ Fin.last n := fun hlast => ht (hi.symm.trans (hlast ▸ last_eq))
          obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr hilast
          exact ⟨u, hi⟩
        have avoids (i : Fin n) : a i ≠ j := by
          intro he
          apply h
          intro t
          by_cases ht : t = j
          · exact ⟨i, he.trans ht.symm⟩
          · exact hits t ht
        let a' (i : Fin n) := (finSuccAboveEquiv j).symm ⟨a i, avoids i⟩
        have ha' : Function.Surjective a' := by
          intro t
          obtain ⟨i, hi⟩ := hits (put t) (put_ne t)
          refine ⟨i, (finSuccAboveEquiv j).injective ?_⟩
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext hi
        have back : put ∘ a' = a := by
          funext i
          exact congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨a i, avoids i⟩)
        refine ⟨Sum.inr ⟨a', ha'⟩, Subtype.ext (Subtype.ext ?_)⟩
        change Fin.snoc (put ∘ a') j = f.1.1
        rwa [back]
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.ofBijective step ⟨step_inj, step_surj⟩).symm
  change Fintype.card W = _
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv lastVal), Fintype.card_sigma]
  simp only [piece, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

open scoped Classical in
lemma cardinal_surjections (n k : ℕ) :
    Fintype.card {f : Fin n → Fin k // Function.Surjective f} =
      k.factorial * Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have h : Unique {f : Fin 0 → Fin 0 // Function.Surjective f} :=
        ⟨⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩⟩,
          fun f => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      let _ := h
      simp
    | succ k =>
      have h : IsEmpty {f : Fin 0 → Fin (k + 1) // Function.Surjective f} :=
        ⟨fun f => (f.2 0).elim fun i _ => Fin.elim0 i⟩
      let _ := h
      simp [Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      have h : IsEmpty {f : Fin (n + 1) → Fin 0 // Function.Surjective f} :=
        ⟨fun f => Fin.elim0 (f.1 0)⟩
      let _ := h
      simp [Nat.stirlingSecond_succ_zero]
    | succ k =>
      rw [cardinal_surjections_step, ih, ih, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

end Fubini.Lift.PartitionRank

namespace Fubini.Lift.SpernerRank

theorem scaled_stirling_succ (n k : ℕ) :
    (k + 1).factorial * Nat.stirlingSecond (n + 1) (k + 1) =
      (k + 1) * ((k + 1).factorial * Nat.stirlingSecond n (k + 1) +
        k.factorial * Nat.stirlingSecond n k) := by
  rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
  simp only [Nat.mul_add]
  ac_rfl

/-- A cross-product form of log-concavity for the ordered Stirling numbers. -/
theorem ordered_stirling_cross (n i j : ℕ) (hij : i ≤ j) :
    (i.factorial * Nat.stirlingSecond n i) *
        ((j + 1).factorial * Nat.stirlingSecond n (j + 1)) ≤
      ((i + 1).factorial * Nat.stirlingSecond n (i + 1)) *
        (j.factorial * Nat.stirlingSecond n j) := by
  induction n generalizing i j with
  | zero =>
      simp [Nat.stirlingSecond_zero_succ]
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hij
      · exact Nat.le_of_eq (Nat.mul_comm _ _)
      cases i with
      | zero =>
          simp [Nat.stirlingSecond_succ_zero]
      | succ i =>
          cases j with
          | zero => omega
          | succ j =>
              let f (k : ℕ) := k.factorial * Nat.stirlingSecond n k
              have h₁ : f (i+1) * f (j+2) ≤ f (i+2) * f (j+1) :=
                ih (i+1) (j+1) (by omega)
              have h₂ : f (i+1) * f (j+1) ≤ f (i+2) * f j :=
                ih (i+1) j (by omega)
              have h₃ : f i * f (j+2) ≤ f (i+1) * f (j+1) :=
                ih i (j+1) (by omega)
              have h₄ : f i * f (j+1) ≤ f (i+1) * f j :=
                ih i j (by omega)
              have hsum :
                  (f (i+1) + f i) * (f (j+2) + f (j+1)) ≤
                    (f (i+2) + f (i+1)) * (f (j+1) + f j) := by
                simp only [Nat.add_mul, Nat.mul_add]
                omega
              have hscale : (i+1) * (j+2) ≤ (i+2) * (j+1) := by
                calc
                  (i+1) * (j+2) = (i+1)*(j+1) + (i+1)  := by
                    change (i+1)*((j+1)+1) = _
                    rw [Nat.mul_add, Nat.mul_one]
                  _ ≤ (i+1)*(j+1) + (j+1) := Nat.add_le_add_left (by omega) _
                  _ = (i+2) * (j+1) := by
                    change _ = ((i+1)+1)*(j+1)
                    exact ((Nat.add_mul (i+1) 1 (j+1)).trans (by rw [Nat.one_mul])).symm
              simp only [scaled_stirling_succ]
              calc
                _ = ((i+1)*(j+2)) * ((f (i+1)+f i)*(f (j+2)+f (j+1))) := by unfold f; ac_rfl
                _ ≤ ((i+2)*(j+1)) * ((f (i+2)+f (i+1))*(f (j+1)+f j)) :=
                  Nat.mul_le_mul hscale hsum
                _ = _ := by unfold f; ac_rfl

/-- The number k! S(n,k) of ordered k-block partitions is unimodal in k. -/
theorem exists_ordered_stirling_mode (n : ℕ) (hn : 0 < n) :
    ∃ p ∈ Finset.Icc 1 n,
      (∀ i : ℕ, 1 ≤ i → i < p →
        i.factorial * Nat.stirlingSecond n i ≤
          (i + 1).factorial * Nat.stirlingSecond n (i + 1)) ∧
      (∀ i : ℕ, p ≤ i → i < n →
        (i + 1).factorial * Nat.stirlingSecond n (i + 1) ≤
          i.factorial * Nat.stirlingSecond n i) := by
  let f (k : ℕ) := k.factorial * Nat.stirlingSecond n k
  have hnonempty : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨Nat.le_refl _, hn⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) f hnonempty
  refine ⟨p, hp, ?_⟩
  change (∀ i : ℕ, 1 ≤ i → i < p → f i ≤ f (i + 1)) ∧
    (∀ i : ℕ, p ≤ i → i < n → f (i + 1) ≤ f i)
  obtain ⟨hp1, hpn⟩ := Finset.mem_Icc.mp hp
  have hcross (i j : ℕ) (hij : i ≤ j) : f i * f (j+1) ≤ f (i+1) * f j :=
    ordered_stirling_cross n i j hij
  by_cases hp₀ : f p = 0
  · constructor
    · intro i hi hip
      have hi_max : f i ≤ f p := hmax i (Finset.mem_Icc.mpr ⟨hi, by omega⟩)
      rw [hp₀] at hi_max
      exact Nat.le_trans hi_max (Nat.zero_le _)
    · intro i hip hin
      have hi_max : f (i+1) ≤ f p := hmax (i+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hp₀] at hi_max
      exact Nat.le_trans hi_max (Nat.zero_le _)
  have hp_pos : 0 < f p := Nat.pos_of_ne_zero hp₀
  constructor
  · intro i hi hip
    apply Nat.le_of_not_gt
    intro hdec
    have hp_prev : p - 1 + 1 = p := by omega
    have hc := hcross i (p-1) (by omega)
    rw [hp_prev] at hc
    have hlt := Nat.mul_lt_mul_of_pos_right hdec hp_pos
    have hle := Nat.mul_le_mul_left (f (i+1))
      (hmax (p-1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact (Nat.lt_irrefl _) (Nat.lt_of_lt_of_le hlt (Nat.le_trans hc hle))
  · intro i hip hin
    apply Nat.le_of_not_gt
    intro hinc
    have hc := hcross p i hip
    have hlt := Nat.mul_lt_mul_of_pos_left hinc hp_pos
    have hle := Nat.mul_le_mul_right (f i)
      (hmax (p+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact (Nat.lt_irrefl _) (Nat.lt_of_lt_of_le hlt (Nat.le_trans hc hle))

end Fubini.Lift.SpernerRank

namespace Fubini.Lift.PartitionAssembly

/-- Advance the bottom level by one. The only comparisons needed to preserve
cardinality are those between vertices in strictly different levels. -/
theorem pushLowest {α : Type*} [DecidableEq α]
    (rank : α → ℕ) (R : α → α → Prop)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {l top : ℕ} (hlt : l < top)
    (step : {x // rank x = l} ↪ {x // rank x = l + 1})
    (hstep : ∀ x, R (step x).val x.val)
    (A : Finset α)
    (hbound : ∀ x ∈ A, l ≤ rank x ∧ rank x ≤ top)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, rank y < rank x → ¬ R x y) :
    ∃ B : Finset α, B.card = A.card ∧
      (∀ x ∈ B, l + 1 ≤ rank x ∧ rank x ≤ top) ∧
      (∀ x ∈ B, ∀ y ∈ B, rank y < rank x → ¬ R x y) := by
  let f (x : α) : α :=
    if hx : rank x = l then (step ⟨x, hx⟩).val else x
  have hinj : Set.InjOn f ↑A := by
    intro x hx y hy hxy
    change x ∈ A at hx
    change y ∈ A at hy
    by_cases hxl : rank x = l <;> by_cases hyl : rank y = l
    · have hs : step ⟨x, hxl⟩ = step ⟨y, hyl⟩ :=
        Subtype.ext (by simpa [f, hxl, hyl] using hxy)
      exact congrArg Subtype.val (step.injective hs)
    · have hs : (step ⟨x, hxl⟩).val = y := by simpa [f, hxl, hyl] using hxy
      have hr : rank y = l + 1 := hs ▸ (step ⟨x, hxl⟩).property
      have hrel : R y x := hs ▸ hstep ⟨x, hxl⟩
      exact (hanti y hy x hx (by omega) hrel).elim
    · have hs : (step ⟨y, hyl⟩).val = x := by simpa [f, hxl, hyl] using hxy.symm
      have hr : rank x = l + 1 := hs ▸ (step ⟨y, hyl⟩).property
      have hrel : R x y := hs ▸ hstep ⟨y, hyl⟩
      exact (hanti x hx y hy (by omega) hrel).elim
    · simpa [f, hxl, hyl] using hxy
  refine ⟨A.image f, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    by_cases hul : rank u = l
    · simpa [f, hul, (step ⟨u, hul⟩).property] using
        (show l + 1 ≤ l + 1 ∧ l + 1 ≤ top from ⟨le_rfl, by omega⟩)
    · have h := hbound u hu
      simpa [f, hul] using
        (show l + 1 ≤ rank u ∧ rank u ≤ top from ⟨by omega, h.2⟩)
  · intro x hx y hy hlt hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    by_cases hul : rank u = l
    · have hrank : rank (f u) = l + 1 := by
        simpa [f, hul] using (step ⟨u, hul⟩).property
      have hother : l + 1 ≤ rank (f v) := by
        by_cases hvl : rank v = l
        · simp [f, hvl, (step ⟨v, hvl⟩).property]
        · have hvbound := (hbound v hv).1
          simpa [f, hvl] using (show l + 1 ≤ rank v by omega)
      omega
    · have hfu : f u = u := by simp [f, hul]
      rw [hfu] at hlt hxy
      by_cases hvl : rank v = l
      · have hfv : f v = (step ⟨v, hvl⟩).val := by simp [f, hvl]
        have hrv : rank (f v) = l + 1 := hfv.symm ▸ (step ⟨v, hvl⟩).property
        have hrel : R (f v) v := hfv.symm ▸ hstep ⟨v, hvl⟩
        exact hanti u hu v hv (by omega) (htrans hxy hrel)
      · have hfv : f v = v := by simp [f, hvl]
        rw [hfv] at hlt hxy
        exact hanti u hu v hv hlt hxy

theorem pushBelow {α : Type*} [DecidableEq α]
    (rank : α → ℕ) (R : α → α → Prop)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {r top : ℕ} (hrt : r ≤ top)
    (step : ∀ l < r, {x // rank x = l} ↪ {x // rank x = l + 1})
    (hstep : ∀ l hl x, R (step l hl x).val x.val)
    (A : Finset α)
    (hbound : ∀ x ∈ A, rank x ≤ top)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, rank y < rank x → ¬ R x y) :
    ∃ B : Finset α, B.card = A.card ∧
      (∀ x ∈ B, r ≤ rank x ∧ rank x ≤ top) ∧
      (∀ x ∈ B, ∀ y ∈ B, rank y < rank x → ¬ R x y) := by
  suffices h : ∀ k ≤ r, ∃ B : Finset α, B.card = A.card ∧
      (∀ x ∈ B, k ≤ rank x ∧ rank x ≤ top) ∧
      (∀ x ∈ B, ∀ y ∈ B, rank y < rank x → ¬ R x y) from h r le_rfl
  intro k
  induction k with
  | zero =>
      exact fun _ => ⟨A, rfl, fun x hx => ⟨Nat.zero_le _, hbound x hx⟩, hanti⟩
  | succ k ih =>
      intro hk
      obtain ⟨B, hcard, hbnd, hbanti⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
      have hkr : k < r := by omega
      obtain ⟨C, hccard, hcbnd, hcanti⟩ :=
        pushLowest rank R (fun h₁ h₂ => htrans h₁ h₂)
          (show k < top by omega) (step k hkr) (hstep k hkr) B hbnd hbanti
      exact ⟨C, hccard.trans hcard, hcbnd, hcanti⟩

/-- Push the lower ranks upwards and measure the upper ranks in reverse to
apply the same argument again. -/
theorem assembleAtRank {α : Type*} [DecidableEq α]
    (rank : α → ℕ) (R : α → α → Prop)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {r top : ℕ} (hrt : r ≤ top) (htop : ∀ x, rank x ≤ top)
    (up : ∀ l < r, {x // rank x = l} ↪ {x // rank x = l + 1})
    (hup : ∀ l hl x, R (up l hl x).val x.val)
    (down : ∀ l, r ≤ l → l < top → {x // rank x = l + 1} ↪ {x // rank x = l})
    (hdown : ∀ l hrl hlt x, R x.val (down l hrl hlt x).val)
    (A : Finset α)
    (hanti : ∀ x ∈ A, ∀ y ∈ A, rank y < rank x → ¬ R x y) :
    ∃ B : Finset α, B.card = A.card ∧ ∀ x ∈ B, rank x = r := by
  obtain ⟨B, hcard, hlevels, hBanti⟩ :=
    pushBelow rank R (fun h₁ h₂ => htrans h₁ h₂) hrt up hup A (fun x _ => htop x) hanti
  let revRank (x : α) := top - rank x
  let revR (x y : α) := R y x
  have hrevR : ∀ {x y z}, revR x y → revR y z → revR x z := by
    intro x y z hxy hyz
    exact htrans hyz hxy
  have hrevbound (x : α) (hx : x ∈ B) : revRank x ≤ top - r := by
    dsimp [revRank]
    have hx' := (hlevels x hx).1
    omega
  have hrevAnti : ∀ x ∈ B, ∀ y ∈ B, revRank y < revRank x → ¬ revR x y := by
    intro x hx y hy hxy
    change top - rank y < top - rank x at hxy
    exact hBanti y hy x hx (by omega)
  let revUp (l : ℕ) (hl : l < top - r) :
      {x // revRank x = l} ↪ {x // revRank x = l + 1} := by
    have hl' : r ≤ top - (l + 1) := by omega
    have ht' : top - (l + 1) < top := by omega
    let fromRev (x : {x // revRank x = l}) :
        {x // rank x = top - (l + 1) + 1} := ⟨x.val, by
          have hx := x.property
          change top - rank x.val = l at hx
          have hb := htop x.val
          omega⟩
    let toRev (x : {x // rank x = top - (l + 1)}) :
        {x // revRank x = l + 1} := ⟨x.val, by
          have hx := x.property
          change top - rank x.val = l + 1
          omega⟩
    refine ⟨fun x => toRev (down _ hl' ht' (fromRev x)), ?_⟩
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    have hys : down _ hl' ht' (fromRev x) = down _ hl' ht' (fromRev y) := Subtype.ext hval
    have hfrom : fromRev x = fromRev y := (down _ hl' ht').injective hys
    exact Subtype.ext (congrArg (fun z => z.val) hfrom)
  have hrevUp : ∀ l hl x, revR (revUp l hl x).val x.val := by
    intro l hl x
    have hx : top - rank x.val = l := x.property
    have hb := htop x.val
    exact hdown (top - (l + 1)) (by omega) (by omega) ⟨x.val, by omega⟩
  obtain ⟨C, hCcard, hClevels, _⟩ :=
    pushBelow revRank revR (fun h₁ h₂ => hrevR h₁ h₂) (r := top - r)
      (top := top - r) le_rfl revUp hrevUp B hrevbound hrevAnti
  refine ⟨C, hCcard.trans hcard, ?_⟩
  intro x hx
  obtain ⟨hle, hge⟩ := hClevels x hx
  dsimp [revRank] at hle hge
  have hb := htop x
  omega

end Fubini.Lift.PartitionAssembly

namespace Fubini.Lift

open Finset OMA.S_mo_515645

lemma refines_trans {n : ℕ} {x y z : OrderedPartition n}
    (hxy : Refines x y) (hyz : Refines y z) : Refines x z := by
  obtain ⟨g, hg, hgs, h₁⟩ := hxy
  obtain ⟨f, hf, hfs, h₂⟩ := hyz
  exact ⟨f ∘ g, hf.comp hg, hfs.comp hgs, fun i => by
    rw [Function.comp_apply, h₁ i, h₂ i]⟩

open scoped Classical in
lemma word_level_equiv {n k : ℕ} (hk : k ≤ n) :
    ∃ e : {f : Fin n → Fin k // Function.Surjective f} ≃
        {x : OrderedPartition n // x.1.val = k},
      ∀ f, (e f).1 = ⟨⟨k, Nat.lt_succ_of_le hk⟩, f⟩ := by
  let put (f : {f : Fin n → Fin k // Function.Surjective f}) :
      {x : OrderedPartition n // x.1.val = k} := ⟨⟨⟨k, by omega⟩, f⟩, rfl⟩
  have inj : Function.Injective put := by
    intro f g h
    have heq := (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
    exact eq_of_heq heq
  have surj : Function.Surjective put := by
    rintro ⟨⟨i, f⟩, hi⟩
    have he : i = (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) := Fin.ext hi
    subst i
    exact ⟨f, rfl⟩
  exact ⟨Equiv.ofBijective put ⟨inj, surj⟩, fun _ => rfl⟩

end Fubini.Lift
namespace Fubini.Lift.PartitionTransport

open Finset

open scoped Classical in
lemma weighted_hall {X Y S T : Type*} [Fintype Y]
    [DecidableEq S] [DecidableEq T]
    (shapeX : X → S) (shapeY : Y → T) [Fintype X]
    (I : Finset S) (J : Finset T)
    (hI : ∀ x, shapeX x ∈ I) (hJ : ∀ y, shapeY y ∈ J)
    (rel : X → Y → Prop) (f : S → T → ℚ)
    (nonneg : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ f i j)
    (rows : ∀ i ∈ I, ((univ.filter fun x => shapeX x = i).card : ℚ) ≤ ∑ j ∈ J, f i j)
    (cols : ∀ j ∈ J, ∑ i ∈ I, f i j ≤ ((univ.filter fun y => shapeY y = j).card : ℚ))
    (regular : ∀ i ∈ I, ∀ j ∈ J, 0 < f i j → ∀ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y, rel x y → y ∈ B) →
      ((A.filter fun x => shapeX x = i).card : ℚ) /
          ((univ.filter fun x => shapeX x = i).card : ℚ) ≤
      ((B.filter fun y => shapeY y = j).card : ℚ) /
          ((univ.filter fun y => shapeY y = j).card : ℚ)) :
    ∃ e : X ↪ Y, ∀ x, rel x (e x) := by
  let neighbors (x : X) := univ.filter (rel x)
  have hall : ∀ A : Finset X, A.card ≤ (A.biUnion neighbors).card := by
    intro A
    let B := A.biUnion neighbors
    let a (i : S) : ℚ := (A.filter fun x => shapeX x = i).card
    let b (j : T) : ℚ := (B.filter fun y => shapeY y = j).card
    let w (i : S) : ℚ := (univ.filter fun x => shapeX x = i).card
    let v (j : T) : ℚ := (univ.filter fun y => shapeY y = j).card
    have aw i : a i ≤ w i := by
      dsimp only [a, w]
      exact_mod_cast card_le_card (filter_subset_filter (fun x => shapeX x = i) (subset_univ A))
    have bv j : b j ≤ v j := by
      dsimp only [b, v]
      exact_mod_cast card_le_card (filter_subset_filter (fun y => shapeY y = j) (subset_univ B))
    have anz i : 0 ≤ a i := by dsimp [a]; positivity
    have bnz j : 0 ≤ b j := by dsimp [b]; positivity
    have vv j : 0 ≤ v j := by dsimp [v]; positivity
    have hca : (A.card : ℚ) = ∑ i ∈ I, a i := by
      dsimp only [a]
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise
        (s := A) (f := shapeX) (t := I) fun x _ => hI x)
    have hcb : (B.card : ℚ) = ∑ j ∈ J, b j := by
      dsimp only [b]
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise
        (s := B) (f := shapeY) (t := J) fun y _ => hJ y)
    have hratio i (hi : i ∈ I) j (hj : j ∈ J) : f i j * (a i / w i) ≤ f i j * (b j / v j) := by
      rcases (nonneg i hi j hj).eq_or_lt with hz | hp
      · rw [← hz]; simp
      · apply mul_le_mul_of_nonneg_left _ (nonneg i hi j hj)
        exact regular i hi j hj hp A B fun x hx y hy =>
          mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
    have hleft i (hi : i ∈ I) : a i ≤ ∑ j ∈ J, f i j * (a i / w i) := by
      rw [← sum_mul]
      by_cases he : w i = 0
      · have ha : a i = 0 := le_antisymm (he ▸ aw i) (anz i)
        simp [ha]
      · calc
          a i = w i * (a i / w i) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (rows i hi)
            (div_nonneg (anz i) ((anz i).trans (aw i)))
    have hright j (hj : j ∈ J) : ∑ i ∈ I, f i j * (b j / v j) ≤ b j := by
      rw [← sum_mul]
      by_cases he : v j = 0
      · simp [he, bnz j]
      · calc
          _ ≤ v j * (b j / v j) :=
            mul_le_mul_of_nonneg_right (cols j hj) (div_nonneg (bnz j) (vv j))
          _ = b j := by field_simp
    have hc : (A.card : ℚ) ≤ B.card := calc
      (A.card : ℚ) = ∑ i ∈ I, a i := hca
      _ ≤ ∑ i ∈ I, ∑ j ∈ J, f i j * (a i / w i) :=
        sum_le_sum fun i hi => hleft i hi
      _ ≤ ∑ i ∈ I, ∑ j ∈ J, f i j * (b j / v j) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => hratio i hi j hj
      _ = ∑ j ∈ J, ∑ i ∈ I, f i j * (b j / v j) := sum_comm
      _ ≤ ∑ j ∈ J, b j := sum_le_sum fun j hj => hright j hj
      _ = B.card := hcb.symm
    exact_mod_cast hc
  obtain ⟨e, he, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hall
  exact ⟨⟨e, he⟩, fun x => (mem_filter.mp (hm x)).2⟩

end Fubini.Lift.PartitionTransport


namespace Fubini.Lift

open scoped Classical
open Finset

variable {n k l : ℕ}

abbrev Word (n k : ℕ) := {f : Fin n → Fin k // Function.Surjective f}

def layer (n k : ℕ) : Finset Cuts :=
  ((U n).powerset).filter fun T => T.card + k = n

lemma in_layer {T : Cuts} : T ∈ layer n k ↔ T ⊆ U n ∧ T.card + k = n := by
  simp [layer]

lemma ends_bounds {S : Cuts} {x : ℕ} (hx : x ∈ ends n S) : 0 < x ∧ x ≤ n :=
  mem_Icc.mp (mem_sdiff.mp hx).1

lemma last_end {S : Cuts} (hs : S ⊆ U n) (hn : 0 < n) : n ∈ ends n S :=
  mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hn, le_rfl⟩, fun h => lt_irrefl _ (mem_Ico.mp (hs h)).2⟩

lemma ends_card {S : Cuts} (hs : S ∈ layer n k) : (ends n S).card = k := by
  obtain ⟨hs, ht⟩ := in_layer.mp hs
  have sub : S ⊆ Icc 1 n := fun j hj => mem_Icc.mpr
    ⟨(mem_Ico.mp (hs hj)).1, (mem_Ico.mp (hs hj)).2.le⟩
  rw [ends, card_sdiff_of_subset sub, Nat.card_Icc]
  omega

/-- The cumulative word sizes are the retained right endpoints. -/
def cumul (f : Word n k) (j : Fin k) : ℕ :=
  (univ.filter fun i => f.1 i ≤ j).card

def shape (f : Word n k) : Cuts := Icc 1 n \ univ.image (cumul f)

lemma cumul_bounds (f : Word n k) (j : Fin k) : cumul f j ∈ Icc 1 n := by
  obtain ⟨i, hi⟩ := f.2 j
  exact mem_Icc.mpr ⟨card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi.le⟩⟩,
    (card_le_univ _).trans (Fintype.card_fin n).le⟩

lemma cumul_strict (f : Word n k) : StrictMono (cumul f) := by
  intro i j hij
  obtain ⟨p, hp⟩ := f.2 j
  apply card_lt_card
  refine ⟨fun q hq => ?_, fun h => ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2.trans hij.le⟩
  · exact hij.not_ge (hp ▸ (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ p, hp.le⟩))).2)

lemma cumul_sub (f : Word n k) : univ.image (cumul f) ⊆ Icc 1 n := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact cumul_bounds f i

lemma ends_shape (f : Word n k) : ends n (shape f) = univ.image (cumul f) := by
  exact Finset.sdiff_sdiff_eq_self (cumul_sub f)

lemma shape_mem (hn : 0 < n) (f : Word n k) : shape f ∈ layer n k := by
  have hk := (f.1 ⟨0, hn⟩).isLt
  have last : n ∈ univ.image (cumul f) := by
    let j : Fin k := ⟨k - 1, by omega⟩
    have hj : ∀ i, f.1 i ≤ j := by intro i; change (f.1 i).val ≤ k - 1; omega
    exact mem_image.mpr ⟨j, mem_univ _, by simp [cumul, hj]⟩
  apply in_layer.mpr
  constructor
  · intro p hp
    obtain ⟨h, hm⟩ := mem_sdiff.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    exact mem_Ico.mpr ⟨h₁, lt_of_le_of_ne h₂ (fun he => hm (he ▸ last))⟩
  · have ht := card_le_card (cumul_sub f)
    rw [card_image_of_injective _ (cumul_strict f).injective, card_univ, Fintype.card_fin,
      Nat.card_Icc] at ht
    rw [shape, card_sdiff_of_subset (cumul_sub f), card_image_of_injective _
      (cumul_strict f).injective, card_univ, Fintype.card_fin, Nat.card_Icc]
    omega

variable {S T : Cuts}

def edge (hs : S ∈ layer n k) : Fin k ↪o ℕ :=
  (ends n S).orderEmbOfFin (ends_card hs)

lemma edge_mem (hs : S ∈ layer n k) (i : Fin k) : edge hs i ∈ ends n S :=
  orderEmbOfFin_mem _ _ _

lemma edge_surj (hs : S ∈ layer n k) {e : ℕ} (he : e ∈ ends n S) :
    ∃ i, edge hs i = e := by
  change e ∈ Set.range (edge hs)
  rwa [edge, range_orderEmbOfFin]

lemma shape_iff (hs : S ∈ layer n k) (f : Word n k) :
    shape f = S ↔ cumul f = edge hs := by
  constructor
  · intro hf
    apply orderEmbOfFin_unique _ _ (cumul_strict f)
    intro j
    rw [← hf, ends_shape]
    exact mem_image_of_mem _ (mem_univ _)
  · intro h
    have sub : S ⊆ Icc 1 n := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp ((in_layer.mp hs).1 hi)
      exact mem_Icc.mpr ⟨h₁,h₂.le⟩
    rw [shape, h, edge, image_orderEmbOfFin_univ]
    exact Finset.sdiff_sdiff_eq_self sub

/-- The unique nondecreasing word with the prescribed endpoints. -/
noncomputable def pick (hs : S ∈ layer n k) (p : Fin n) : Fin k :=
  (univ.filter fun j => p.val < edge hs j).min' (by
    obtain ⟨j, hj⟩ := edge_surj hs (last_end (in_layer.mp hs).1 (Nat.zero_lt_of_lt p.isLt))
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj.symm ▸ p.isLt⟩⟩)

lemma pick_le (hs : S ∈ layer n k) (p : Fin n) (j : Fin k) :
    pick hs p ≤ j ↔ p.val < edge hs j := by
  constructor
  · intro h
    have hx : pick hs p ∈ (univ.filter fun i => p.val < edge hs i) := min'_mem _ _
    exact lt_of_lt_of_le (mem_filter.mp hx).2 ((edge hs).monotone h)
  · intro h
    exact min'_le _ j (mem_filter.mpr ⟨mem_univ _, h⟩)

def rightPos (hs : S ∈ layer n k) (j : Fin k) : Fin n :=
  ⟨edge hs j - 1, by have h := ends_bounds (edge_mem hs j); omega⟩

lemma right_le (hs : S ∈ layer n k) (j : Fin k) (p : Fin n) :
    p ≤ rightPos hs j ↔ p.val < edge hs j := by
  change p.val ≤ edge hs j - 1 ↔ _
  have h := ends_bounds (edge_mem hs j)
  omega

lemma pick_mono (hs : S ∈ layer n k) : Monotone (pick hs) := by
  intro p q hpq
  rw [pick_le]
  exact lt_of_le_of_lt hpq ((pick_le hs q _).mp le_rfl)

lemma pick_right (hs : S ∈ layer n k) (j : Fin k) : pick hs (rightPos hs j) = j := by
  have hj := ends_bounds (edge_mem hs j)
  apply le_antisymm
  · exact (pick_le hs _ _).mpr ((right_le hs _ _).mp le_rfl)
  · apply (edge hs).le_iff_le.mp
    have h := (pick_le hs (rightPos hs j) _).mp le_rfl
    change edge hs j - 1 < _ at h
    omega

noncomputable def canonical (hs : S ∈ layer n k) : Word n k :=
  ⟨pick hs, fun j => ⟨rightPos hs j, pick_right hs j⟩⟩

lemma canonical_cumul (hs : S ∈ layer n k) : cumul (canonical hs) = edge hs := by
  funext j
  have he : (univ.filter fun p => (canonical hs).val p ≤ j) = Iic (rightPos hs j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iic, canonical, pick_le, right_le]
  have h := ends_bounds (edge_mem hs j)
  rw [cumul, he, Fin.card_Iic, rightPos]
  simp only
  omega

def mult (f : Word n k) (j : Fin k) : ℕ :=
  (univ.filter fun i => f.val i = j).card

lemma pick_fiber (hs : S ∈ layer n k) (p : Fin n) (j : Fin k) :
    pick hs p = j ↔ p.val ∈ Ico ((range (edge hs j) \ S).sup id) (edge hs j) := by
  rw [mem_Ico]
  constructor
  · intro eq
    refine ⟨Finset.sup_le ?_, (pick_le hs p j).mp eq.le⟩
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    have hl := mem_range.mp h₁
    change x ≤ p.val
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · exact Nat.zero_le _
    have hxn := hl.le.trans (ends_bounds (edge_mem hs j)).2
    obtain ⟨i, rfl⟩ := edge_surj hs (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hpos, hxn⟩,h₂⟩)
    by_contra! h
    have hi := (pick_le hs p i).mpr h
    exact ((edge hs).lt_iff_lt.mp hl).not_ge (eq ▸ hi)
  · rintro ⟨h₁,h₂⟩
    refine le_antisymm ((pick_le hs p j).mpr h₂) (le_of_not_gt ?_)
    intro h
    have hx : edge hs (pick hs p) ∈ range (edge hs j) \ S :=
      mem_sdiff.mpr ⟨mem_range.mpr ((edge hs).strictMono h),
        (mem_sdiff.mp (edge_mem hs (pick hs p))).2⟩
    exact ((pick_le hs p _).mp le_rfl).not_ge ((Finset.le_sup (f := id) hx).trans h₁)

lemma canonical_mult (hs : S ∈ layer n k) (j : Fin k) :
    mult (canonical hs) j = dl S (edge hs j) := by
  rw [mult, dl, ← Nat.card_Ico]
  apply card_bij (fun p _ => p.val)
  · intro p hp
    exact (pick_fiber hs p j).mp (mem_filter.mp hp).2
  · intro p _ q _ h
    exact Fin.ext h
  · intro i hi
    have h := (mem_Ico.mp hi).2.trans_le (ends_bounds (edge_mem hs j)).2
    exact ⟨⟨i,h⟩, mem_filter.mpr ⟨mem_univ _, (pick_fiber hs _ j).mpr hi⟩, rfl⟩

lemma cumul_sum (f : Word n k) (j : Fin k) :
    cumul f j = ∑ i ∈ Iic j, mult f i := by
  simp only [cumul, mult, sum_card_fiberwise_eq_card_filter, mem_Iic]

lemma cumul_iff (f g : Word n k) :
    cumul f = cumul g ↔ ∀ j, mult f j = mult g j := by
  constructor
  · intro eq j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have h := congrFun eq j
      have he : Iic j = insert j (Iio j) := by
        ext i
        simp [le_iff_lt_or_eq, or_comm]
      rw [cumul_sum, cumul_sum, he, sum_insert (by simp), sum_insert (by simp)] at h
      have h' := sum_congr (s₁ := Iio j) (s₂ := Iio j) rfl
        (fun i hi => ih i (mem_Iio.mp hi))
      exact Nat.add_right_cancel (h.trans (congrArg _ h'.symm))
  · intro eq
    funext j
    rw [cumul_sum, cumul_sum]
    exact sum_congr rfl fun i _ => eq i

lemma shape_mult_iff (hs : S ∈ layer n k) (f : Word n k) :
    shape f = S ↔ ∀ i, (univ.filter fun j => f.1 j = i).card = mult (canonical hs) i := by
  rw [shape_iff hs, ← canonical_cumul hs, cumul_iff]
  rfl

lemma shape_weight (hs : S ∈ layer n k) :
    ((univ.filter fun f : Word n k => shape f = S).card : ℚ) = W n S := by
  let m := mult (canonical hs)
  have pos (j) : 0 < m j := by
    obtain ⟨p,hp⟩ := (canonical hs).property j
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  have total : ∑ j, m j = n := by
    have h := Finset.card_eq_sum_card_fiberwise
        (s := (univ : Finset (Fin n))) (f := (canonical hs).val)
        (t := (univ : Finset (Fin k))) fun i _ => mem_univ _
    simpa only [m, mult, card_univ, Fintype.card_fin] using h.symm
  have hc := card_surjective_shape_mul_factorial n k m pos total
  have hc' :
      (univ.filter fun f : Word n k => shape f = S).card *
        (∏ j, (m j).factorial) = n.factorial := by
    simpa only [shape_mult_iff hs, m] using hc
  have he : univ.image (edge hs) = ends n S := image_orderEmbOfFin_univ _ _
  have he' : (∏ j, (m j).factorial : ℕ) = ∏ i ∈ ends n S, (dl S i).factorial := by
    calc
      _ = ∏ i ∈ univ.image (edge hs), (dl S i).factorial := by
        rw [prod_image (edge hs).injective.injOn]
        exact prod_congr rfl fun j _ => congrArg _ (canonical_mult hs j)
      _ = _ := by rw [he]
  rw [he'] at hc'
  rw [W, eq_div_iff (by positivity)]
  exact_mod_cast hc'

/-- A coarser shape with retained endpoints contained in those of the finer
shape gives a monotone merging map. -/
lemma merge_canonical (hs : S ∈ layer n k) (ht : T ∈ layer n l) (hTS : T ⊆ S) :
    ∃ g : Fin l → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ j, ∑ i ∈ univ.filter (fun i => g i = j), mult (canonical ht) i =
        mult (canonical hs) j := by
  let g := pick hs ∘ rightPos ht
  have hm : Monotone g := by
    apply (pick_mono hs).comp
    intro i j hij
    exact Nat.sub_le_sub_right ((edge ht).monotone hij) _
  have he (p : Fin n) : g (pick ht p) = pick hs p := by
    apply le_antisymm
    · have hmem := mem_sdiff.mp (edge_mem hs (pick hs p))
      obtain ⟨i, hi⟩ := edge_surj ht
        (mem_sdiff.mpr ⟨hmem.1, fun h => hmem.2 (hTS h)⟩)
      have hp : pick ht p ≤ i := (pick_le ht p i).mpr
        (hi.symm ▸ (pick_le hs p _).mp le_rfl)
      have he' : rightPos ht i = rightPos hs (pick hs p) :=
        Fin.ext (congrArg (fun x => x - 1) hi)
      have hg : g i = pick hs p := by
        rw [show g i = pick hs (rightPos ht i) from rfl, he', pick_right]
      exact (hm hp).trans hg.le
    · exact pick_mono hs ((right_le ht _ _).mpr ((pick_le ht p _).mp le_rfl))
  have surj : Function.Surjective g := by
    intro j
    exact ⟨pick ht (rightPos hs j), (he _).trans (pick_right hs j)⟩
  refine ⟨g, hm, surj, fun j => ?_⟩
  unfold mult
  rw [← fiber_count_comp_eq_sum]
  apply congrArg Finset.card
  ext p
  rw [mem_filter, mem_filter]
  change (p ∈ univ ∧ g (pick ht p) = j) ↔ p ∈ univ ∧ pick hs p = j
  rw [he]

def below (v : Word n l) (u : Word n k) : Prop :=
  ∃ g : Fin l → Fin k, Monotone g ∧ Function.Surjective g ∧
    ∀ i, g (v.1 i) = u.1 i

lemma transfer (hs : S ∈ layer n k) (ht : T ∈ layer n l) (hTS : T ⊆ S) :
    (∀ (A : Finset (Word n k)) (B : Finset (Word n l)),
      (∀ u ∈ A, ∀ v, below v u → v ∈ B) →
      ((A.filter fun u => shape u = S).card : ℚ) /
        (univ.filter fun u : Word n k => shape u = S).card ≤
      ((B.filter fun v => shape v = T).card : ℚ) /
        (univ.filter fun v : Word n l => shape v = T).card) ∧
    (∀ (A : Finset (Word n l)) (B : Finset (Word n k)),
      (∀ v ∈ A, ∀ u, below v u → u ∈ B) →
      ((A.filter fun v => shape v = T).card : ℚ) /
        (univ.filter fun v : Word n l => shape v = T).card ≤
      ((B.filter fun u => shape u = S).card : ℚ) /
        (univ.filter fun u : Word n k => shape u = S).card) := by
  obtain ⟨g, hmono, hsurj, hpush⟩ := merge_canonical hs ht hTS
  obtain ⟨hd, hu⟩ := surjection_shape_transport g hsurj (mult (canonical ht))
    (mult (canonical hs)) hpush ⟨canonical ht, fun _ => rfl⟩
  constructor
  · intro A B hAB
    have h := hu A B fun u ha v heq => hAB u ha v
      ⟨g, hmono, hsurj, fun i => congrFun (congrArg Subtype.val heq) i⟩
    convert h using 3 <;> apply congrArg Finset.card <;> ext z <;>
      simp only [mem_filter, mem_univ, true_and, shape_mult_iff hs, shape_mult_iff ht]
  · intro A B hAB
    have h := hd A B fun v hv =>
      hAB v hv ⟨g ∘ v.val, hsurj.comp v.property⟩ ⟨g, hmono, hsurj, fun _ => rfl⟩
    convert h using 3 <;> apply congrArg Finset.card <;> ext z <;>
      simp only [mem_filter, mem_univ, true_and, shape_mult_iff hs, shape_mult_iff ht]

end Fubini.Lift

namespace Fubini.Lift

open scoped Classical
open Finset

variable {n k : ℕ} {T A : Cuts}

def mass (F : Cuts → ℕ → ℚ) (T A : Cuts) : ℚ :=
  ∑ i ∈ T, if T.erase i = A then F T i else 0

lemma mass_nonneg (F : Cuts → ℕ → ℚ) (T A : Cuts)
    (h : ∀ i ∈ T, 0 ≤ F T i) : 0 ≤ mass F T A := by
  apply sum_nonneg
  intro i hi
  split
  · exact h i hi
  · exact le_rfl

lemma mass_support (F : Cuts → ℕ → ℚ) (h : 0 < mass F T A) : A ⊆ T := by
  by_contra hs
  have h0 : mass F T A = 0 := by
    apply sum_eq_zero
    intro i _
    rw [if_neg]
    rintro rfl
    exact hs (erase_subset _ _)
  exact h.ne' h0

lemma mass_row (F : Cuts → ℕ → ℚ) (ht : T ∈ layer n k) :
    ∑ A ∈ layer n (k+1), mass F T A = ∑ i ∈ T, F T i := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨ht, hc⟩ := in_layer.mp ht
  have he : T.erase i ∈ layer n (k+1) := in_layer.mpr
    ⟨(erase_subset _ _).trans ht, by have := card_erase_add_one hi; omega⟩
  rw [sum_ite_eq, if_pos he]

lemma mass_alt (F : Cuts → ℕ → ℚ) (ht : T ⊆ U n) (A : Cuts) :
    mass F T A = ∑ i ∈ U n \ A, if insert i A = T then F T i else 0 := by
  unfold mass
  rw [← sum_filter, ← sum_filter]
  apply sum_congr _ (fun i _ => rfl)
  ext i
  simp only [mem_filter, mem_sdiff]
  constructor
  · rintro ⟨hi, rfl⟩
    exact ⟨⟨ht hi, notMem_erase _ _⟩, insert_erase hi⟩
  · rintro ⟨⟨_, hi⟩, rfl⟩
    exact ⟨mem_insert_self _ _, erase_insert hi⟩

lemma mass_column (F : Cuts → ℕ → ℚ) (ha : A ∈ layer n (k+1)) :
    ∑ T ∈ layer n k, mass F T A = ∑ i ∈ U n \ A, F (insert i A) i := by
  calc
    _ = ∑ T ∈ layer n k, ∑ i ∈ U n \ A, if insert i A = T then F T i else 0 :=
      sum_congr rfl fun T ht => mass_alt F (in_layer.mp ht).1 A
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hi, hi'⟩ := mem_sdiff.mp hi
      obtain ⟨ha, hc⟩ := in_layer.mp ha
      have he : insert i A ∈ layer n k :=
        in_layer.mpr ⟨insert_subset hi ha, by rw [card_insert_of_notMem hi']; omega⟩
      rw [sum_ite_eq, if_pos he]

lemma match_up (hn : 0 < n) (h : UpFlow n k) :
    ∃ f : Word n k ↪ Word n (k+1), ∀ u, below (f u) u := by
  obtain ⟨F, h0, hrow, hcol⟩ := h
  apply PartitionTransport.weighted_hall shape shape (layer n k) (layer n (k+1))
    (shape_mem hn) (shape_mem hn) (fun u v => below v u) (mass F)
  · intro T ht A _
    obtain ⟨ht, hc⟩ := in_layer.mp ht
    exact mass_nonneg F T A (h0 T ht (by omega))
  · intro T ht
    rw [shape_weight ht, mass_row F ht]
    obtain ⟨ht, hc⟩ := in_layer.mp ht
    exact hrow T ht (by omega)
  · intro A ha
    rw [shape_weight ha, mass_column F ha]
    obtain ⟨ha, hc⟩ := in_layer.mp ha
    exact hcol A ha (by omega)
  · intro T ht A ha hp
    exact (transfer ht ha (mass_support F hp)).1

lemma match_down (hn : 0 < n) (h : DownFlow n k) :
    ∃ f : Word n (k+1) ↪ Word n k, ∀ v, below v (f v) := by
  obtain ⟨F, h0, hrow, hcol⟩ := h
  apply PartitionTransport.weighted_hall shape shape (layer n (k+1)) (layer n k)
    (shape_mem hn) (shape_mem hn) below (fun A T => mass F T A)
  · intro A _ T ht
    obtain ⟨ht, hc⟩ := in_layer.mp ht
    exact mass_nonneg F T A (h0 T ht (by omega))
  · intro A ha
    rw [shape_weight ha, mass_column F ha]
    obtain ⟨ha, hc⟩ := in_layer.mp ha
    exact hcol A ha (by omega)
  · intro T ht
    rw [shape_weight ht, mass_row F ht]
    obtain ⟨ht, hc⟩ := in_layer.mp ht
    exact hrow T ht (by omega)
  · intro A ha T ht hp
    exact (transfer ht ha (mass_support F hp)).2

end Fubini.Lift

namespace Fubini.Lift

open scoped Classical
open Finset OMA.S_mo_515645

lemma invert_embedding {X Y : Type*} [Fintype X] [Fintype Y] (e : Y ↪ X)
    (h : Fintype.card X ≤ Fintype.card Y) : ∃ f : X ↪ Y, ∀ x, e (f x) = x := by
  have hb := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨e.injective, le_antisymm (Fintype.card_le_of_embedding e) h⟩
  let t : Y ≃ X := Equiv.ofBijective e hb
  exact ⟨t.symm.toEmbedding, t.apply_symm_apply⟩

abbrev HasFlows := ∀ n k : ℕ, 0 < k → k < n → UpFlow n k ∨ DownFlow n k

lemma word_match_up (h : HasFlows) (n k : ℕ) (hk : k < n)
    (hsize : k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1)) :
    ∃ f : Word n k ↪ Word n (k + 1), ∀ u, below (f u) u := by
  have hn : 0 < n := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · have noWords (u : Word n 0) : False := Fin.elim0 (u.val ⟨0, hn⟩)
    exact ⟨⟨fun u => (noWords u).elim, fun u => (noWords u).elim⟩, fun u => (noWords u).elim⟩
  rcases h n k hk₀ hk with hu | hd
  · exact match_up hn hu
  obtain ⟨e,he⟩ := match_down hn hd
  rw [← PartitionRank.cardinal_surjections, ← PartitionRank.cardinal_surjections] at hsize
  obtain ⟨f,hf⟩ := invert_embedding e hsize
  exact ⟨f, fun u => by simpa only [hf u] using he (f u)⟩

lemma word_match_down (h : HasFlows) (n k : ℕ) (hk₀ : 0 < k) (hk : k < n)
    (hsize : (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k) :
    ∃ f : Word n (k + 1) ↪ Word n k, ∀ v, below v (f v) := by
  have hn : 0 < n := by omega
  rcases h n k hk₀ hk with hu | hd
  · obtain ⟨e,he⟩ := match_up hn hu
    rw [← PartitionRank.cardinal_surjections, ← PartitionRank.cardinal_surjections] at hsize
    obtain ⟨f,hf⟩ := invert_embedding e hsize
    exact ⟨f, fun v => by simpa only [hf v] using he (f v)⟩
  · exact match_down hn hd

/- Conclude by the rank assembly from @wispiANt, mo-515645.R1. -/
open scoped Classical in
lemma ranked_match_up (h : HasFlows) {n k : ℕ} (hk : k < n)
    (hsize : k.factorial * Nat.stirlingSecond n k ≤ (k + 1).factorial * Nat.stirlingSecond n (k + 1)) :
    ∃ e : {x : OrderedPartition n // x.1.val = k} ↪
          {x : OrderedPartition n // x.1.val = k + 1},
      ∀ x, Refines (e x).val x.val := by
  obtain ⟨eC, hC⟩ := word_level_equiv (Nat.le_of_lt hk)
  obtain ⟨eD, hD⟩ := word_level_equiv (Nat.succ_le_of_lt hk)
  obtain ⟨f, hf⟩ := word_match_up h n k hk hsize
  refine ⟨(eC.symm.toEmbedding.trans f).trans eD.toEmbedding, ?_⟩
  intro x
  change Refines (eD (f (eC.symm x))).val x.val
  rw [← eC.apply_symm_apply x, hC, hD]
  simpa only [Refines, below, Equiv.symm_apply_apply] using hf (eC.symm x)

open scoped Classical in
lemma ranked_match_down (h : HasFlows) {n k : ℕ} (hk₀ : 0 < k) (hk : k < n)
    (hsize : (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k) :
    ∃ e : {x : OrderedPartition n // x.1.val = k + 1} ↪
          {x : OrderedPartition n // x.1.val = k},
      ∀ x, Refines x.val (e x).val := by
  obtain ⟨eC, hC⟩ := word_level_equiv (Nat.le_of_lt hk)
  obtain ⟨eD, hD⟩ := word_level_equiv (Nat.succ_le_of_lt hk)
  obtain ⟨f, hf⟩ := word_match_down h n k hk₀ hk hsize
  refine ⟨(eD.symm.toEmbedding.trans f).trans eC.toEmbedding, ?_⟩
  intro x
  change Refines x.val (eC (f (eD.symm x))).val
  rw [← eD.apply_symm_apply x, hD, hC]
  simpa only [Refines, below, Equiv.symm_apply_apply] using hf (eD.symm x)

end Fubini.Lift

namespace Fubini

open Lift Finset OMA.S_mo_515645

open scoped Classical in
theorem sperner_finish
    (h : ∀ n k : ℕ, 0 < k → k < n → UpFlow n k ∨ DownFlow n k) :
    type_of% @OMA.S_mo_515645.main := by
  intro n hn A hA
  let rank (x : OrderedPartition n) := x.1.val
  let count (k : ℕ) := k.factorial * Nat.stirlingSecond n k
  obtain ⟨r, hr, hinc, hdec⟩ := Fubini.Lift.SpernerRank.exists_ordered_stirling_mode n hn
  obtain ⟨hrpos, hrle⟩ := mem_Icc.mp hr
  have hinc' (k : ℕ) (hk : k < r) : count k ≤ count (k + 1) := by
    by_cases hk₀ : k = 0
    · subst k
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      simp [count, Nat.stirlingSecond_succ_zero]
    · exact hinc k (Nat.pos_of_ne_zero hk₀) hk
  have hup (k : ℕ) (hk : k < r) :
      ∃ e : {x // rank x = k} ↪ {x // rank x = k + 1},
        ∀ x, Refines (e x).val x.val :=
    ranked_match_up h (hk.trans_le hrle) (hinc' k hk)
  have hdown (k : ℕ) (hkr : r ≤ k) (hk : k < n) :
      ∃ e : {x // rank x = k + 1} ↪ {x // rank x = k},
        ∀ x, Refines x.val (e x).val :=
    ranked_match_down h (hrpos.trans hkr) hk (hdec k hkr hk)
  obtain ⟨B, hBA, hBr⟩ := Fubini.Lift.PartitionAssembly.assembleAtRank rank Refines
    (fun hxy hyz => refines_trans hxy hyz) hrle
    (fun x => Nat.le_of_lt_succ x.1.isLt)
    (fun k hk => (hup k hk).choose) (fun k hk => (hup k hk).choose_spec)
    (fun k hrk hkn => (hdown k hrk hkn).choose) (fun k hrk hkn => (hdown k hrk hkn).choose_spec)
    A (fun x hx y hy hxy => hA x hx y hy (fun h => by subst y; exact (lt_irrefl _ hxy)))
  obtain ⟨e, _⟩ := word_level_equiv hrle
  have hcard : (univ.filter fun x => rank x = r).card = count r := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fubini.Lift.PartitionRank.cardinal_surjections]
  refine ⟨r, hrpos, hrle, ?_⟩
  change A.card ≤ count r
  rw [← hBA, ← hcard]
  exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, hBr x hx⟩

end Fubini

namespace Fubini

theorem all_flows (n k : ℕ) (hk : 0 < k) (hkn : k < n) : UpFlow n k ∨ DownFlow n k := by
  by_cases h : 11*k + 14 ≤ 28*(n-k)
  · exact Or.inl (rossi_up hk hkn h)
  have u : (U n).card = n-1 := by simp [U]
  apply Balance.normalized (K := n-k) rfl (by omega)
  · omega
  · unfold Balance.RangeOK
    omega

end Fubini

theorem OMA.solution : type_of% @OMA.S_mo_515645.main :=
  Fubini.sperner_finish Fubini.all_flows

