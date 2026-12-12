/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Skywardeyes (upstream commit d128e1eff5ba2dfa9f799069d1b799058f3f960b).
Proof from @shubhamphal (PR #209681, commit 87f98fa27d28b485f56a9d6f11dee39247f5cba5).
Source: https://github.com/lefttosolve2/open-math-agents/blob/87f98fa27d28b485f56a9d6f11dee39247f5cba5/proofs/mo-355860.lean
Changes: added source attribution, normalized line endings, and removed block comments to fit the size cap.
-/

import OMAStatements.S_mo_355860
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.NumberTheory.Real.Irrational

namespace Mathoverflow355860

 
def FatCantor (C : Set UnitAddCircle) : Prop :=
  Nonempty (C ≃ₜ (ℕ → Bool)) ∧ 0 < MeasureTheory.volume C

 
noncomputable def birkhoffAvg (α : ℝ) (C : Set UnitAddCircle) (n : ℕ)
    (x : UnitAddCircle) : ℝ :=
  birkhoffAverage ℝ (fun z => z + (α : UnitAddCircle))
    (C.indicator fun _ => (1 : ℝ)) n x

 
def spectrum (α : ℝ) (C : Set UnitAddCircle) : Set ℝ :=
  {y | ∃ (x : UnitAddCircle) (times : ℕ → ℕ), StrictMono times ∧
    Filter.Tendsto (fun k => birkhoffAverage ℝ (fun z => z + (α : UnitAddCircle))
      (C.indicator fun _ => (1 : ℝ)) (times k + 1) x) Filter.atTop (nhds y)}

 
def essCore (S : Set UnitAddCircle) : Set UnitAddCircle :=
  {z | ∀ ε : ℝ, 0 < ε → 0 < MeasureTheory.volume (S ∩ Metric.ball z ε)}

 
def IsRapidQuotients (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 16 ^ (n + 1) ≤ a n

 
def convNum (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => a (n + 1) * convNum a (n + 1) + convNum a n

 
def convDen (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 0
  | n + 2 => a (n + 1) * convDen a (n + 1) + convDen a n

 
noncomputable def rapidAngle (a : ℕ → ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ => (convNum a n : ℝ) / (convDen a n : ℝ))

 
noncomputable def convErr (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * ((convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ))

 
noncomputable def baseThickInterval (a : ℕ → ℕ) (k : ℕ) : Set ℝ :=
  let prev : ℝ := match k with
    | 0 => 1
    | 1 => convErr a 0
    | m + 2 => convErr a (m + 1)
  let lo : ℝ := convErr a (k + 1) + ((4 ^ (k + 1) + 1 : ℕ) : ℝ) * convErr a k
  let hi : ℝ := prev - convErr a k
  if k % 2 = 1 then Set.Icc lo hi else Set.Icc (-hi) (-lo)

 
def thickSet (a : ℕ → ℕ) (k : ℕ) : Set UnitAddCircle :=
  ⋃ r ∈ Finset.range (convDen a k),
    (fun t : ℝ => (t : UnitAddCircle)) ''
      ((fun u : ℝ => u + (r : ℝ) * rapidAngle a) '' baseThickInterval a k)

 
def holeSet (a : ℕ → ℕ) (k : ℕ) : Set UnitAddCircle :=
  (thickSet a k)ᶜ

 
def harmonicCantor (a : ℕ → ℕ) (k₀ : ℕ) : Set UnitAddCircle :=
  essCore {z | ∀ N : ℕ,
    (∑ k ∈ Finset.Icc k₀ N,
      (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤ Real.sqrt 2}

 
def intervalCantor (a : ℕ → ℕ) (k₀ : ℕ) : Set UnitAddCircle :=
  essCore {z | ∀ k : ℕ, k₀ ≤ k → z ∈ thickSet a k}

 
def countingCantor (a : ℕ → ℕ) (r : ℕ) : Set UnitAddCircle :=
  essCore {z | ∀ N : ℕ,
    (∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z) ≤ r}

section PrivateHelpers

open Filter MeasureTheory Set

private noncomputable def zM_find {P : ℕ → Prop} (h : ∃ n : ℕ, P n) : ℕ :=
  @Nat.find P (Classical.decPred P) h

private theorem zM_find_spec {P : ℕ → Prop} (h : ∃ n : ℕ, P n) : P (zM_find h) :=
  @Nat.find_spec P (Classical.decPred P) h

private theorem zM_find_min {P : ℕ → Prop} (h : ∃ n : ℕ, P n) {m : ℕ} (hm : m < zM_find h) :
    ¬ P m :=
  @Nat.find_min P (Classical.decPred P) h m hm

private theorem zM_coe_periodic (t : ℝ) (m : ℤ) :
    ((t + (m : ℝ) : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  have hm0 : ((m : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
  rw [QuotientAddGroup.mk_add, hm0, add_zero]

private theorem zM_coe_eq_iff (x y : ℝ) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ m : ℤ, x - y = (m : ℝ) := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff (1 : ℝ)]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by simpa using hm.symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by simpa using hm.symm⟩

private theorem zM_continuous_coe : Continuous (fun t : ℝ => (t : UnitAddCircle)) :=
  AddCircle.continuous_mk' (1 : ℝ)

private theorem zM_isOpenMap_coe : IsOpenMap (fun t : ℝ => (t : UnitAddCircle)) :=
  QuotientAddGroup.isOpenMap_coe

private theorem zM_volume_coe_Ioc {c d : ℝ} (_hcd : c ≤ d) (hlen : d - c ≤ 1) :
    volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioc c d) = ENNReal.ofReal (d - c) := by
  have hmp := AddCircle.measurePreserving_equivIoc (T := (1 : ℝ)) (a := c)
  let S : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' Ioc c d
  let T : Set (Ioc c (c + 1)) := {u : Ioc c (c + 1) | (u : ℝ) ∈ Ioc c d}
  have hsub : Ioc c d ⊆ Ioc c (c + 1) := Ioc_subset_Ioc_right (by linarith)
  have himg : AddCircle.equivIoc (1 : ℝ) c '' S = T := by
    ext ⟨u, hu⟩
    constructor
    · rintro ⟨z, ⟨t, ht, rfl⟩, hzt⟩
      have heq := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := c) (hsub ht)
      rw [heq] at hzt
      have htu : t = u := congrArg Subtype.val hzt
      simpa [T, htu] using ht
    · intro hud
      exact ⟨(u : UnitAddCircle), ⟨u, hud, rfl⟩,
        AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := c) hu⟩
  have hmeas_sub : MeasurableSet T := measurable_subtype_coe measurableSet_Ioc
  have hpre : (AddCircle.equivIoc (1 : ℝ) c) ⁻¹' T = S := by
    rw [← himg, Equiv.preimage_image]
  have hvol : volume S = Measure.comap Subtype.val volume T := by
    rw [← hpre, hmp.measure_preimage hmeas_sub.nullMeasurableSet]
  have hinter : Subtype.val '' T = Ioc c d := by
    ext t
    constructor
    · rintro ⟨⟨u, _⟩, huT, rfl⟩; exact huT
    · intro ht; exact ⟨⟨t, hsub ht⟩, ht, rfl⟩
  have hv : Measure.comap Subtype.val volume T = volume (Subtype.val '' T) :=
    Measure.comap_apply _ Subtype.coe_injective
      (fun s hs => measurableSet_Ioc.subtype_image hs) _ hmeas_sub
  rw [hvol, hv, hinter, Real.volume_Ioc]

private theorem zM_volume_univ : volume (univ : Set UnitAddCircle) = 1 := by
  have hcov : ((fun t : ℝ => (t : UnitAddCircle)) '' Ioc (0 : ℝ) 1) = univ := by
    simpa using AddCircle.coe_image_Ioc_eq (p := (1 : ℝ)) (a := (0 : ℝ))
  rw [← hcov, zM_volume_coe_Ioc zero_le_one (by norm_num)]
  simp

private theorem zM_volume_le_one (S : Set UnitAddCircle) : volume S ≤ 1 :=
  (measure_mono (subset_univ S)).trans_eq zM_volume_univ

private theorem zM_volume_ne_top (S : Set UnitAddCircle) : volume S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (zM_volume_le_one S)

private theorem zM_volume_singleton (z : UnitAddCircle) :
    volume ({z} : Set UnitAddCircle) = 0 := by
  obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico z
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
  let δ : ℝ := min (ε.toReal / 2) (1 / 2)
  by_cases htop : ε = ⊤
  · simp [htop]
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have hδ : 0 < δ := lt_min (half_pos hεr) (by norm_num)
    have hmem : ({(t : UnitAddCircle)} : Set UnitAddCircle) ⊆
        (fun s : ℝ => (s : UnitAddCircle)) '' Ioc (t - δ) t := by
      intro w hw
      rw [mem_singleton_iff.mp hw]
      exact ⟨t, ⟨by linarith, le_rfl⟩, rfl⟩
    have hlen : t - (t - δ) ≤ 1 := by
      have h1 : δ ≤ 1 / 2 := min_le_right _ _
      linarith
    have hsub_eq : t - (t - δ) = δ := by ring
    calc volume ({(t : UnitAddCircle)} : Set UnitAddCircle)
        ≤ volume ((fun s : ℝ => (s : UnitAddCircle)) '' Ioc (t - δ) t) := measure_mono hmem
      _ = ENNReal.ofReal (t - (t - δ)) := zM_volume_coe_Ioc (by linarith) hlen
      _ = ENNReal.ofReal δ := by rw [hsub_eq]
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal
          ((min_le_left _ _).trans (by linarith))
      _ = ε := ENNReal.ofReal_toReal htop
      _ = 0 + ε := (zero_add ε).symm

private theorem zM_volume_coe_Icc {c d : ℝ} (hcd : c ≤ d) (hlen : d - c ≤ 1) :
    volume ((fun t : ℝ => (t : UnitAddCircle)) '' Icc c d) = ENNReal.ofReal (d - c) := by
  have hsplit : Icc c d = {c} ∪ Ioc c d := by
    ext t
    simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hcd⟩
      · exact ⟨h1.le, h2⟩
  rw [hsplit, image_union, image_singleton]
  have heq : volume ({(c : UnitAddCircle)} ∪ (fun t : ℝ => (t : UnitAddCircle)) '' Ioc c d) =
      volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioc c d) := by
    refine le_antisymm ?_ (measure_mono subset_union_right)
    calc volume ({(c : UnitAddCircle)} ∪ (fun t : ℝ => (t : UnitAddCircle)) '' Ioc c d)
        ≤ volume ({(c : UnitAddCircle)} : Set UnitAddCircle) +
            volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioc c d) := measure_union_le _ _
      _ = volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioc c d) := by
          rw [zM_volume_singleton, zero_add]
  rw [heq, zM_volume_coe_Ioc hcd hlen]

private theorem zM_volume_coe_Ioo {c d : ℝ} (hcd : c ≤ d) (hlen : d - c ≤ 1) :
    volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) = ENNReal.ofReal (d - c) := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp
  · have hsplit : Ioc c d = Ioo c d ∪ {d} := by
      ext t
      simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact Or.inr rfl
        · exact Or.inl ⟨h1, h2'⟩
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1, h2.le⟩
        · exact ⟨hlt, le_rfl⟩
    have h1 := zM_volume_coe_Ioc hcd hlen
    rw [hsplit, image_union, image_singleton] at h1
    have hle : volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) ≤
        volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d ∪ {(d : UnitAddCircle)}) :=
      measure_mono subset_union_left
    have hge : volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d ∪ {(d : UnitAddCircle)}) ≤
        volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) := by
      calc volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d ∪ {(d : UnitAddCircle)})
          ≤ volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) +
              volume ({(d : UnitAddCircle)} : Set UnitAddCircle) := measure_union_le _ _
        _ = volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) := by
            rw [zM_volume_singleton, add_zero]
    rw [← le_antisymm hle hge] at h1
    exact h1

private theorem zM_volume_coe_Ico {c d : ℝ} (hcd : c ≤ d) (hlen : d - c ≤ 1) :
    volume ((fun t : ℝ => (t : UnitAddCircle)) '' Ico c d) = ENNReal.ofReal (d - c) := by
  refine le_antisymm ?_ ?_
  · exact (measure_mono (image_mono Ico_subset_Icc_self)).trans_eq (zM_volume_coe_Icc hcd hlen)
  · exact (zM_volume_coe_Ioo hcd hlen).symm.trans_le (measure_mono (image_mono Ioo_subset_Ico_self))

private theorem zM_dist_coe_le (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ |x - y| := by
  simpa [dist_eq_norm, ← QuotientAddGroup.mk_sub, Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := x - y))

private theorem zM_essCore_subset {S : Set UnitAddCircle} (hS : IsClosed S) :
    essCore S ⊆ S := by
  intro z hz
  by_contra hnot
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl z hnot
  have hempty : S ∩ Metric.ball z ε = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun w ⟨hwS, hwB⟩ => hball hwB hwS
  have hpos := hz ε hε
  simp [hempty] at hpos

private theorem zM_isClosed_essCore (S : Set UnitAddCircle) : IsClosed (essCore S) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  have hz' : ¬ ∀ ε : ℝ, 0 < ε → 0 < volume (S ∩ Metric.ball z ε) := hz
  push Not at hz'
  obtain ⟨ε, hε, hle⟩ := hz'
  have hzero : volume (S ∩ Metric.ball z ε) = 0 := nonpos_iff_eq_zero.mp hle
  refine ⟨ε / 2, half_pos hε, fun w hw hwc => ?_⟩
  have hsub : S ∩ Metric.ball w (ε / 2) ⊆ S ∩ Metric.ball z ε := by
    intro u ⟨huS, huB⟩
    refine ⟨huS, Metric.mem_ball.mpr ?_⟩
    have h1 : dist u w < ε / 2 := Metric.mem_ball.mp huB
    have h2 : dist w z < ε / 2 := Metric.mem_ball.mp hw
    linarith [dist_triangle u w z]
  exact (not_lt_of_ge ((measure_mono hsub).trans_eq hzero)) (hwc (ε / 2) (half_pos hε))

private theorem zM_volume_diff_essCore (S : Set UnitAddCircle) :
    volume (S \ essCore S) = 0 := by
  let U : Set UnitAddCircle := (essCore S)ᶜ
  have hfam : ∀ z ∈ U, ∃ ε > 0, volume (S ∩ Metric.ball z ε) = 0 := by
    intro z hz
    have hz' : ∃ ε : ℝ, ¬ (0 < ε → 0 < volume (S ∩ Metric.ball z ε)) := not_forall.mp hz
    obtain ⟨ε, hε'⟩ := hz'
    rw [Classical.not_imp] at hε'
    exact ⟨ε, hε'.1, nonpos_iff_eq_zero.mp (not_lt.mp hε'.2)⟩
  let B : Set (Set UnitAddCircle) := {V | ∃ z ε, 0 < ε ∧ V = Metric.ball z ε ∧
    volume (S ∩ Metric.ball z ε) = 0}
  have hopen : ∀ V ∈ B, IsOpen V := by
    rintro V ⟨z, ε, -, rfl, -⟩
    exact Metric.isOpen_ball
  obtain ⟨C, hCcnt, hCB, hCeq⟩ := TopologicalSpace.isOpen_sUnion_countable B hopen
  have hsub : S \ essCore S ⊆ ⋃ V ∈ C, (S ∩ V) := by
    intro z ⟨hzS, hzn⟩
    obtain ⟨ε, hε, hz0⟩ := hfam z hzn
    have hzU : z ∈ ⋃₀ B := mem_sUnion.mpr
      ⟨Metric.ball z ε, ⟨z, ε, hε, rfl, hz0⟩, Metric.mem_ball_self hε⟩
    rw [← hCeq] at hzU
    obtain ⟨V, hVC, hzV⟩ := mem_sUnion.mp hzU
    exact mem_biUnion hVC ⟨hzS, hzV⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hCcnt).mpr ?_)
  intro V hVC
  obtain ⟨z, ε, -, rfl, hz0⟩ := hCB hVC
  exact hz0

private theorem zM_volume_essCore {S : Set UnitAddCircle} (hS : IsClosed S) :
    volume (essCore S) = volume S := by
  have hunion : S = essCore S ∪ (S \ essCore S) :=
    (union_sdiff_cancel (zM_essCore_subset hS)).symm
  conv_rhs => rw [hunion]
  refine le_antisymm (measure_mono subset_union_left) ?_
  calc volume (essCore S ∪ (S \ essCore S))
      ≤ volume (essCore S) + volume (S \ essCore S) := measure_union_le _ _
    _ = volume (essCore S) := by rw [zM_volume_diff_essCore, add_zero]

private theorem zM_essCore_no_isolated {S : Set UnitAddCircle} (z : UnitAddCircle)
    (hz : z ∈ essCore S) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ essCore S, w ≠ z ∧ dist w z < ε := by
  have hpos : 0 < volume (S ∩ Metric.ball z ε) := hz ε hε
  have hsub : S ∩ Metric.ball z ε ⊆
      (essCore S ∩ (Metric.ball z ε \ {z})) ∪ (S \ essCore S) ∪ {z} := by
    intro w ⟨hwS, hwB⟩
    by_cases hwz : w = z
    · exact Or.inr (mem_singleton_iff.mpr hwz)
    · by_cases hwc : w ∈ essCore S
      · exact Or.inl (Or.inl ⟨hwc, hwB, hwz⟩)
      · exact Or.inl (Or.inr ⟨hwS, hwc⟩)
  by_contra hnone
  have hempty : essCore S ∩ (Metric.ball z ε \ {z}) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun w ⟨hwc, hwB, hwz⟩ => ?_
    exact hnone ⟨w, hwc, hwz, Metric.mem_ball.mp hwB⟩
  have hzero : volume (S ∩ Metric.ball z ε) ≤ 0 := by
    calc volume (S ∩ Metric.ball z ε)
        ≤ volume ((essCore S ∩ (Metric.ball z ε \ {z})) ∪ (S \ essCore S) ∪ {z}) :=
          measure_mono hsub
      _ ≤ volume (essCore S ∩ (Metric.ball z ε \ {z}) ∪ (S \ essCore S)) + volume ({z}) :=
          measure_union_le _ _
      _ ≤ volume (essCore S ∩ (Metric.ball z ε \ {z})) + volume (S \ essCore S) + volume ({z}) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = 0 := by simp [hempty, zM_volume_diff_essCore, zM_volume_singleton]
  exact (not_lt_of_ge hzero) hpos

private def zM_IsGoodReal (K : Set ℝ) : Prop :=
  IsCompact K ∧ K.Nonempty ∧ interior K = ∅ ∧
    ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ∃ y ∈ K, y ≠ x ∧ |y - x| < ε

private theorem zM_good_inf_lt_sup {K : Set ℝ} (hK : zM_IsGoodReal K) :
    sInf K < sSup K := by
  obtain ⟨hcmp, hne, -, hperf⟩ := hK
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hyx, -⟩ := hperf x hx 1 one_pos
  have hle1 : sInf K ≤ x := csInf_le hcmp.bddBelow hx
  have hle2 : sInf K ≤ y := csInf_le hcmp.bddBelow hy
  have hge1 : x ≤ sSup K := le_csSup hcmp.bddAbove hx
  have hge2 : y ≤ sSup K := le_csSup hcmp.bddAbove hy
  rcases lt_or_gt_of_ne hyx with h | h <;> linarith

private theorem zM_exists_gap_rat {K : Set ℝ} (hK : zM_IsGoodReal K) :
    ∃ n : ℕ, ∃ q : ℚ, Encodable.encode q = n ∧
      (q : ℝ) ∈ Ioo ((3 * sInf K + sSup K) / 4) ((sInf K + 3 * sSup K) / 4) ∧
      (q : ℝ) ∉ K := by
  have hlt := zM_good_inf_lt_sup hK
  let a : ℝ := (3 * sInf K + sSup K) / 4
  let b : ℝ := (sInf K + 3 * sSup K) / 4
  have hab : a < b := by dsimp [a, b]; linarith
  have hnot_sub : ¬ (Ioo a b ⊆ K) := by
    intro hsub
    have hmem : (a + b) / 2 ∈ interior K :=
      mem_interior.mpr ⟨Ioo a b, hsub, isOpen_Ioo, by constructor <;> linarith⟩
    rw [hK.2.2.1] at hmem
    exact hmem
  obtain ⟨u, huab, huK⟩ := not_subset.mp hnot_sub
  have hopen : IsOpen (Ioo a b ∩ Kᶜ) := isOpen_Ioo.inter hK.1.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u ⟨huab, huK⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u < u + δ by linarith)
  have hqmem : (q : ℝ) ∈ Metric.ball u δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨hqI, hqK⟩ := hball hqmem
  exact ⟨Encodable.encode q, q, rfl, hqI, hqK⟩

private noncomputable def zM_gapCut (K : Set ℝ) : ℝ :=
  @dite ℝ (zM_IsGoodReal K) (Classical.propDecidable _)
    (fun hK => match Encodable.decode (α := ℚ) (zM_find (zM_exists_gap_rat hK)) with
      | some q => (q : ℝ)
      | none => 0)
    (fun _ => 0)

private theorem zM_gapCut_spec {K : Set ℝ} (hK : zM_IsGoodReal K) :
    zM_gapCut K ∈ Ioo ((3 * sInf K + sSup K) / 4) ((sInf K + 3 * sSup K) / 4) ∧
      zM_gapCut K ∉ K := by
  obtain ⟨q, hqn, hqI, hqK⟩ := zM_find_spec (zM_exists_gap_rat hK)
  have heq : zM_gapCut K = (q : ℝ) := by
    rw [zM_gapCut, @dif_pos (zM_IsGoodReal K) (Classical.propDecidable _) hK,
      ← hqn, Encodable.encodek]
  rw [heq]
  exact ⟨hqI, hqK⟩

private noncomputable def zM_splitHalf (K : Set ℝ) (b : Bool) : Set ℝ :=
  if b then K ∩ Ici (zM_gapCut K) else K ∩ Iic (zM_gapCut K)

private theorem zM_splitHalf_good {K : Set ℝ} (hK : zM_IsGoodReal K) (b : Bool) :
    zM_IsGoodReal (zM_splitHalf K b) ∧
      zM_splitHalf K b ⊆ K ∧
      sSup (zM_splitHalf K b) - sInf (zM_splitHalf K b) ≤ (3 / 4) * (sSup K - sInf K) := by
  obtain ⟨⟨hc1, hc2⟩, hcK⟩ := zM_gapCut_spec hK
  have hinf_mem : sInf K ∈ K := hK.1.isClosed.csInf_mem hK.2.1 hK.1.bddBelow
  have hsup_mem : sSup K ∈ K := hK.1.isClosed.csSup_mem hK.2.1 hK.1.bddAbove
  have hlt := zM_good_inf_lt_sup hK
  cases b
  · simp only [zM_splitHalf, Bool.false_eq_true, ↓reduceIte]
    have hsub : K ∩ Iic (zM_gapCut K) ⊆ K := inter_subset_left
    have hcmp : IsCompact (K ∩ Iic (zM_gapCut K)) := hK.1.inter_right isClosed_Iic
    have hne : (K ∩ Iic (zM_gapCut K)).Nonempty :=
      ⟨sInf K, hinf_mem, show sInf K ≤ zM_gapCut K by linarith⟩
    have hint : interior (K ∩ Iic (zM_gapCut K)) = ∅ :=
      subset_empty_iff.mp ((interior_mono hsub).trans_eq hK.2.2.1)
    have hperf : ∀ x ∈ K ∩ Iic (zM_gapCut K), ∀ ε : ℝ, 0 < ε →
        ∃ y ∈ K ∩ Iic (zM_gapCut K), y ≠ x ∧ |y - x| < ε := by
      rintro x ⟨hxK, hxc⟩ ε hε
      have hltc : x < zM_gapCut K := lt_of_le_of_ne hxc (fun he => hcK (he ▸ hxK))
      obtain ⟨y, hyK, hyx, hyd⟩ := hK.2.2.2 x hxK (min ε (zM_gapCut K - x))
        (lt_min hε (sub_pos.mpr hltc))
      refine ⟨y, ⟨hyK, ?_⟩, hyx, lt_of_lt_of_le hyd (min_le_left _ _)⟩
      have hub : y - x < zM_gapCut K - x :=
        (abs_lt.mp (lt_of_lt_of_le hyd (min_le_right _ _))).2
      exact (show y ≤ zM_gapCut K by linarith)
    have hdiam : sSup (K ∩ Iic (zM_gapCut K)) - sInf (K ∩ Iic (zM_gapCut K)) ≤
        (3 / 4) * (sSup K - sInf K) := by
      have hs1 : sSup (K ∩ Iic (zM_gapCut K)) ≤ zM_gapCut K :=
        csSup_le hne fun u hu => hu.2
      have hs2 : sInf K ≤ sInf (K ∩ Iic (zM_gapCut K)) :=
        le_csInf hne fun u hu => csInf_le hK.1.bddBelow hu.1
      linarith
    exact ⟨⟨hcmp, hne, hint, hperf⟩, hsub, hdiam⟩
  · simp only [zM_splitHalf, ↓reduceIte]
    have hsub : K ∩ Ici (zM_gapCut K) ⊆ K := inter_subset_left
    have hcmp : IsCompact (K ∩ Ici (zM_gapCut K)) := hK.1.inter_right isClosed_Ici
    have hne : (K ∩ Ici (zM_gapCut K)).Nonempty :=
      ⟨sSup K, hsup_mem, show zM_gapCut K ≤ sSup K by linarith⟩
    have hint : interior (K ∩ Ici (zM_gapCut K)) = ∅ :=
      subset_empty_iff.mp ((interior_mono hsub).trans_eq hK.2.2.1)
    have hperf : ∀ x ∈ K ∩ Ici (zM_gapCut K), ∀ ε : ℝ, 0 < ε →
        ∃ y ∈ K ∩ Ici (zM_gapCut K), y ≠ x ∧ |y - x| < ε := by
      rintro x ⟨hxK, hxc⟩ ε hε
      have hgtc : zM_gapCut K < x := lt_of_le_of_ne hxc (fun he => hcK (he.symm ▸ hxK))
      obtain ⟨y, hyK, hyx, hyd⟩ := hK.2.2.2 x hxK (min ε (x - zM_gapCut K))
        (lt_min hε (sub_pos.mpr hgtc))
      refine ⟨y, ⟨hyK, ?_⟩, hyx, lt_of_lt_of_le hyd (min_le_left _ _)⟩
      have hlb : -(x - zM_gapCut K) < y - x :=
        (abs_lt.mp (lt_of_lt_of_le hyd (min_le_right _ _))).1
      exact (show zM_gapCut K ≤ y by linarith)
    have hdiam : sSup (K ∩ Ici (zM_gapCut K)) - sInf (K ∩ Ici (zM_gapCut K)) ≤
        (3 / 4) * (sSup K - sInf K) := by
      have hs1 : sSup (K ∩ Ici (zM_gapCut K)) ≤ sSup K :=
        csSup_le hne fun u hu => le_csSup hK.1.bddAbove hu.1
      have hs2 : zM_gapCut K ≤ sInf (K ∩ Ici (zM_gapCut K)) :=
        le_csInf hne fun u hu => hu.2
      linarith
    exact ⟨⟨hcmp, hne, hint, hperf⟩, hsub, hdiam⟩

private theorem zM_splitHalf_disjoint {K : Set ℝ} (hK : zM_IsGoodReal K) :
    Disjoint (zM_splitHalf K false) (zM_splitHalf K true) := by
  have hcK := (zM_gapCut_spec hK).2
  refine disjoint_left.mpr fun x hxf hxt => ?_
  have heq : x = zM_gapCut K := le_antisymm hxf.2 hxt.2
  exact hcK (heq ▸ hxf.1)

private noncomputable def zM_cantorPiece (K : Set ℝ) (s : ℕ → Bool) : ℕ → Set ℝ
  | 0 => K
  | n + 1 => zM_splitHalf (zM_cantorPiece K s n) (s n)

private theorem zM_cantorPiece_spec {K : Set ℝ} (hK : zM_IsGoodReal K) (s : ℕ → Bool) (n : ℕ) :
    zM_IsGoodReal (zM_cantorPiece K s n) ∧
      zM_cantorPiece K s n ⊆ K ∧
      sSup (zM_cantorPiece K s n) - sInf (zM_cantorPiece K s n) ≤
        (3 / 4 : ℝ) ^ n * (sSup K - sInf K) := by
  induction n with
  | zero =>
    simp only [zM_cantorPiece, pow_zero, one_mul]
    exact ⟨hK, Subset.rfl, le_rfl⟩
  | succ m ih =>
    obtain ⟨hgm, hsubm, hdm⟩ := ih
    obtain ⟨hg1, hsub1, hd1⟩ := zM_splitHalf_good hgm (s m)
    refine ⟨hg1, hsub1.trans hsubm, ?_⟩
    calc sSup (zM_cantorPiece K s (m + 1)) - sInf (zM_cantorPiece K s (m + 1))
        ≤ (3 / 4 : ℝ) * (sSup (zM_cantorPiece K s m) - sInf (zM_cantorPiece K s m)) := hd1
      _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ m * (sSup K - sInf K)) :=
          mul_le_mul_of_nonneg_left hdm (by norm_num)
      _ = (3 / 4 : ℝ) ^ (m + 1) * (sSup K - sInf K) := by ring

private theorem zM_cantorPiece_anti (K : Set ℝ) (s : ℕ → Bool) :
    Antitone (zM_cantorPiece K s) :=
  antitone_nat_of_succ_le fun n => by
    cases h : s n <;> simp [zM_cantorPiece, zM_splitHalf, h]

private theorem zM_cantorPiece_congr (K : Set ℝ) {s t : ℕ → Bool} {n : ℕ}
    (h : ∀ k < n, s k = t k) : zM_cantorPiece K s n = zM_cantorPiece K t n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [zM_cantorPiece, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h m (Nat.lt_succ_self m)]

private theorem zM_cantorMap_exists {K : Set ℝ} (hK : zM_IsGoodReal K) (s : ℕ → Bool) :
    Tendsto (fun n => sInf (zM_cantorPiece K s n)) atTop
      (nhds (limUnder atTop (fun n => sInf (zM_cantorPiece K s n)))) ∧
    ∀ n : ℕ, limUnder atTop (fun n => sInf (zM_cantorPiece K s n)) ∈ zM_cantorPiece K s n := by
  let a : ℕ → ℝ := fun n => sInf (zM_cantorPiece K s n)
  have hmono : Monotone a := fun m n hmn => by
    have hgm := (zM_cantorPiece_spec hK s m).1
    have hgn := (zM_cantorPiece_spec hK s n).1
    exact csInf_le_csInf hgm.1.bddBelow hgn.2.1 (zM_cantorPiece_anti K s hmn)
  have hbdd : BddAbove (range a) := ⟨sSup K, by
    rintro _ ⟨n, rfl⟩
    obtain ⟨hgn, hsubn, -⟩ := zM_cantorPiece_spec hK s n
    obtain ⟨u, hu⟩ := hgn.2.1
    exact (csInf_le hgn.1.bddBelow hu).trans (le_csSup hK.1.bddAbove (hsubn hu))⟩
  have htend : Tendsto a atTop (nhds (⨆ n, a n)) := tendsto_atTop_ciSup hmono hbdd
  have hlim : limUnder atTop a = ⨆ n, a n := htend.limUnder_eq
  refine ⟨hlim ▸ htend, fun n => ?_⟩
  have hgn := (zM_cantorPiece_spec hK s n).1
  refine hgn.1.isClosed.mem_of_tendsto (hlim ▸ htend) (eventually_atTop.mpr ⟨n, fun m hmn => ?_⟩)
  have hgm := (zM_cantorPiece_spec hK s m).1
  exact zM_cantorPiece_anti K s hmn
    (hgm.1.isClosed.csInf_mem hgm.2.1 hgm.1.bddBelow)

private noncomputable def zM_realCantorHomeo {K : Set ℝ} (hK : zM_IsGoodReal K) :
    K ≃ₜ (ℕ → Bool) := by
  let f : (ℕ → Bool) → K := fun s =>
    ⟨limUnder atTop (fun n => sInf (zM_cantorPiece K s n)),
      (zM_cantorMap_exists hK s).2 0⟩
  have hfinj : Function.Injective f := by
    intro s t hst
    by_contra hne
    have hex : ∃ n : ℕ, s n ≠ t n := not_forall.mp fun h => hne (funext h)
    let n : ℕ := zM_find hex
    have hprev : ∀ k < n, s k = t k := fun k hk => not_not.mp (zM_find_min hex hk)
    have hdiff : s n ≠ t n := zM_find_spec hex
    have heqP : zM_cantorPiece K s n = zM_cantorPiece K t n := zM_cantorPiece_congr K hprev
    have hgn : zM_IsGoodReal (zM_cantorPiece K s n) := (zM_cantorPiece_spec hK s n).1
    have hms : (f s : ℝ) ∈ zM_splitHalf (zM_cantorPiece K s n) (s n) :=
      (zM_cantorMap_exists hK s).2 (n + 1)
    have hmt : (f t : ℝ) ∈ zM_splitHalf (zM_cantorPiece K s n) (t n) := by
      rw [heqP]
      exact (zM_cantorMap_exists hK t).2 (n + 1)
    have hval : (f s : ℝ) = (f t : ℝ) := congrArg Subtype.val hst
    rw [← hval] at hmt
    have hdisj := zM_splitHalf_disjoint hgn
    cases hs : s n <;> cases ht : t n
    · exact hdiff (hs.trans ht.symm)
    · rw [hs] at hms; rw [ht] at hmt
      exact disjoint_left.mp hdisj hms hmt
    · rw [hs] at hms; rw [ht] at hmt
      exact disjoint_left.mp hdisj hmt hms
    · exact hdiff (hs.trans ht.symm)
  have hfsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    let step : Set ℝ → Set ℝ × Bool := fun P =>
      if h : zM_gapCut P ≤ x then (zM_splitHalf P true, true)
      else (zM_splitHalf P false, false)
    let seq : ℕ → Set ℝ := fun n => Nat.rec K (fun _ P => (step P).1) n
    let s : ℕ → Bool := fun n => (step (seq n)).2
    have hseq : ∀ n : ℕ, seq n = zM_cantorPiece K s n ∧ x ∈ seq n := by
      intro n
      induction n with
      | zero => exact ⟨rfl, hx⟩
      | succ m ih =>
        obtain ⟨heq, hxm⟩ := ih
        constructor
        · change (step (seq m)).1 = zM_splitHalf (zM_cantorPiece K s m) (step (seq m)).2
          rw [← heq]
          by_cases h : zM_gapCut (seq m) ≤ x <;> simp [step, h]
        · change x ∈ (step (seq m)).1
          by_cases h : zM_gapCut (seq m) ≤ x
          · simp only [step, dif_pos h, zM_splitHalf, ↓reduceIte]
            exact ⟨hxm, h⟩
          · simp only [step, dif_neg h, zM_splitHalf, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hxm, (not_le.mp h).le⟩
    refine ⟨s, Subtype.ext ?_⟩
    refine eq_of_forall_dist_le fun ε hε => ?_
    have htend0 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n * (sSup K - sInf K)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
        (sSup K - sInf K)
    obtain ⟨n, hn⟩ := (htend0.eventually (gt_mem_nhds hε)).exists
    obtain ⟨hgn, -, hdn⟩ := zM_cantorPiece_spec hK s n
    have hfn : (f s : ℝ) ∈ zM_cantorPiece K s n := (zM_cantorMap_exists hK s).2 n
    have hxn : x ∈ zM_cantorPiece K s n := (hseq n).1 ▸ (hseq n).2
    rw [Real.dist_eq, abs_le]
    have h1 := csInf_le hgn.1.bddBelow hfn
    have h2 := le_csSup hgn.1.bddAbove hfn
    have h3 := csInf_le hgn.1.bddBelow hxn
    have h4 := le_csSup hgn.1.bddAbove hxn
    constructor <;> linarith
  have hfcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have htend0 : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n * (sSup K - sInf K)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
        (sSup K - sInf K)
    obtain ⟨n, hn⟩ := (htend0.eventually (gt_mem_nhds hε)).exists
    have hopen : IsOpen {t : ℕ → Bool | ∀ k ∈ Finset.range n, t k = s k} := by
      have : {t : ℕ → Bool | ∀ k ∈ Finset.range n, t k = s k} =
          ⋂ k ∈ Finset.range n, (fun t : ℕ → Bool => t k) ⁻¹' {s k} := by
        ext t; simp
      rw [this]
      exact isOpen_biInter_finset fun k _ =>
        (isOpen_discrete {s k}).preimage (continuous_apply k)
    refine Filter.mem_of_superset (hopen.mem_nhds fun k _ => rfl) fun t ht => ?_
    have heqP : zM_cantorPiece K t n = zM_cantorPiece K s n :=
      zM_cantorPiece_congr K fun k hk => ht k (Finset.mem_range.mpr hk)
    obtain ⟨hgn, -, hdn⟩ := zM_cantorPiece_spec hK s n
    have hfs : (f s : ℝ) ∈ zM_cantorPiece K s n := (zM_cantorMap_exists hK s).2 n
    have hft : (f t : ℝ) ∈ zM_cantorPiece K s n := heqP ▸ (zM_cantorMap_exists hK t).2 n
    change |((f t : ℝ) - (f s : ℝ))| < ε
    rw [abs_lt]
    have h1 := csInf_le hgn.1.bddBelow hfs
    have h2 := le_csSup hgn.1.bddAbove hfs
    have h3 := csInf_le hgn.1.bddBelow hft
    have h4 := le_csSup hgn.1.bddAbove hft
    have hlt : (3 / 4 : ℝ) ^ n * (sSup K - sInf K) < ε := hn
    constructor <;> linarith
  exact (hfcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfinj, hfsurj⟩)).symm

private theorem zM_circleCantorHomeo {C : Set UnitAddCircle} (hclosed : IsClosed C)
    (hne : C.Nonempty) (hint : interior C = ∅)
    (hperf : ∀ z ∈ C, ∀ ε : ℝ, 0 < ε → ∃ w ∈ C, w ≠ z ∧ dist w z < ε) :
    Nonempty (C ≃ₜ (ℕ → Bool)) := by
  have hnot_univ : C ≠ univ := by
    intro hu
    have : (0 : UnitAddCircle) ∈ interior C := by simp [hu]
    rw [hint] at this
    exact this
  obtain ⟨z₀, hz₀⟩ := nonempty_compl.mpr hnot_univ
  obtain ⟨a, -, rfl⟩ := AddCircle.eq_coe_Ico z₀
  let K : Set ℝ := (fun t : ℝ => (t : UnitAddCircle)) ⁻¹' C ∩ Icc a (a + 1)
  have hKsub : K ⊆ Ioo a (a + 1) := by
    intro t ⟨htC, hta, htb⟩
    refine ⟨lt_of_le_of_ne hta ?_, lt_of_le_of_ne htb ?_⟩
    · rintro rfl; exact hz₀ htC
    · rintro rfl
      have hper := zM_coe_periodic a (1 : ℤ)
      rw [Int.cast_one] at hper
      have htC' : ((a + 1 : ℝ) : UnitAddCircle) ∈ C := htC
      rw [hper] at htC'
      exact hz₀ htC'
  have hKcmp : IsCompact K := isCompact_Icc.inter_left (hclosed.preimage zM_continuous_coe)
  have hKne : K.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    have hcov : ((fun t : ℝ => (t : UnitAddCircle)) '' Ico a (a + 1)) = univ :=
      AddCircle.coe_image_Ico_eq (p := (1 : ℝ)) (a := a)
    obtain ⟨t, htI, rfl⟩ := hcov ▸ mem_univ w
    exact ⟨t, hw, Ico_subset_Icc_self htI⟩
  have hKint : interior K = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
    obtain ⟨U, hUK, hUopen, htU⟩ := mem_interior.mp ht
    have hmem : (t : UnitAddCircle) ∈ interior C :=
      mem_interior.mpr ⟨(fun s : ℝ => (s : UnitAddCircle)) '' U,
        image_subset_iff.mpr (hUK.trans inter_subset_left),
        zM_isOpenMap_coe U hUopen, ⟨t, htU, rfl⟩⟩
    rw [hint] at hmem
    exact hmem
  let toC : K → C := fun u => ⟨(u.1 : UnitAddCircle), u.2.1⟩
  have htoC_cont : Continuous toC :=
    (zM_continuous_coe.comp continuous_subtype_val).subtype_mk fun u => u.2.1
  have htoC_inj : Function.Injective toC := by
    intro u v huv
    have huI : u.1 ∈ Ico a (a + 1) := Ioo_subset_Ico_self (hKsub u.2)
    have hvI : v.1 ∈ Ico a (a + 1) := Ioo_subset_Ico_self (hKsub v.2)
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico huI hvI).mp
      (congrArg Subtype.val huv))
  have htoC_surj : Function.Surjective toC := by
    rintro ⟨w, hw⟩
    have hcov := AddCircle.coe_image_Ico_eq (p := (1 : ℝ)) (a := a)
    obtain ⟨t, htI, rfl⟩ := hcov ▸ mem_univ w
    exact ⟨⟨t, hw, Ico_subset_Icc_self htI⟩, rfl⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKcmp
  let e : K ≃ₜ C := htoC_cont.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toC ⟨htoC_inj, htoC_surj⟩)
  have hKperf : ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ∃ y ∈ K, y ≠ x ∧ |y - x| < ε := by
    intro x hx ε hε
    have hcont_inv : ContinuousAt e.symm (e ⟨x, hx⟩) := e.symm.continuous.continuousAt
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcont_inv ε hε
    obtain ⟨w, hwC, hwne, hwd⟩ := hperf (x : UnitAddCircle) hx.1 δ hδ
    let y : K := e.symm ⟨w, hwC⟩
    have hdist : dist y (e.symm (e ⟨x, hx⟩)) < ε := hδball hwd
    rw [e.symm_apply_apply] at hdist
    refine ⟨y.1, y.2, fun hyx => hwne ?_, hdist⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    have h1 : e y = e ⟨x, hx⟩ := congrArg e this
    rw [e.apply_symm_apply] at h1
    exact congrArg Subtype.val h1
  exact ⟨e.symm.trans (zM_realCantorHomeo ⟨hKcmp, hKne, hKint, hKperf⟩)⟩

private theorem zM_fatCantor_essCore {S : Set UnitAddCircle} (hclosed : IsClosed S)
    (hint : interior S = ∅) (hpos : 0 < volume S) :
    FatCantor (essCore S) := by
  have hvol : volume (essCore S) = volume S := zM_volume_essCore hclosed
  have hpos' : 0 < volume (essCore S) := hvol.symm ▸ hpos
  have hne : (essCore S).Nonempty := nonempty_of_measure_ne_zero hpos'.ne'
  have hint' : interior (essCore S) = ∅ :=
    subset_empty_iff.mp ((interior_mono (zM_essCore_subset hclosed)).trans_eq hint)
  refine ⟨zM_circleCantorHomeo (zM_isClosed_essCore S) hne hint'
    (fun z hz ε hε => zM_essCore_no_isolated z hz hε), hpos'⟩

private theorem zM_birkhoffAvg_eq (α : ℝ) (C : Set UnitAddCircle) (n : ℕ)
    (x : UnitAddCircle) :
    birkhoffAvg α C n x =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle)) := by
  have hiter : ∀ i : ℕ, (fun z : UnitAddCircle => z + (α : UnitAddCircle))^[i] x =
      x + i • (α : UnitAddCircle) := by
    intro i
    induction i with
    | zero => simp
    | succ m ih => simp [Function.iterate_succ_apply', ih, succ_nsmul, add_assoc]
  simp only [birkhoffAvg, birkhoffAverage, birkhoffSum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hiter i]

private theorem zM_mem_spectrum_iff (α : ℝ) (C : Set UnitAddCircle) (y : ℝ) :
    y ∈ spectrum α C ↔ ∃ (x : UnitAddCircle) (times : ℕ → ℕ), StrictMono times ∧
      Tendsto (fun k => birkhoffAvg α C (times k + 1) x) atTop (nhds y) :=
  Iff.rfl

private theorem zM_birkhoffAvg_bounds (α : ℝ) (C : Set UnitAddCircle) {n : ℕ} (hn : 1 ≤ n)
    (x : UnitAddCircle) :
    0 ≤ birkhoffAvg α C n x ∧ birkhoffAvg α C n x ≤ 1 := by
  rw [zM_birkhoffAvg_eq]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range n,
      C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle)) :=
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : (∑ i ∈ Finset.range n,
      C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))) ≤ (n : ℝ) := by
    calc (∑ i ∈ Finset.range n,
            C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle)))
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            by_cases h : x + i • (α : UnitAddCircle) ∈ C <;> simp [h]
      _ = (n : ℝ) := by simp
  exact ⟨mul_nonneg (inv_nonneg.mpr hnpos.le) h0,
    (inv_mul_le_iff₀ hnpos).mpr (by linarith)⟩

private theorem zM_birkhoffAvg_step_le (α : ℝ) (C : Set UnitAddCircle) {n : ℕ} (hn : 1 ≤ n)
    (x : UnitAddCircle) :
    birkhoffAvg α C (n + 1) x ≤ birkhoffAvg α C n x + 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [zM_birkhoffAvg_eq, zM_birkhoffAvg_eq, Finset.sum_range_succ]
  set S : ℝ := ∑ i ∈ Finset.range n,
    C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hterm : C.indicator (fun _ => (1 : ℝ)) (x + n • (α : UnitAddCircle)) ≤ 1 := by
    by_cases h : x + n • (α : UnitAddCircle) ∈ C <;> simp [h]
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hS_le : ((n + 1 : ℕ) : ℝ)⁻¹ * S ≤ (n : ℝ)⁻¹ * S :=
    mul_le_mul_of_nonneg_right
      (inv_anti₀ hn0 (by exact_mod_cast Nat.le_succ n)) hS0
  calc ((n + 1 : ℕ) : ℝ)⁻¹ * (S + C.indicator (fun _ => (1 : ℝ)) (x + n • (α : UnitAddCircle)))
      = ((n + 1 : ℕ) : ℝ)⁻¹ * S +
          ((n + 1 : ℕ) : ℝ)⁻¹ * C.indicator (fun _ => (1 : ℝ)) (x + n • (α : UnitAddCircle)) :=
        mul_add _ _ _
    _ ≤ (n : ℝ)⁻¹ * S + ((n + 1 : ℕ) : ℝ)⁻¹ * 1 :=
        add_le_add hS_le (mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hn1.le))
    _ = (n : ℝ)⁻¹ * S + 1 / ((n + 1 : ℕ) : ℝ) := by rw [mul_one, one_div]

private theorem zM_pointwise_dichotomy_of_twoPoint (α : ℝ) (C : Set UnitAddCircle)
    {μ : ℝ} (hμ : 0 < μ) (hspec : spectrum α C ⊆ {0, μ}) (x : UnitAddCircle) :
    Tendsto (fun n : ℕ => birkhoffAvg α C (n + 1) x) atTop (nhds 0) ∨
      Tendsto (fun n : ℕ => birkhoffAvg α C (n + 1) x) atTop (nhds μ) := by
  let u : ℕ → ℝ := fun n => birkhoffAvg α C (n + 1) x
  have hu_bdd : ∀ n : ℕ, u n ∈ Icc (0 : ℝ) 1 := fun n =>
    zM_birkhoffAvg_bounds α C (Nat.succ_le_succ (Nat.zero_le n)) x
  by_cases hlow : ∀ᶠ n : ℕ in atTop, u n < μ / 2
  · left
    by_contra hnot
    rw [Metric.tendsto_nhds] at hnot
    simp only [not_forall, not_lt, Filter.not_eventually] at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n : ℕ in atTop, u n ∈ Icc (min ε (μ / 2)) (μ / 2) := by
      refine (hfreq.and_eventually hlow).mono fun n ⟨hd, hlt⟩ => ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_bdd n).1] at hd
      exact ⟨(min_le_left _ _).trans hd, hlt.le⟩
    obtain ⟨φ, hφ, hφmem⟩ := Filter.extraction_of_frequently_atTop hfreq'
    obtain ⟨y, hyI, ψ, hψ, hyt⟩ := isCompact_Icc.tendsto_subseq hφmem
    have hyc : y = 0 ∨ y = μ := by
      rcases mem_insert_iff.mp (hspec ⟨x, φ ∘ ψ, hφ.comp hψ, hyt⟩) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (mem_singleton_iff.mp h2)
    have hpos : 0 < min ε (μ / 2) := lt_min hε (half_pos hμ)
    rcases hyc with rfl | rfl
    · linarith [hyI.1]
    · linarith [hyI.2]
  · by_cases hhigh : ∀ᶠ n : ℕ in atTop, μ / 2 < u n
    · right
      by_contra hnot
      rw [Metric.tendsto_nhds] at hnot
      simp only [not_forall, not_lt, Filter.not_eventually] at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      have hfreq' : ∃ᶠ n : ℕ in atTop, u n ∈ Icc (μ / 2) 1 ∧ ε ≤ |u n - μ| := by
        refine (hfreq.and_eventually hhigh).mono fun n ⟨hd, hgt⟩ => ?_
        rw [Real.dist_eq] at hd
        exact ⟨⟨hgt.le, (hu_bdd n).2⟩, hd⟩
      obtain ⟨φ, hφ, hφmem⟩ := Filter.extraction_of_frequently_atTop hfreq'
      obtain ⟨y, hyI, ψ, hψ, hyt⟩ := isCompact_Icc.tendsto_subseq (fun k => (hφmem k).1)
      have hyc : y = 0 ∨ y = μ := by
        rcases mem_insert_iff.mp (hspec ⟨x, φ ∘ ψ, hφ.comp hψ, hyt⟩) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (mem_singleton_iff.mp h2)
      have habs_cont : Continuous (fun r : ℝ => |r - μ|) :=
        continuous_abs.comp (continuous_id.sub continuous_const)
      have hdist : ε ≤ |y - μ| :=
        ge_of_tendsto (habs_cont.continuousAt.tendsto.comp hyt)
          (Eventually.of_forall fun k => (hφmem (ψ k)).2)
      rcases hyc with rfl | rfl
      · linarith [hyI.1]
      · simp at hdist; linarith
    · exfalso
      have hf1 : ∃ᶠ n : ℕ in atTop, μ / 2 ≤ u n :=
        (Filter.not_eventually.mp hlow).mono fun _ h => not_lt.mp h
      have hf2 : ∃ᶠ n : ℕ in atTop, u n ≤ μ / 2 :=
        (Filter.not_eventually.mp hhigh).mono fun _ h => not_lt.mp h
      have hcross' : ∀ N : ℕ, ∃ m > N,
          μ / 2 ≤ u m ∧ u m ≤ μ / 2 + 1 / ((m + 1 : ℕ) : ℝ) := by
        intro N
        obtain ⟨n₁, hn₁N, hn₁⟩ := Filter.frequently_atTop.mp hf2 (N + 1)
        have hex : ∃ k : ℕ, μ / 2 ≤ u (n₁ + 1 + k) := by
          obtain ⟨n₂, hn₂, hn₂v⟩ := Filter.frequently_atTop.mp hf1 (n₁ + 1)
          exact ⟨n₂ - (n₁ + 1), by rwa [Nat.add_sub_cancel' hn₂]⟩
        let k := zM_find hex
        have hk : μ / 2 ≤ u (n₁ + 1 + k) := zM_find_spec hex
        have hprev : u (n₁ + k) ≤ μ / 2 := by
          rcases eq_or_ne k 0 with hk0 | hkne
          · simpa [hk0] using hn₁
          · have hlt := not_le.mp
              (zM_find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hkne) Nat.one_pos))
            have heq : n₁ + k = n₁ + 1 + (k - 1) := by omega
            exact (heq ▸ hlt).le
        have hstep : u (n₁ + 1 + k) ≤ u (n₁ + k) + 1 / ((n₁ + 1 + k + 1 : ℕ) : ℝ) := by
          have heq1 : n₁ + 1 + k + 1 = (n₁ + k + 1) + 1 := by omega
          simpa [u, heq1] using zM_birkhoffAvg_step_le α C
            (Nat.succ_le_succ (Nat.zero_le (n₁ + k))) x
        exact ⟨n₁ + 1 + k, by omega, hk, by linarith⟩
      let times : ℕ → ℕ := fun j => Nat.rec (zM_find (hcross' 0))
        (fun _ prev => zM_find (hcross' prev)) j
      have hmono : StrictMono times := strictMono_nat_of_lt_succ fun j =>
        (zM_find_spec (hcross' (times j))).1
      have hbounds : ∀ j : ℕ, μ / 2 ≤ u (times j) ∧
          u (times j) ≤ μ / 2 + 1 / ((times j + 1 : ℕ) : ℝ) := by
        intro j
        cases j with
        | zero => exact (zM_find_spec (hcross' 0)).2
        | succ i => exact (zM_find_spec (hcross' (times i))).2
      have hup : Tendsto (fun j : ℕ => μ / 2 + 1 / ((times j + 1 : ℕ) : ℝ)) atTop
          (nhds (μ / 2)) := by
        have h1 : Tendsto ((fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ times) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hmono.tendsto_atTop
        have h1' : Tendsto (fun j : ℕ => (1 : ℝ) / ((times j + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
          simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h1
        simpa using h1'.const_add (μ / 2)
      have htend : Tendsto (fun j => u (times j)) atTop (nhds (μ / 2)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
          (fun j => (hbounds j).1) (fun j => (hbounds j).2)
      have hmem : μ / 2 ∈ ({0, μ} : Set ℝ) := hspec ⟨x, times, hmono, htend⟩
      rcases mem_insert_iff.mp hmem with h1 | h2
      · linarith
      · rw [mem_singleton_iff] at h2; linarith

private theorem zM_fatCantor_isClosed_and_empty_interior {C : Set UnitAddCircle}
    (hC : FatCantor C) :
    IsClosed C ∧ interior C = ∅ ∧ 0 < (volume C).toReal ∧ (volume C).toReal ≤ 1 := by
  obtain ⟨⟨e⟩, hpos⟩ := hC
  have hclosed : IsClosed C :=
    (isCompact_iff_compactSpace.mpr e.symm.compactSpace).isClosed
  have hint : interior C = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico z
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (t : UnitAddCircle) hz
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hsub : (fun s : ℝ => (s : UnitAddCircle)) '' Icc t (t + δ) ⊆ C := by
      rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine interior_subset (hball (Metric.mem_ball.mpr ?_))
      refine lt_of_le_of_lt (zM_dist_coe_le s t) ?_
      rw [abs_of_nonneg (by linarith)]
      have : δ ≤ ε / 2 := min_le_left _ _
      linarith
    let g : Icc t (t + δ) → C := fun u => ⟨(u.1 : UnitAddCircle), hsub ⟨u.1, u.2, rfl⟩⟩
    have hg : Continuous g :=
      (zM_continuous_coe.comp continuous_subtype_val).subtype_mk _
    have hconn : PreconnectedSpace (Icc t (t + δ)) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have hpre : IsPreconnected (range (⇑e ∘ g)) :=
      @isPreconnected_range _ _ _ _ hconn _ (e.continuous.comp hg)
    have hsub' : (range (⇑e ∘ g)).Subsingleton :=
      isTotallyDisconnected_of_totallyDisconnectedSpace (range (⇑e ∘ g)) _ Subset.rfl hpre
    have heq : e (g ⟨t, le_rfl, by linarith⟩) = e (g ⟨t + δ, by linarith, le_rfl⟩) :=
      hsub' ⟨⟨t, le_rfl, by linarith⟩, rfl⟩ ⟨⟨t + δ, by linarith, le_rfl⟩, rfl⟩
    have hgeq : ((t : UnitAddCircle)) = ((t + δ : UnitAddCircle)) :=
      congrArg Subtype.val (e.injective heq)
    obtain ⟨m, hm⟩ := (zM_coe_eq_iff (t + δ) t).mp hgeq.symm
    have hm1 : (m : ℝ) = δ := by linarith
    have hδlt : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hm_pos : (0 : ℤ) < m := by exact_mod_cast (hm1 ▸ hδ : (0 : ℝ) < (m : ℝ))
    have hm_lt : m < (1 : ℤ) := by exact_mod_cast (hm1 ▸ hδlt : (m : ℝ) < (1 : ℝ))
    omega
  have hrpos : 0 < (volume C).toReal := ENNReal.toReal_pos hpos.ne' (zM_volume_ne_top C)
  have hrle : (volume C).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (zM_volume_le_one C)
  exact ⟨hclosed, hint, hrpos, hrle⟩

private theorem zM_zero_mem_spectrum_of_nowhereDense (α : ℝ) {C : Set UnitAddCircle}
    (hclosed : IsClosed C) (hint : interior C = ∅) :
    (0 : ℝ) ∈ spectrum α C := by
  have hdense_compl : Dense Cᶜ := interior_eq_empty_iff_dense_compl.mp hint
  let U : ℕ → Set UnitAddCircle := fun k =>
    (fun z : UnitAddCircle => z + k • (α : UnitAddCircle)) ⁻¹' Cᶜ
  have hopen : ∀ k : ℕ, IsOpen (U k) := fun k =>
    hclosed.isOpen_compl.preimage (continuous_id.add continuous_const)
  have hdense : ∀ k : ℕ, Dense (U k) := fun k => by
    intro z
    rw [mem_closure_iff]
    intro V hV hzV
    let W : Set UnitAddCircle := (fun w : UnitAddCircle => w - k • (α : UnitAddCircle)) ⁻¹' V
    have hW : IsOpen W := hV.preimage (continuous_id.sub continuous_const)
    have hzW : z + k • (α : UnitAddCircle) ∈ W := by simpa [W] using hzV
    obtain ⟨u, huW, huC⟩ :=
      mem_closure_iff.mp (hdense_compl (z + k • (α : UnitAddCircle))) W hW hzW
    refine ⟨u - k • (α : UnitAddCircle), huW, ?_⟩
    simpa [U] using huC
  have hne : (⋂ k : ℕ, U k).Nonempty := (dense_iInter_of_isOpen_nat hopen hdense).nonempty
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, id, strictMono_id, ?_⟩
  have hzero : ∀ k : ℕ, birkhoffAvg α C (k + 1) x = 0 := by
    intro k
    rw [zM_birkhoffAvg_eq]
    have hsum : (∑ i ∈ Finset.range (k + 1),
        C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))) = 0 :=
      Finset.sum_eq_zero fun i _ => indicator_of_notMem (mem_iInter.mp hx i) _
    rw [hsum, mul_zero]
  change Tendsto (fun k : ℕ => birkhoffAvg α C (k + 1) x) atTop (nhds 0)
  simp only [hzero]
  exact tendsto_const_nhds

private theorem zM_dirichlet_approx (α : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ p : ℤ, Nat.Coprime p.natAbs q ∧
      |(q : ℝ) * α - (p : ℝ)| < 1 / (Q : ℝ) := by
  let f : Fin (Q + 1) → Fin Q := fun i =>
    let fr : ℝ := Int.fract ((i.1 : ℝ) * α)
    ⟨min (⌊(Q : ℝ) * fr⌋₊) (Q - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hQ Nat.one_pos)⟩
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hslot : ∀ k : Fin (Q + 1),
      ((f k).1 : ℝ) / (Q : ℝ) ≤ Int.fract ((k.1 : ℝ) * α) ∧
      Int.fract ((k.1 : ℝ) * α) < (((f k).1 : ℝ) + 1) / (Q : ℝ) := by
    intro k
    have hQp : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ)
    have hfr0 : 0 ≤ Int.fract ((k.1 : ℝ) * α) := Int.fract_nonneg _
    have hfr1 : Int.fract ((k.1 : ℝ) * α) < 1 := Int.fract_lt_one _
    have hmul_lt : (Q : ℝ) * Int.fract ((k.1 : ℝ) * α) < (Q : ℝ) := by nlinarith
    have hfl_lt : ⌊(Q : ℝ) * Int.fract ((k.1 : ℝ) * α)⌋₊ < Q :=
      (Nat.floor_lt (mul_nonneg hQp.le hfr0)).mpr hmul_lt
    have hmin : (f k).1 = ⌊(Q : ℝ) * Int.fract ((k.1 : ℝ) * α)⌋₊ :=
      min_eq_left (Nat.le_sub_one_of_lt hfl_lt)
    rw [hmin, div_le_iff₀ hQp, lt_div_iff₀ hQp]
    exact ⟨by simpa [mul_comm] using Nat.floor_le (mul_nonneg hQp.le hfr0),
      by simpa [mul_comm] using Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((k.1 : ℝ) * α))⟩
  obtain ⟨a, b, hab, hfab⟩ : ∃ a b : Fin (Q + 1), a.1 < b.1 ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i, j, h, hfij⟩
    · exact ⟨j, i, h, hfij.symm⟩
  let q₀ : ℕ := b.1 - a.1
  have hq₀ : 1 ≤ q₀ := by omega
  let p₀ : ℤ := ⌊(b.1 : ℝ) * α⌋ - ⌊(a.1 : ℝ) * α⌋
  have hdiff : (q₀ : ℝ) * α - (p₀ : ℝ) =
      Int.fract ((b.1 : ℝ) * α) - Int.fract ((a.1 : ℝ) * α) := by
    have hba : (q₀ : ℝ) = (b.1 : ℝ) - (a.1 : ℝ) := Nat.cast_sub hab.le
    simp only [hba, p₀, Int.fract, Int.cast_sub]
    ring
  have habs : |(q₀ : ℝ) * α - (p₀ : ℝ)| < 1 / (Q : ℝ) := by
    rw [hdiff, abs_lt]
    have ha := hslot a
    have hb := hslot b
    rw [hfab] at ha
    have h1 : (((f b).1 : ℝ) + 1) / (Q : ℝ) - ((f b).1 : ℝ) / (Q : ℝ) = 1 / (Q : ℝ) := by
      field_simp; ring
    constructor <;> linarith
  let g : ℕ := Nat.gcd p₀.natAbs q₀
  have hg_pos : 1 ≤ g := Nat.succ_le_of_lt (Nat.gcd_pos_of_pos_right _ (by omega))
  let q : ℕ := q₀ / g
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) (by omega)
  have hgp_dvd : (g : ℤ) ∣ p₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  let p : ℤ := p₀ / (g : ℤ)
  have hp_eq : p₀ = (g : ℤ) * p := (Int.mul_ediv_cancel' hgp_dvd).symm
  have hq_eq : q₀ = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hcop : Nat.Coprime p.natAbs q := by
    have hpa : p₀.natAbs = g * p.natAbs := by
      rw [hp_eq, Int.natAbs_mul, Int.natAbs_natCast]
    have h1 : p.natAbs = p₀.natAbs / g := by
      rw [hpa, Nat.mul_div_cancel_left _ (by omega)]
    rw [h1]
    exact Nat.coprime_div_gcd_div_gcd (by omega)
  have hq_le : q ≤ Q := (Nat.div_le_self q₀ g).trans (by omega)
  refine ⟨q, hq_pos, hq_le, p, hcop, ?_⟩
  have hgr : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hfactor : (q₀ : ℝ) * α - (p₀ : ℝ) = (g : ℝ) * ((q : ℝ) * α - (p : ℝ)) := by
    have hqr : (q₀ : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq_eq
    have hpr : (p₀ : ℝ) = (g : ℝ) * (p : ℝ) := by exact_mod_cast hp_eq
    rw [hqr, hpr]; ring
  rw [hfactor, abs_mul, abs_of_pos (by linarith)] at habs
  calc |(q : ℝ) * α - (p : ℝ)|
      ≤ (g : ℝ) * |(q : ℝ) * α - (p : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hgr
    _ < 1 / (Q : ℝ) := habs

private theorem zM_finset_indicator_one_eq_card {ι : Type*} (F : Finset ι) (P : ι → Prop)
    (d : DecidablePred P) :
    (∑ i ∈ F, @ite ℝ (P i) (d i) 1 0) = ((@Finset.filter ι P d F).card : ℝ) := by
  rw [@Finset.card_filter ι P d F, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : P i <;> simp [h]

private theorem zM_coprime_block_Ico_count {α : ℝ} {q : ℕ} (hq : 1 ≤ q) {p : ℤ}
    (hcop : Nat.Coprime p.natAbs q) (herr : |(q : ℝ) * α - (p : ℝ)| < 1 / (q : ℝ))
    (x : UnitAddCircle) {c d : ℝ} (hcd : c ≤ d) (hlen : d - c < 1) :
    |(∑ i ∈ Finset.range q,
        ((fun t : ℝ => (t : UnitAddCircle)) '' Ico c d).indicator (fun _ => (1 : ℝ))
          (x + i • (α : UnitAddCircle))) -
      (q : ℝ) * (d - c)| ≤ 4 := by
  let decMem : DecidablePred (fun i : ℕ =>
      x + i • (α : UnitAddCircle) ∈ (fun t : ℝ => (t : UnitAddCircle)) '' Ico c d) :=
    Classical.decPred _
  obtain ⟨x₀, -, rfl⟩ := AddCircle.eq_coe_Ico x
  have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  let δ : ℝ := α - (p : ℝ) / (q : ℝ)
  have hδ : ∀ i < q, |(i : ℝ) * δ| < 1 / (q : ℝ) := by
    intro i hi
    have hqδ : (q : ℝ) * |δ| < 1 / (q : ℝ) := by
      have heq : (q : ℝ) * δ = (q : ℝ) * α - (p : ℝ) := by dsimp [δ]; field_simp
      have habs : |(q : ℝ)| * |δ| = |(q : ℝ) * α - (p : ℝ)| := by rw [← abs_mul, heq]
      rw [abs_of_pos hqp] at habs
      linarith
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
    calc (i : ℝ) * |δ| ≤ (q : ℝ) * |δ| :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (abs_nonneg _)
      _ < 1 / (q : ℝ) := hqδ
  let g : ℕ → ℕ := fun i => (((i : ℤ) * p) % (q : ℤ)).toNat
  have hg_mem : ∀ i ∈ Finset.range q, g i ∈ Finset.range q := by
    intro i _
    rw [Finset.mem_range]
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
    have h1 := Int.emod_nonneg ((i : ℤ) * p) hqZ.ne'
    have h2 := Int.emod_lt_of_pos ((i : ℤ) * p) hqZ
    have h3 : ((g i : ℕ) : ℤ) = ((i : ℤ) * p) % (q : ℤ) := Int.toNat_of_nonneg h1
    exact_mod_cast (h3.trans_lt h2)
  have hg_inj : Set.InjOn g (Finset.range q) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
    have h1 := Int.toNat_of_nonneg (Int.emod_nonneg ((i : ℤ) * p) hqZ.ne')
    have h2 := Int.toNat_of_nonneg (Int.emod_nonneg ((j : ℤ) * p) hqZ.ne')
    have hmod : ((i : ℤ) * p) % (q : ℤ) = ((j : ℤ) * p) % (q : ℤ) := by
      calc ((i : ℤ) * p) % (q : ℤ) = ((g i : ℕ) : ℤ) := h1.symm
        _ = ((g j : ℕ) : ℤ) := by exact_mod_cast hij
        _ = ((j : ℤ) * p) % (q : ℤ) := h2
    have hdvd : (q : ℤ) ∣ ((i : ℤ) - (j : ℤ)) * p := by
      have : ((i : ℤ) - (j : ℤ)) * p = (i : ℤ) * p - (j : ℤ) * p := sub_mul _ _ _
      rw [this]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    have hdvd_nat : q ∣ ((i : ℤ) - (j : ℤ)).natAbs := by
      have h1 : q ∣ (((i : ℤ) - (j : ℤ)) * p).natAbs :=
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
      rw [Int.natAbs_mul, mul_comm] at h1
      exact hcop.symm.dvd_of_dvd_mul_left h1
    have hlt : ((i : ℤ) - (j : ℤ)).natAbs < q := by omega
    have hzero : ((i : ℤ) - (j : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt
    omega
  have hg_bij : Finset.image g (Finset.range q) = Finset.range q :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hg_mem)
      (by rw [Finset.card_image_of_injOn hg_inj])
  have hg_coe : ∀ i < q,
      ((x₀ : UnitAddCircle) + i • (α : UnitAddCircle)) =
        ((x₀ + (g i : ℝ) / (q : ℝ) + (i : ℝ) * δ : ℝ) : UnitAddCircle) := by
    intro i _
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
    have hgi : ((g i : ℕ) : ℤ) = ((i : ℤ) * p) % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
    let m : ℤ := ((i : ℤ) * p) / (q : ℤ)
    have hdiv : (i : ℤ) * p = (q : ℤ) * m + (g i : ℤ) := by
      rw [hgi]; exact (Int.mul_ediv_add_emod ((i : ℤ) * p) (q : ℤ)).symm
    have hdivR : (i : ℝ) * (p : ℝ) / (q : ℝ) = (m : ℝ) + (g i : ℝ) / (q : ℝ) := by
      have h1 : (i : ℝ) * (p : ℝ) = (q : ℝ) * (m : ℝ) + (g i : ℝ) := by exact_mod_cast hdiv
      rw [h1, add_div, mul_div_cancel_left₀ _ hqp.ne']
    have hsum : x₀ + (i : ℝ) * α = (x₀ + (g i : ℝ) / (q : ℝ) + (i : ℝ) * δ) + (m : ℝ) := by
      have : (i : ℝ) * α = (i : ℝ) * (p : ℝ) / (q : ℝ) + (i : ℝ) * δ := by
        dsimp [δ]; ring
      rw [this, hdivR]; ring
    have hnsmul : (x₀ : UnitAddCircle) + i • (α : UnitAddCircle) =
        ((x₀ + (i : ℝ) * α : ℝ) : UnitAddCircle) := by
      simp [QuotientAddGroup.mk_add]
    rw [hnsmul, hsum, zM_coe_periodic]
  let gridSet : ℝ → ℝ → Finset ℕ := fun u v =>
    @Finset.filter ℕ (fun j => ∃ m : ℤ, u ≤ x₀ + (j : ℝ) / (q : ℝ) - (m : ℝ) ∧
      x₀ + (j : ℝ) / (q : ℝ) - (m : ℝ) < v) (Classical.decPred _) (Finset.range q)
  have hmem_grid : ∀ (u v : ℝ) (j : ℕ), j ∈ gridSet u v ↔ j < q ∧
      ∃ m : ℤ, u ≤ x₀ + (j : ℝ) / (q : ℝ) - (m : ℝ) ∧
        x₀ + (j : ℝ) / (q : ℝ) - (m : ℝ) < v := by
    intro u v j
    simp [gridSet, Finset.mem_range]
  let gridCnt : ℝ → ℝ → ℕ := fun u v => (gridSet u v).card
  have hgrid_bound : ∀ u v : ℝ, u ≤ v → v - u ≤ 1 →
      |(gridCnt u v : ℝ) - (q : ℝ) * (v - u)| ≤ 2 := by
    intro u v huv hvu
    let A : ℝ := (q : ℝ) * (u - x₀)
    let B : ℝ := (q : ℝ) * (v - x₀)
    have hBA : B - A = (q : ℝ) * (v - u) := by dsimp [A, B]; ring
    have hBA_le : B - A ≤ (q : ℝ) := by nlinarith
    let S : Finset ℤ := Finset.Ico ⌈A⌉ ⌈B⌉
    have hScard_eq : ∀ k : ℤ, k ∈ S ↔ A ≤ (k : ℝ) ∧ (k : ℝ) < B := by
      intro k
      simp only [S, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
    let hmap : ℤ → ℕ := fun k => (k % (q : ℤ)).toNat
    have hcard_le : (gridCnt u v : ℝ) ≤ (S.card : ℝ) := by
      have hsub : gridSet u v ⊆ S.image hmap := by
        intro j hj
        obtain ⟨hjR, m, hm1, hm2⟩ := (hmem_grid u v j).mp hj
        refine Finset.mem_image.mpr ⟨(j : ℤ) - m * (q : ℤ), (hScard_eq _).mpr ?_, ?_⟩
        · have hkr : (((j : ℤ) - m * (q : ℤ) : ℤ) : ℝ) =
              (q : ℝ) * (x₀ + (j : ℝ) / (q : ℝ) - (m : ℝ) - x₀) := by
            push_cast; field_simp; ring
          rw [hkr]
          exact ⟨mul_le_mul_of_nonneg_left (by linarith) hqp.le,
            mul_lt_mul_of_pos_left (by linarith) hqp⟩
        · have hmj : ((j : ℤ) - m * (q : ℤ)) % (q : ℤ) = (j : ℤ) := by
            have hrew : (j : ℤ) - m * (q : ℤ) = (j : ℤ) + (-m) * (q : ℤ) := by ring
            rw [hrew, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
          simp [hmap, hmj]
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    have hcard_ge : (S.card : ℝ) ≤ (gridCnt u v : ℝ) := by
      have hmap_mem : ∀ k ∈ S, hmap k ∈ gridSet u v := by
        intro k hkS
        obtain ⟨hk1, hk2⟩ := (hScard_eq k).mp hkS
        have h0 := Int.emod_nonneg k hqZ.ne'
        have h1 := Int.emod_lt_of_pos k hqZ
        have hltq : hmap k < q := by
          have hz : ((hmap k : ℕ) : ℤ) = k % (q : ℤ) := Int.toNat_of_nonneg h0
          exact_mod_cast hz.trans_lt h1
        refine (hmem_grid u v (hmap k)).mpr ⟨hltq, -(k / (q : ℤ)), ?_⟩
        have hdiv : (k : ℝ) = (q : ℝ) * ((k / (q : ℤ) : ℤ) : ℝ) + (hmap k : ℝ) := by
          have hz : k = (q : ℤ) * (k / (q : ℤ)) + (hmap k : ℤ) := by
            have h2 : ((hmap k : ℕ) : ℤ) = k % (q : ℤ) := Int.toNat_of_nonneg h0
            rw [h2]; exact (Int.mul_ediv_add_emod k (q : ℤ)).symm
          exact_mod_cast hz
        have heq : x₀ + (hmap k : ℝ) / (q : ℝ) - ((-(k / (q : ℤ)) : ℤ) : ℝ) =
            x₀ + (k : ℝ) / (q : ℝ) := by
          rw [hdiv, add_div, mul_div_cancel_left₀ _ hqp.ne']; push_cast; ring
        rw [heq]
        have hu1 : u - x₀ ≤ (k : ℝ) / (q : ℝ) := (le_div_iff₀ hqp).mpr (by linarith)
        have hv1 : (k : ℝ) / (q : ℝ) < v - x₀ := (div_lt_iff₀ hqp).mpr (by linarith)
        exact ⟨by linarith, by linarith⟩
      have hmap_inj : Set.InjOn hmap S := by
        intro k₁ hk₁ k₂ hk₂ heq
        obtain ⟨h1a, h1b⟩ := (hScard_eq k₁).mp hk₁
        obtain ⟨h2a, h2b⟩ := (hScard_eq k₂).mp hk₂
        have r1 := Int.toNat_of_nonneg (Int.emod_nonneg k₁ hqZ.ne')
        have r2 := Int.toNat_of_nonneg (Int.emod_nonneg k₂ hqZ.ne')
        have hmod : k₁ % (q : ℤ) = k₂ % (q : ℤ) := by
          calc k₁ % (q : ℤ) = ((hmap k₁ : ℕ) : ℤ) := r1.symm
            _ = ((hmap k₂ : ℕ) : ℤ) := by exact_mod_cast heq
            _ = k₂ % (q : ℤ) := r2
        have hdvd : (q : ℤ) ∣ (k₁ - k₂) :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
        have hdiff_lt : |(k₁ : ℝ) - (k₂ : ℝ)| < (q : ℝ) := by
          rw [abs_lt]; constructor <;> linarith
        by_contra hne
        have hge : (q : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
          obtain ⟨t, ht⟩ := hdvd
          have ht0 : t ≠ 0 := fun h => hne (sub_eq_zero.mp (by rw [h, mul_zero] at ht; exact ht))
          have ht1 : (1 : ℝ) ≤ |(t : ℝ)| := by
            have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs ht0
            exact_mod_cast h1
          have htr : (k₁ : ℝ) - (k₂ : ℝ) = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
          rw [htr, abs_mul, abs_of_pos hqp]
          nlinarith
        linarith
      have hle_nat : S.card ≤ gridCnt u v :=
        (Finset.card_image_of_injOn hmap_inj).symm.trans_le
          (Finset.card_le_card (Finset.image_subset_iff.mpr hmap_mem))
      exact_mod_cast hle_nat
    have hgeq : (gridCnt u v : ℝ) = (S.card : ℝ) := le_antisymm hcard_le hcard_ge
    rw [hgeq, ← hBA]
    have hAB : A ≤ B := by
      have h0 : 0 ≤ (q : ℝ) * (v - u) := mul_nonneg hqp.le (sub_nonneg.mpr huv)
      linarith
    have hcAB : ⌈A⌉ ≤ ⌈B⌉ := Int.ceil_mono hAB
    have hSc : (S.card : ℝ) = (⌈B⌉ : ℝ) - (⌈A⌉ : ℝ) := by
      have h1 : S.card = (⌈B⌉ - ⌈A⌉).toNat := by simp [S, Int.card_Ico]
      rw [h1]
      have hz : ((⌈B⌉ - ⌈A⌉).toNat : ℤ) = ⌈B⌉ - ⌈A⌉ :=
        Int.toNat_of_nonneg (sub_nonneg.mpr hcAB)
      exact_mod_cast hz
    rw [hSc, abs_le]
    have hA1 : A ≤ (⌈A⌉ : ℝ) := Int.le_ceil A
    have hA2 : (⌈A⌉ : ℝ) < A + 1 := Int.ceil_lt_add_one A
    have hB1 : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
    have hB2 : (⌈B⌉ : ℝ) < B + 1 := Int.ceil_lt_add_one B
    constructor <;> linarith
  let hitSet : Finset ℕ := @Finset.filter ℕ (fun i =>
    (x₀ : UnitAddCircle) + i • (α : UnitAddCircle) ∈
      (fun t : ℝ => (t : UnitAddCircle)) '' Ico c d) decMem (Finset.range q)
  have hmem_hit : ∀ i : ℕ, i ∈ hitSet ↔ i < q ∧
      (x₀ : UnitAddCircle) + i • (α : UnitAddCircle) ∈
        (fun t : ℝ => (t : UnitAddCircle)) '' Ico c d := fun i => by
    simp [hitSet, Finset.mem_range]
  set cnt : ℕ := hitSet.card
  have hsum_cnt : (∑ i ∈ Finset.range q,
      ((fun t : ℝ => (t : UnitAddCircle)) '' Ico c d).indicator (fun _ => (1 : ℝ))
        ((x₀ : UnitAddCircle) + i • (α : UnitAddCircle))) = (cnt : ℝ) := by
    rw [← zM_finset_indicator_one_eq_card (Finset.range q) _ decMem]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (x₀ : UnitAddCircle) + i • (α : UnitAddCircle) ∈
      (fun t : ℝ => (t : UnitAddCircle)) '' Ico c d <;> simp [h]
  rw [hsum_cnt]
  have hqinv_pos : (0 : ℝ) < 1 / (q : ℝ) := one_div_pos.mpr hqp
  have hup : (cnt : ℝ) ≤ (q : ℝ) * (d - c) + 4 := by
    by_cases hbig : 1 ≤ (d + 1 / (q : ℝ)) - (c - 1 / (q : ℝ))
    · have hcnt_le : (cnt : ℝ) ≤ (q : ℝ) := by
        have hle_n : hitSet.card ≤ (Finset.range q).card :=
          Finset.card_le_card (fun i hi => Finset.mem_range.mpr ((hmem_hit i).mp hi).1)
        simpa [cnt] using (Nat.cast_le.mpr hle_n : (hitSet.card : ℝ) ≤ _)
      have h1 : 1 - 2 / (q : ℝ) ≤ d - c := by
        have hrew : 2 / (q : ℝ) = 1 / (q : ℝ) + 1 / (q : ℝ) := by ring
        linarith
      have h2 : (q : ℝ) - 2 ≤ (q : ℝ) * (d - c) := by
        have h3 : (q : ℝ) * (1 - 2 / (q : ℝ)) = (q : ℝ) - 2 := by field_simp
        nlinarith
      linarith
    · have hsub_img : Finset.image g hitSet ⊆ gridSet (c - 1 / (q : ℝ)) (d + 1 / (q : ℝ)) := by
        rintro _ hmem
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨hiR, t, ⟨ht1, ht2⟩, hteq⟩ := (hmem_hit i).mp hi
        rw [hg_coe i hiR] at hteq
        obtain ⟨m, hm⟩ := (zM_coe_eq_iff _ _).mp hteq.symm
        have hδi := abs_lt.mp (hδ i hiR)
        exact (hmem_grid _ _ _).mpr ⟨Finset.mem_range.mp (hg_mem i (Finset.mem_range.mpr hiR)),
          m, by linarith, by linarith⟩
      have hle1 : (cnt : ℝ) ≤ (gridCnt (c - 1 / (q : ℝ)) (d + 1 / (q : ℝ)) : ℝ) := by
        have hci : (Finset.image g hitSet).card = cnt :=
          Finset.card_image_of_injOn (hg_inj.mono fun i hi =>
            Finset.mem_coe.mpr (Finset.mem_range.mpr ((hmem_hit i).mp hi).1))
        exact_mod_cast hci ▸ Finset.card_le_card hsub_img
      have hgb := (abs_le.mp (hgrid_bound (c - 1 / (q : ℝ)) (d + 1 / (q : ℝ))
        (by linarith) (not_le.mp hbig).le)).2
      have hexp : (q : ℝ) * ((d + 1 / (q : ℝ)) - (c - 1 / (q : ℝ))) =
          (q : ℝ) * (d - c) + 2 := by field_simp; ring
      linarith
  have hlo : (q : ℝ) * (d - c) - 4 ≤ (cnt : ℝ) := by
    by_cases hsmall : d - 1 / (q : ℝ) ≤ c + 1 / (q : ℝ)
    · have h1 : d - c ≤ 2 / (q : ℝ) := by
        have hrew : 2 / (q : ℝ) = 1 / (q : ℝ) + 1 / (q : ℝ) := by ring
        linarith
      have h2 : (q : ℝ) * (d - c) ≤ 2 := by
        calc (q : ℝ) * (d - c) ≤ (q : ℝ) * (2 / (q : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 hqp.le
          _ = 2 := by field_simp
      have h0 : (0 : ℝ) ≤ (cnt : ℝ) := Nat.cast_nonneg _
      linarith
    · have hlt' : c + 1 / (q : ℝ) < d - 1 / (q : ℝ) := not_le.mp hsmall
      have hsub_img : gridSet (c + 1 / (q : ℝ)) (d - 1 / (q : ℝ)) ⊆ Finset.image g hitSet := by
        intro j hj
        obtain ⟨hjR, m, hm1, hm2⟩ := (hmem_grid _ _ j).mp hj
        have hjI : j ∈ Finset.image g (Finset.range q) := hg_bij.symm ▸ Finset.mem_range.mpr hjR
        obtain ⟨i, hiR, rfl⟩ := Finset.mem_image.mp hjI
        refine Finset.mem_image.mpr ⟨i, (hmem_hit i).mpr ⟨Finset.mem_range.mp hiR, ?_⟩, rfl⟩
        rw [hg_coe i (Finset.mem_range.mp hiR)]
        have hδi := abs_lt.mp (hδ i (Finset.mem_range.mp hiR))
        refine ⟨x₀ + (g i : ℝ) / (q : ℝ) + (i : ℝ) * δ - (m : ℝ),
          ⟨by linarith, by linarith⟩, ?_⟩
        have hper := zM_coe_periodic (x₀ + (g i : ℝ) / (q : ℝ) + (i : ℝ) * δ) (-m)
        rw [Int.cast_neg, ← sub_eq_add_neg] at hper
        exact hper
      have hge1 : (gridCnt (c + 1 / (q : ℝ)) (d - 1 / (q : ℝ)) : ℝ) ≤ (cnt : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_img).trans Finset.card_image_le
      have hgb := (abs_le.mp (hgrid_bound (c + 1 / (q : ℝ)) (d - 1 / (q : ℝ))
        hlt'.le (by linarith))).1
      have hexp : (q : ℝ) * ((d - 1 / (q : ℝ)) - (c + 1 / (q : ℝ))) =
          (q : ℝ) * (d - c) - 2 := by field_simp; ring
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem zM_block_to_prefix_avg {α : ℝ} {S : Set UnitAddCircle} {q : ℕ} (hq : 1 ≤ q)
    {μ E : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hblock : ∀ y : UnitAddCircle,
      |(∑ i ∈ Finset.range q,
          S.indicator (fun _ => (1 : ℝ)) (y + i • (α : UnitAddCircle))) -
        (q : ℝ) * μ| ≤ E)
    (x : UnitAddCircle) {M : ℕ} (hM : 1 ≤ M) :
    |birkhoffAvg α S M x - μ| ≤ E / (q : ℝ) + (q : ℝ) / (M : ℝ) := by
  have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  let Q : ℕ := M / q
  let R : ℕ := M % q
  have hMdiv : Q * q + R = M := by rw [mul_comm]; exact Nat.div_add_mod M q
  have hRlt : R < q := Nat.mod_lt M (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hsplit : ∀ k : ℕ,
      |(∑ i ∈ Finset.range (k * q),
          S.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))) -
        ((k * q : ℕ) : ℝ) * μ| ≤ (k : ℝ) * E := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      set s₁ : ℝ := ∑ i ∈ Finset.range (m * q),
        S.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))
      set s₂ : ℝ := ∑ i ∈ Finset.range q,
        S.indicator (fun _ => (1 : ℝ))
          ((x + (m * q) • (α : UnitAddCircle)) + i • (α : UnitAddCircle))
      have hshift : (∑ i ∈ Finset.range ((m + 1) * q),
          S.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))) = s₁ + s₂ := by
        rw [Nat.succ_mul, Finset.sum_range_add]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [add_nsmul, add_assoc]
      have hcast : (((m + 1) * q : ℕ) : ℝ) * μ = ((m * q : ℕ) : ℝ) * μ + (q : ℝ) * μ := by
        push_cast; ring
      have hid : (s₁ + s₂) - (((m * q : ℕ) : ℝ) * μ + (q : ℝ) * μ) =
          (s₁ - ((m * q : ℕ) : ℝ) * μ) + (s₂ - (q : ℝ) * μ) := by ring
      rw [hshift, hcast, hid]
      have htri := (abs_add_le (s₁ - ((m * q : ℕ) : ℝ) * μ) (s₂ - (q : ℝ) * μ)).trans
        (add_le_add ih (hblock (x + (m * q) • (α : UnitAddCircle))))
      have hrew : (m : ℝ) * E + E = ((m + 1 : ℕ) : ℝ) * E := by push_cast; ring
      linarith
  have hmain := hsplit Q
  set sQ : ℝ := ∑ i ∈ Finset.range (Q * q),
    S.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))
  set sR : ℝ := ∑ i ∈ Finset.range R,
    S.indicator (fun _ => (1 : ℝ)) (x + (Q * q + i) • (α : UnitAddCircle))
  have hsR0 : 0 ≤ sR := Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hsR1 : sR ≤ (R : ℝ) := by
    calc sR ≤ ∑ _i ∈ Finset.range R, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            by_cases h : x + (Q * q + i) • (α : UnitAddCircle) ∈ S <;> simp [h]
      _ = (R : ℝ) := by simp
  have hrem_abs : |sR - (R : ℝ) * μ| ≤ (q : ℝ) := by
    have hRr : (R : ℝ) ≤ (q : ℝ) := by exact_mod_cast hRlt.le
    have hRμ0 : 0 ≤ (R : ℝ) * μ := mul_nonneg (Nat.cast_nonneg R) hμ0
    have hRμ1 : (R : ℝ) * μ ≤ (R : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg R) hμ1
    rw [abs_le]; constructor <;> linarith
  set sM : ℝ := ∑ i ∈ Finset.range M,
    S.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))
  have hsM_eq : sM = sQ + sR := by
    dsimp [sM]; rw [← hMdiv, Finset.sum_range_add]
  have htot : |sM - (M : ℝ) * μ| ≤ (Q : ℝ) * E + (q : ℝ) := by
    have hMr : (M : ℝ) * μ = ((Q * q : ℕ) : ℝ) * μ + (R : ℝ) * μ := by
      rw [← hMdiv]; push_cast; ring
    have hid : sM - (M : ℝ) * μ = (sQ - ((Q * q : ℕ) : ℝ) * μ) + (sR - (R : ℝ) * μ) := by
      rw [hsM_eq, hMr]; ring
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hmain hrem_abs)
  rw [zM_birkhoffAvg_eq]
  change |(M : ℝ)⁻¹ * sM - μ| ≤ E / (q : ℝ) + (q : ℝ) / (M : ℝ)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hblock 0)
  have hQq : (Q : ℝ) * (q : ℝ) ≤ (M : ℝ) := by
    have h1 : Q * q ≤ M := by omega
    exact_mod_cast h1
  have hQE : (Q : ℝ) * E / (M : ℝ) ≤ E / (q : ℝ) := by
    rw [div_le_div_iff₀ hMp hqp]
    calc (Q : ℝ) * E * (q : ℝ) = E * ((Q : ℝ) * (q : ℝ)) := by ring
      _ ≤ E * (M : ℝ) := mul_le_mul_of_nonneg_left hQq hE0
  have hdiv_eq : (M : ℝ)⁻¹ * sM - μ = (sM - (M : ℝ) * μ) / (M : ℝ) := by field_simp
  rw [hdiv_eq, abs_div, abs_of_pos hMp]
  calc |sM - (M : ℝ) * μ| / (M : ℝ)
      ≤ ((Q : ℝ) * E + (q : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right htot hMp.le
    _ = (Q : ℝ) * E / (M : ℝ) + (q : ℝ) / (M : ℝ) := add_div _ _ _
    _ ≤ E / (q : ℝ) + (q : ℝ) / (M : ℝ) := add_le_add hQE le_rfl

private theorem zM_finite_Ico_union_decompose (L : List (ℝ × ℝ))
    (hL : ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) :
    ∃ D : List (ℝ × ℝ),
      D.length ≤ 2 * L.length + 1 ∧
      (∀ p ∈ D, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
      D.Pairwise (fun p₁ p₂ => Disjoint (Ico p₁.1 p₁.2) (Ico p₂.1 p₂.2)) ∧
      (⋃ p ∈ D, Ico p.1 p.2) = (⋃ p ∈ L, Ico p.1 p.2) := by
  let pts : Finset ℝ := ({0, 1} : Finset ℝ) ∪
    (L.toFinset.image Prod.fst) ∪ (L.toFinset.image Prod.snd)
  let s : List ℝ := pts.sort (· ≤ ·)
  have hs_sort : s.Pairwise (· < ·) :=
    ((pts.pairwise_sort (· ≤ ·)).sortedLE.sortedLT_of_nodup (pts.sort_nodup (· ≤ ·))).pairwise
  have hpts_sub : ∀ u ∈ pts, 0 ≤ u ∧ u ≤ 1 := by
    intro u hu
    simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, List.mem_toFinset] at hu
    rcases hu with ((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hL p hp).1, (hL p hp).2.1.trans (hL p hp).2.2⟩
    · exact ⟨(hL p hp).1.trans (hL p hp).2.1, (hL p hp).2.2⟩
  let U : Set ℝ := ⋃ p ∈ L, Ico p.1 p.2
  let k : ℕ := s.length
  let cells : List (ℝ × ℝ) := (List.finRange (k - 1)).map fun i =>
    (s.get ⟨i.1, by omega⟩, s.get ⟨i.1 + 1, by omega⟩)
  have hcells_bounds : ∀ p ∈ cells, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    have h1 : s.get ⟨i.1, by omega⟩ ∈ pts := (pts.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
    have h2 : s.get ⟨i.1 + 1, by omega⟩ ∈ pts := (pts.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
    have hlt : s.get ⟨i.1, by omega⟩ < s.get ⟨i.1 + 1, by omega⟩ :=
      List.pairwise_iff_get.mp hs_sort ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Nat.lt_succ_self _)
    exact ⟨(hpts_sub _ h1).1, hlt, (hpts_sub _ h2).2⟩
  have hcells_disj : cells.Pairwise (fun p₁ p₂ => Disjoint (Ico p₁.1 p₁.2) (Ico p₂.1 p₂.2)) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange (k - 1)).pairwise_of_forall_ne fun i _ j _ hij => ?_
    have hmono : ∀ a b : Fin k, a < b → s.get a < s.get b :=
      List.pairwise_iff_get.mp hs_sort
    have hmono_le : ∀ a b : Fin k, a ≤ b → s.get a ≤ s.get b := fun a b hab =>
      if h : a = b then h ▸ le_rfl else (hmono a b (lt_of_le_of_ne hab h)).le
    refine disjoint_left.mpr fun t ht1 ht2 => ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have : s.get ⟨i.1 + 1, by omega⟩ ≤ s.get ⟨j.1, by omega⟩ :=
        hmono_le ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      linarith [ht1.2, ht2.1]
    · have : s.get ⟨j.1 + 1, by omega⟩ ≤ s.get ⟨i.1, by omega⟩ :=
        hmono_le ⟨j.1 + 1, by omega⟩ ⟨i.1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      linarith [ht2.2, ht1.1]
  have hno_mid : ∀ c ∈ cells, ∀ u ∈ pts, ¬ (c.1 < u ∧ u < c.2) := by
    intro c hc u hu ⟨h1, h2⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    have hus : u ∈ s := (pts.mem_sort (· ≤ ·)).mpr hu
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hus
    have hmono := List.pairwise_iff_get.mp hs_sort
    by_cases hji : j.1 ≤ i.1
    · rcases eq_or_lt_of_le hji with heq | hlt
      · have : j = ⟨i.1, by omega⟩ := Fin.ext heq
        rw [this] at h1; exact lt_irrefl _ h1
      · exact not_lt_of_ge (hmono j ⟨i.1, by omega⟩ (Fin.mk_lt_mk.mpr hlt)).le h1
    · have hge : i.1 + 1 ≤ j.1 := by omega
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext heq.symm
        rw [hjeq] at h2; exact lt_irrefl _ h2
      · exact not_lt_of_ge (hmono ⟨i.1 + 1, by omega⟩ j (Fin.mk_lt_mk.mpr hlt)).le h2
  have hcover : ∀ t ∈ Ico (0 : ℝ) 1, ∃ c ∈ cells, t ∈ Ico c.1 c.2 := by
    intro t ⟨ht0, ht1⟩
    have h0mem : (0 : ℝ) ∈ s := (pts.mem_sort (· ≤ ·)).mpr (by simp [pts])
    have h1mem : (1 : ℝ) ∈ s := (pts.mem_sort (· ≤ ·)).mpr (by simp [pts])
    obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp h0mem
    obtain ⟨j1, hj1⟩ := List.mem_iff_get.mp h1mem
    have hex : ∃ m : ℕ, ∃ hm : m < k, t < s.get ⟨m, hm⟩ := ⟨j1.1, j1.2, hj1 ▸ ht1⟩
    let m : ℕ := zM_find hex
    obtain ⟨hm, htm⟩ := zM_find_spec hex
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hfin : (⟨m, hm⟩ : Fin k) = ⟨0, hm0 ▸ hm⟩ := Fin.ext hm0
      have hle : s.get ⟨0, hm0 ▸ hm⟩ ≤ s.get j0 := by
        rcases eq_or_lt_of_le (Nat.zero_le j0.1) with heq | hlt
        · exact (congrArg s.get (Fin.ext heq)).le
        · exact (List.pairwise_iff_get.mp hs_sort ⟨0, hm0 ▸ hm⟩ j0 (Fin.mk_lt_mk.mpr hlt)).le
      rw [hj0] at hle
      have htlt : t < s.get ⟨0, hm0 ▸ hm⟩ := hfin ▸ htm
      linarith
    have hprev : s.get ⟨m - 1, by omega⟩ ≤ t := by
      by_contra hlt
      exact zM_find_min hex (by omega : m - 1 < m) ⟨by omega, not_le.mp hlt⟩
    refine ⟨(s.get ⟨m - 1, by omega⟩, s.get ⟨m, hm⟩), ?_, hprev, htm⟩
    refine List.mem_map.mpr ⟨⟨m - 1, by omega⟩, List.mem_finRange _, ?_⟩
    have : m - 1 + 1 = m := by omega
    simp [this]
  let decU : ∀ x : ℝ, Decidable (x ∈ U) := fun x => Classical.propDecidable (x ∈ U)
  let D : List (ℝ × ℝ) := cells.filter (fun c => @decide (c.1 ∈ U) (decU c.1))
  have hDlen : D.length ≤ 2 * L.length + 1 := by
    have h1 : D.length ≤ cells.length := List.length_filter_le _ _
    have h2 : cells.length = k - 1 := by simp [cells]
    have h3 : k = pts.card := Finset.length_sort (· ≤ ·)
    have h4 : pts.card ≤ 2 + L.length + L.length := by
      have ha : (({0, 1} : Finset ℝ) ∪ L.toFinset.image Prod.fst).card ≤ 2 + L.length :=
        (Finset.card_union_le _ _).trans (add_le_add Finset.card_le_two
          (Finset.card_image_le.trans (List.toFinset_card_le L)))
      exact (Finset.card_union_le _ _).trans (add_le_add ha
        (Finset.card_image_le.trans (List.toFinset_card_le L)))
    omega
  refine ⟨D, hDlen, fun p hp => hcells_bounds p (List.mem_of_mem_filter hp),
    hcells_disj.filter _, ?_⟩
  ext t
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨c, hcD, htc⟩
    have hc : c ∈ cells := List.mem_of_mem_filter hcD
    have hcU : c.1 ∈ U := @of_decide_eq_true (c.1 ∈ U) (decU c.1) (List.mem_filter.mp hcD).2
    obtain ⟨p, hpL, hcp⟩ := mem_iUnion₂.mp hcU
    refine ⟨p, hpL, hcp.1.trans htc.1, ?_⟩
    by_contra hge
    have hp2_lt : p.2 < c.2 := lt_of_le_of_lt (not_lt.mp hge) htc.2
    have hp2_gt : c.1 < p.2 := hcp.2
    have hp2_pts : p.2 ∈ pts := by
      simp only [pts, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
      exact Or.inr ⟨p, hpL, rfl⟩
    exact hno_mid c hc p.2 hp2_pts ⟨hp2_gt, hp2_lt⟩
  · rintro ⟨p, hpL, htp⟩
    have ht01 : t ∈ Ico (0 : ℝ) 1 :=
      ⟨(hL p hpL).1.trans htp.1, lt_of_lt_of_le htp.2 (hL p hpL).2.2⟩
    obtain ⟨c, hc, htc⟩ := hcover t ht01
    refine ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, htc⟩
    have hc1U : c.1 ∈ U := by
      refine mem_iUnion₂.mpr ⟨p, hpL, ?_, lt_of_le_of_lt htc.1 htp.2⟩
      by_contra hlt
      have hp1_pts : p.1 ∈ pts := by
        simp only [pts, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
        exact Or.inl (Or.inr ⟨p, hpL, rfl⟩)
      exact hno_mid c hc p.1 hp1_pts ⟨not_le.mp hlt, lt_of_le_of_lt htp.1 htc.2⟩
    exact @decide_eq_true (c.1 ∈ U) (decU c.1) hc1U

private theorem zM_disjoint_Ico_volume_and_count (α : ℝ) (E : List (ℝ × ℝ))
    (hEb : ∀ q ∈ E, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1)
    (hEp : E.Pairwise (fun q₁ q₂ => Disjoint (Ico q₁.1 q₁.2) (Ico q₂.1 q₂.2))) :
    (volume ((fun t : ℝ => (t : UnitAddCircle)) '' (⋃ q ∈ E, Ico q.1 q.2))).toReal =
      (E.map fun q => q.2 - q.1).sum ∧
    ∀ {q : ℕ}, 1 ≤ q → ∀ {p : ℤ}, Nat.Coprime p.natAbs q →
      |(q : ℝ) * α - (p : ℝ)| < 1 / (q : ℝ) → ∀ w : UnitAddCircle,
      |(∑ i ∈ Finset.range q,
          ((fun t : ℝ => (t : UnitAddCircle)) '' (⋃ r ∈ E, Ico r.1 r.2)).indicator
            (fun _ => (1 : ℝ)) (w + i • (α : UnitAddCircle))) -
        (q : ℝ) * (E.map fun r => r.2 - r.1).sum| ≤ 4 * (E.length : ℝ) := by
  have hcdisj : ∀ r₁ ∈ E, ∀ r₂ ∈ E, Disjoint (Ico r₁.1 r₁.2) (Ico r₂.1 r₂.2) →
      Disjoint ((fun t : ℝ => (t : UnitAddCircle)) '' Ico r₁.1 r₁.2)
        ((fun t : ℝ => (t : UnitAddCircle)) '' Ico r₂.1 r₂.2) := by
    intro r₁ hr₁ r₂ hr₂ hd
    refine disjoint_left.mpr ?_
    rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
    have hi1 : s₁ ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨(hEb r₁ hr₁).1.trans hs₁.1, lt_of_lt_of_le hs₁.2 (by linarith [(hEb r₁ hr₁).2.2])⟩
    have hi2 : s₂ ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨(hEb r₂ hr₂).1.trans hs₂.1, lt_of_lt_of_le hs₂.2 (by linarith [(hEb r₂ hr₂).2.2])⟩
    have hseq : s₁ = s₂ := (AddCircle.coe_eq_coe_iff_of_mem_Ico hi1 hi2).mp heq.symm
    exact disjoint_left.mp hd hs₁ (hseq ▸ hs₂)
  induction E with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hpr, hprs⟩ := List.pairwise_cons.mp hEp
    have hrb := hEb r List.mem_cons_self
    have hrsb : ∀ u ∈ rs, 0 ≤ u.1 ∧ u.1 < u.2 ∧ u.2 ≤ 1 :=
      fun u hu => hEb u (List.mem_cons_of_mem r hu)
    obtain ⟨hvol_rs, hcnt_rs⟩ := ih hrsb hprs
      (fun r₁ hr₁ r₂ hr₂ hd => hcdisj r₁ (List.mem_cons_of_mem r hr₁)
        r₂ (List.mem_cons_of_mem r hr₂) hd)
    let A : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' Ico r.1 r.2
    let B : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' (⋃ u ∈ rs, Ico u.1 u.2)
    have hdisAB : Disjoint A B := by
      refine disjoint_left.mpr fun w hwA hwB => ?_
      obtain ⟨s, hs, rfl⟩ := hwB
      obtain ⟨u, hurs, hsu⟩ := mem_iUnion₂.mp hs
      exact disjoint_left.mp (hcdisj r List.mem_cons_self u
        (List.mem_cons_of_mem r hurs) (hpr u hurs)) hwA ⟨s, hsu, rfl⟩
    have hAB_eq : (fun t : ℝ => (t : UnitAddCircle)) '' (⋃ u ∈ (r :: rs), Ico u.1 u.2) =
        A ∪ B := by
      simp [A, B, image_union]
    have hBmeas : MeasurableSet B := by
      have hlist : ∀ G : List (ℝ × ℝ), (∀ u ∈ G, u.1 < u.2) →
          MeasurableSet ((fun t : ℝ => (t : UnitAddCircle)) '' (⋃ u ∈ G, Ico u.1 u.2)) := by
        intro G hG
        induction G with
        | nil => simp
        | cons u us ihG =>
          have hcons_eq : (fun t : ℝ => (t : UnitAddCircle)) '' (⋃ v ∈ (u :: us), Ico v.1 v.2) =
              ((fun t : ℝ => (t : UnitAddCircle)) '' Ico u.1 u.2) ∪
              ((fun t : ℝ => (t : UnitAddCircle)) '' (⋃ v ∈ us, Ico v.1 v.2)) := by
            simp [image_union]
          rw [hcons_eq]
          refine MeasurableSet.union ?_ (ihG fun v hv => hG v (List.mem_cons_of_mem u hv))
          have hu : u.1 < u.2 := hG u List.mem_cons_self
          have hsp : Ico u.1 u.2 = {u.1} ∪ Ioo u.1 u.2 := by
            ext s; simp only [mem_Ico, mem_union, mem_singleton_iff, mem_Ioo]
            constructor
            · rintro ⟨h1, h2⟩; exact (eq_or_lt_of_le h1).imp Eq.symm (fun h => ⟨h, h2⟩)
            · rintro (rfl | ⟨h1, h2⟩); exacts [⟨le_rfl, hu⟩, ⟨h1.le, h2⟩]
          rw [hsp, image_union, image_singleton]
          exact (measurableSet_singleton _).union (zM_isOpenMap_coe _ isOpen_Ioo).measurableSet
      exact hlist rs fun u hu => (hrsb u hu).2.1
    have hvolA : volume A = ENNReal.ofReal (r.2 - r.1) :=
      zM_volume_coe_Ico hrb.2.1.le (by linarith)
    constructor
    · rw [hAB_eq, measure_union hdisAB hBmeas,
        ENNReal.toReal_add (zM_volume_ne_top A) (zM_volume_ne_top B), hvolA,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hrb.2.1.le), hvol_rs, List.map_cons, List.sum_cons]
    · intro q hq p hcop herr w
      rw [hAB_eq, List.map_cons, List.sum_cons, List.length_cons]
      set sA : ℝ := ∑ i ∈ Finset.range q,
        A.indicator (fun _ => (1 : ℝ)) (w + i • (α : UnitAddCircle))
      set sB : ℝ := ∑ i ∈ Finset.range q,
        B.indicator (fun _ => (1 : ℝ)) (w + i • (α : UnitAddCircle))
      have hsum_union : (∑ i ∈ Finset.range q,
          (A ∪ B).indicator (fun _ => (1 : ℝ)) (w + i • (α : UnitAddCircle))) = sA + sB := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hA : w + i • (α : UnitAddCircle) ∈ A
        · have hB : w + i • (α : UnitAddCircle) ∉ B := disjoint_left.mp hdisAB hA
          simp [hA, hB]
        · by_cases hB : w + i • (α : UnitAddCircle) ∈ B <;> simp [hA, hB]
      have hid : (sA + sB) - (q : ℝ) * ((r.2 - r.1) + (rs.map fun u => u.2 - u.1).sum) =
          (sA - (q : ℝ) * (r.2 - r.1)) +
            (sB - (q : ℝ) * (rs.map fun u => u.2 - u.1).sum) := by ring
      have hrhs : 4 * ((rs.length + 1 : ℕ) : ℝ) = 4 + 4 * (rs.length : ℝ) := by
        push_cast; ring
      rw [hsum_union, hid, hrhs]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hcnt_rs hq hcop herr w))
      by_cases hr1 : r.2 - r.1 = 1
      · have hruniv : A = univ := by
          have hr0 : r.1 = 0 := by linarith
          have hr2 : r.2 = 1 := by linarith
          simpa [A, hr0, hr2] using AddCircle.coe_image_Ico_eq (p := (1 : ℝ)) (a := (0 : ℝ))
        have hAeq : sA = (q : ℝ) := by simp [sA, hruniv]
        rw [hAeq, hr1, mul_one, sub_self, abs_zero]
        norm_num
      · exact zM_coprime_block_Ico_count hq hcop herr w hrb.2.1.le
          (lt_of_le_of_ne (by linarith) hr1)

private theorem zM_spectrum_subset_Icc_of_isClosed {α : ℝ} (hα : Irrational α)
    {C : Set UnitAddCircle} (hclosed : IsClosed C) :
    spectrum α C ⊆ Icc 0 (volume C).toReal := by
  rintro y ⟨x, times, hmono, htend⟩
  have hy0 : 0 ≤ y := ge_of_tendsto htend
    (Eventually.of_forall fun k => (zM_birkhoffAvg_bounds α C (Nat.succ_pos _) x).1)
  refine ⟨hy0, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨U, hCU, hUo, hUv⟩ := C.exists_isOpen_lt_add
    (zM_volume_ne_top C) (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hUv' : volume U ≤ volume C + ENNReal.ofReal (ε / 2) := hUv.le
  have hpre_open : IsOpen ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' U) :=
    hUo.preimage zM_continuous_coe
  let GoodPair : Type := {p : ℝ × ℝ // 0 < p.2 - p.1 ∧ p.2 - p.1 < 1 / 2 ∧
    (fun t : ℝ => (t : UnitAddCircle)) '' Ico p.1 p.2 ⊆ U}
  have hcover_C : C ⊆ ⋃ p : GoodPair, (fun t : ℝ => (t : UnitAddCircle)) '' Ioo p.1.1 p.1.2 := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico z
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hpre_open t (hCU hz)
    let r : ℝ := min (δ / 2) (1 / 8)
    have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
    have hr2 : (t + r) - (t - r) < 1 / 2 := by
      have h1 : r ≤ 1 / 8 := min_le_right _ _; linarith
    have hsubU : (fun s : ℝ => (s : UnitAddCircle)) '' Ico (t - r) (t + r) ⊆ U := by
      rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine hδsub (Metric.mem_ball.mpr ?_)
      rw [Real.dist_eq, abs_lt]
      have h1 : r ≤ δ / 2 := min_le_left _ _
      constructor <;> linarith
    exact mem_iUnion.mpr ⟨⟨(t - r, t + r), by linarith, hr2, hsubU⟩,
      ⟨t, ⟨by linarith, by linarith⟩, rfl⟩⟩
  obtain ⟨F, hFcov⟩ := hclosed.isCompact.elim_finite_subcover
    (fun p : GoodPair => (fun t : ℝ => (t : UnitAddCircle)) '' Ioo p.1.1 p.1.2)
    (fun _ => zM_isOpenMap_coe _ isOpen_Ioo) hcover_C
  let split01 : ℝ × ℝ → List (ℝ × ℝ) := fun p =>
    let a := Int.fract p.1
    let len := p.2 - p.1
    if a + len ≤ 1 then [(a, a + len)] else [(a, 1), (0, a + len - 1)]
  let L : List (ℝ × ℝ) := F.toList.flatMap fun p => split01 p.1
  have hsplit_eq : ∀ p : ℝ × ℝ, 0 < p.2 - p.1 → p.2 - p.1 < 1 / 2 →
      (∀ q ∈ split01 p, 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1) ∧
      (⋃ q ∈ split01 p, (fun t : ℝ => (t : UnitAddCircle)) '' Ico q.1 q.2) =
        (fun t : ℝ => (t : UnitAddCircle)) '' Ico p.1 p.2 := by
    intro p hp1 hp2
    set a : ℝ := Int.fract p.1
    set len : ℝ := p.2 - p.1
    have ha0 : 0 ≤ a := Int.fract_nonneg p.1
    have ha1 : a < 1 := Int.fract_lt_one p.1
    have hshift : (fun t : ℝ => (t : UnitAddCircle)) '' Ico a (a + len) =
        (fun t : ℝ => (t : UnitAddCircle)) '' Ico p.1 p.2 := by
      have hfl : (⌊p.1⌋ : ℝ) + a = p.1 := Int.floor_add_fract p.1
      ext w
      constructor
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        exact ⟨s + (⌊p.1⌋ : ℝ), ⟨by linarith, by dsimp [len] at hs2; linarith⟩,
          zM_coe_periodic s ⌊p.1⌋⟩
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        have hper := zM_coe_periodic s (-⌊p.1⌋)
        rw [Int.cast_neg, ← sub_eq_add_neg] at hper
        exact ⟨s - (⌊p.1⌋ : ℝ), ⟨by linarith, by dsimp [len]; linarith⟩, hper⟩
    by_cases hle : a + len ≤ 1
    · refine ⟨?_, ?_⟩
      · intro q hq
        simp only [split01, a, len, if_pos hle, List.mem_singleton] at hq
        rw [hq]; exact ⟨ha0, by linarith, hle⟩
      · simp only [split01, a, len, if_pos hle, List.mem_singleton, iUnion_iUnion_eq_left]
        exact hshift
    · have hgt : 1 < a + len := not_le.mp hle
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [split01, a, len, if_neg hle, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨ha0, ha1.le, le_rfl⟩
        · exact ⟨le_rfl, by linarith, by linarith⟩
      · rw [← hshift]
        have hun : (⋃ q ∈ split01 p, (fun t : ℝ => (t : UnitAddCircle)) '' Ico q.1 q.2) =
            ((fun t : ℝ => (t : UnitAddCircle)) '' Ico a 1) ∪
            ((fun t : ℝ => (t : UnitAddCircle)) '' Ico 0 (a + len - 1)) := by
          simp [split01, a, len, if_neg hle]
        rw [hun]
        ext w
        constructor
        · rintro (⟨s, ⟨hs1, hs2⟩, rfl⟩ | ⟨s, ⟨hs1, hs2⟩, rfl⟩)
          · exact ⟨s, ⟨hs1, by linarith⟩, rfl⟩
          · have hper := zM_coe_periodic s 1
            rw [Int.cast_one] at hper
            exact ⟨s + 1, ⟨by linarith, by linarith⟩, hper⟩
        · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
          by_cases hs : s < 1
          · exact Or.inl ⟨s, ⟨hs1, hs⟩, rfl⟩
          · have hper := zM_coe_periodic s (-1)
            rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at hper
            exact Or.inr ⟨s - 1, ⟨by linarith, by linarith⟩, hper⟩
  have hL_bounds : ∀ q ∈ L, 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1 := by
    intro q hq
    obtain ⟨p, -, hqp⟩ := List.mem_flatMap.mp hq
    exact (hsplit_eq p.1 p.2.1 p.2.2.1).1 q hqp
  obtain ⟨D, -, hDb, hDdisj, hDeq⟩ := zM_finite_Ico_union_decompose L hL_bounds
  let V : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' (⋃ q ∈ D, Ico q.1 q.2)
  have hCV : C ⊆ V := by
    intro w hw
    obtain ⟨p, hpF, hwp⟩ := mem_iUnion₂.mp (hFcov hw)
    have hw1 : w ∈ (fun t : ℝ => (t : UnitAddCircle)) '' Ico p.1.1 p.1.2 :=
      image_mono Ioo_subset_Ico_self hwp
    rw [← (hsplit_eq p.1 p.2.1 p.2.2.1).2] at hw1
    obtain ⟨q, hqp, hwq⟩ := mem_iUnion₂.mp hw1
    obtain ⟨s, hs, rfl⟩ := hwq
    refine ⟨s, hDeq.symm ▸ mem_iUnion₂.mpr ⟨q, ?_, hs⟩, rfl⟩
    exact List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr hpF, hqp⟩
  have hVU : V ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hDeq] at hs
    obtain ⟨q, hqL, hsq⟩ := mem_iUnion₂.mp hs
    obtain ⟨p, -, hqp⟩ := List.mem_flatMap.mp hqL
    refine p.2.2.2 ?_
    rw [← (hsplit_eq p.1 p.2.1 p.2.2.1).2]
    exact mem_iUnion₂.mpr ⟨q, hqp, ⟨s, hsq, rfl⟩⟩
  obtain ⟨hVvol, hVcnt⟩ := zM_disjoint_Ico_volume_and_count α D hDb hDdisj
  set μV : ℝ := (D.map fun q => q.2 - q.1).sum
  have hμV_le : μV ≤ (volume C).toReal + ε / 2 := by
    rw [← hVvol]
    calc (volume V).toReal
        ≤ (volume U).toReal := ENNReal.toReal_mono (zM_volume_ne_top U) (measure_mono hVU)
      _ ≤ (volume C + ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨zM_volume_ne_top C, ENNReal.ofReal_ne_top⟩) hUv'
      _ = (volume C).toReal + ε / 2 := by
          rw [ENNReal.toReal_add (zM_volume_ne_top C) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (half_pos hε).le]
  have hμV0 : 0 ≤ μV := hVvol ▸ ENNReal.toReal_nonneg
  have hμV1 : μV ≤ 1 := by
    rw [← hVvol]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (zM_volume_le_one V)
  let numD : ℝ := 16 * ((D.length : ℝ) + 1)
  let Q₀ : ℕ := max 1 (⌈numD / ε⌉₊ + 1)
  have hex_q : ∃ q : ℕ, Q₀ ≤ q ∧ ∃ p : ℤ, Nat.Coprime p.natAbs q ∧
      |(q : ℝ) * α - (p : ℝ)| < 1 / (q : ℝ) := by
    let bad : Finset ℕ := Finset.Ico 1 Q₀
    have hpos_r : ∀ r : ℕ, 1 ≤ r →
        0 < min (Int.fract ((r : ℝ) * α)) (1 - Int.fract ((r : ℝ) * α)) := by
      intro r hr
      have hne0 : Int.fract ((r : ℝ) * α) ≠ 0 := by
        intro h0
        have he : (r : ℝ) * α = (⌊(r : ℝ) * α⌋ : ℝ) := by
          linarith [Int.floor_add_fract ((r : ℝ) * α)]
        have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact hα ⟨(⌊(r : ℝ) * α⌋ : ℚ) / (r : ℚ), by
          rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_iff hr0]; linarith⟩
      exact lt_min (lt_of_le_of_ne (Int.fract_nonneg _) hne0.symm)
        (sub_pos.mpr (Int.fract_lt_one _))
    have hmin : ∃ η : ℝ, 0 < η ∧ ∀ r ∈ bad, ∀ p : ℤ, η ≤ |(r : ℝ) * α - (p : ℝ)| := by
      by_cases hne : bad.Nonempty
      · let g : ℕ → ℝ := fun r => min (Int.fract ((r : ℝ) * α)) (1 - Int.fract ((r : ℝ) * α))
        obtain ⟨r₀, hr₀, hminr⟩ := bad.exists_min_image g hne
        refine ⟨g r₀, hpos_r r₀ (Finset.mem_Ico.mp hr₀).1, fun r hr p => ?_⟩
        refine (hminr r hr).trans ?_
        set fr : ℝ := Int.fract ((r : ℝ) * α)
        set k : ℤ := ⌊(r : ℝ) * α⌋ - p
        have heq : (r : ℝ) * α - (p : ℝ) = (k : ℝ) + fr := by
          have hfl := Int.floor_add_fract ((r : ℝ) * α)
          have hkr : (k : ℝ) = (⌊(r : ℝ) * α⌋ : ℝ) - (p : ℝ) := Int.cast_sub _ _
          rw [hkr]; dsimp [fr]; linarith
        rw [heq]
        have hfr0 : 0 ≤ fr := Int.fract_nonneg _
        have hfr1 : fr < 1 := Int.fract_lt_one _
        by_cases hk0 : 0 ≤ k
        · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
          rw [abs_of_nonneg (by linarith)]
          exact (min_le_left _ _).trans (by linarith)
        · have hk1 : k ≤ -1 := by omega
          have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
          rw [abs_of_neg (by linarith)]
          exact (min_le_right _ _).trans (by linarith)
      · exact ⟨1, one_pos, fun r hr => False.elim (hne ⟨r, hr⟩)⟩
    obtain ⟨η, hη, hηb⟩ := hmin
    let Q₁ : ℕ := max Q₀ (⌈1 / η⌉₊ + 1)
    have hQ₁ : 1 ≤ Q₁ := le_trans (le_max_left 1 _) (le_max_left _ _)
    obtain ⟨q, hq1, hqle, p, hcop, herr⟩ := zM_dirichlet_approx α Q₁ hQ₁
    have hqge : Q₀ ≤ q := by
      by_contra hlt
      have hbad : q ∈ bad := Finset.mem_Ico.mpr ⟨hq1, not_le.mp hlt⟩
      have hge := hηb q hbad p
      have hQ₁gt : 1 / η < (Q₁ : ℝ) := by
        have h1 : 1 / η < (⌈1 / η⌉₊ + 1 : ℝ) := by
          linarith [Nat.le_ceil (1 / η)]
        exact lt_of_lt_of_le h1 (by exact_mod_cast le_max_right Q₀ (⌈1 / η⌉₊ + 1))
      have hltη : 1 / (Q₁ : ℝ) < η := (one_div_lt (by positivity) hη).mpr hQ₁gt
      linarith
    have hqp : (0 : ℝ) < (q : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
    exact ⟨q, hqge, p, hcop,
      herr.trans_le (one_div_le_one_div_of_le hqp (by exact_mod_cast hqle))⟩
  obtain ⟨q, hqQ, p, hcop, herr⟩ := hex_q
  have hq1 : 1 ≤ q := le_trans (le_max_left 1 _) hqQ
  have hEq : 4 * (D.length : ℝ) / (q : ℝ) ≤ ε / 4 := by
    have hQ₀ge : numD / ε ≤ (q : ℝ) := by
      have h1 : numD / ε ≤ ((⌈numD / ε⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil (numD / ε)]
      have h2 : ((⌈numD / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (Q₀ : ℝ) := by
        exact_mod_cast le_max_right 1 (⌈numD / ε⌉₊ + 1)
      exact (h1.trans h2).trans (by exact_mod_cast hqQ)
    have hqp : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
    rw [div_le_div_iff₀ hqp (by norm_num : (0 : ℝ) < 4)]
    have h1 : numD ≤ (q : ℝ) * ε := (div_le_iff₀ hε).mp hQ₀ge
    dsimp [numD] at h1; nlinarith
  have hle_V : ∀ k : ℕ, birkhoffAvg α C (times k + 1) x ≤
      μV + ε / 4 + (q : ℝ) / ((times k + 1 : ℕ) : ℝ) := by
    intro k
    have hmonoC : birkhoffAvg α C (times k + 1) x ≤ birkhoffAvg α V (times k + 1) x := by
      rw [zM_birkhoffAvg_eq, zM_birkhoffAvg_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
      exact indicator_le_indicator_of_subset hCV (fun _ => zero_le_one) _
    have havg := (abs_le.mp (zM_block_to_prefix_avg hq1 hμV0 hμV1
      (fun w => hVcnt hq1 hcop herr w) x (Nat.succ_pos (times k)))).2
    linarith
  have hrhs : Tendsto (fun k : ℕ => μV + ε / 4 + (q : ℝ) / ((times k + 1 : ℕ) : ℝ))
      atTop (nhds (μV + ε / 4)) := by
    have h0 : Tendsto (fun k : ℕ => (q : ℝ) * (1 / ((times k + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      have hi : Tendsto ((fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ times) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hmono.tendsto_atTop
      have hi' : Tendsto (fun k : ℕ => (1 : ℝ) / ((times k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hi
      simpa using hi'.const_mul (q : ℝ)
    simpa [div_eq_mul_inv] using h0.const_add (μV + ε / 4)
  have hyle : y ≤ μV + ε / 4 := le_of_tendsto_of_tendsto' htend hrhs hle_V
  linarith

private theorem zM_a_ge_16 {a : ℕ → ℕ} (ha : IsRapidQuotients a) (n : ℕ) : 16 ≤ a n :=
  le_trans (by
    calc 16 = 16 ^ 1 := (pow_one 16).symm
      _ ≤ 16 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le n)))
    (ha n)

private theorem zM_four_add_lt_a {a : ℕ → ℕ} (ha : IsRapidQuotients a) (k : ℕ) :
    4 ^ (k + 1) + 4 < a k := by
  have h4 : 4 ≤ 4 ^ (k + 1) := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
  have h16 : 16 ^ (k + 1) = 4 ^ (k + 1) * 4 ^ (k + 1) := by
    rw [← Nat.mul_pow]
  have hlt : 4 ^ (k + 1) + 4 < 16 ^ (k + 1) := by rw [h16]; nlinarith
  exact lt_of_lt_of_le hlt (ha k)

private theorem zM_convDen_pos {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    ∀ n : ℕ, 1 ≤ convDen a n
  | 0 => le_rfl
  | 1 => le_trans (by norm_num) (zM_a_ge_16 ha 0)
  | n + 2 => le_trans (zM_convDen_pos ha n) (Nat.le_add_left _ _)

private theorem zM_convDen_step_ge (a : ℕ → ℕ) (n : ℕ) :
    a n * convDen a n ≤ convDen a (n + 1) := by
  cases n with
  | zero => simp [convDen]
  | succ m => simp [convDen]

private theorem zM_convDen_mono {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    Monotone (convDen a) :=
  monotone_nat_of_le_succ fun n => by
    have h1 : 1 * convDen a n ≤ a n * convDen a n :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) (zM_a_ge_16 ha n))
    rw [one_mul] at h1
    exact h1.trans (zM_convDen_step_ge a n)

private theorem zM_convDen_strictMono {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    StrictMono (convDen a) :=
  strictMono_nat_of_lt_succ fun n => by
    have hpos := zM_convDen_pos ha n
    have ha16 := zM_a_ge_16 ha n
    have hstep := zM_convDen_step_ge a n
    nlinarith

private theorem zM_convDen_step_le {a : ℕ → ℕ} (ha : IsRapidQuotients a) (n : ℕ) :
    convDen a (n + 1) ≤ (a n + 1) * convDen a n := by
  cases n with
  | zero => simp [convDen]
  | succ m =>
    have hle : convDen a m ≤ convDen a (m + 1) := zM_convDen_mono ha (Nat.le_succ m)
    simp only [convDen, add_mul, one_mul]
    exact Nat.add_le_add_left hle _

private theorem zM_convDen_ge_pow {a : ℕ → ℕ} (ha : IsRapidQuotients a) (n : ℕ) :
    16 ^ n ≤ convDen a n := by
  induction n with
  | zero => simp [convDen]
  | succ m ih =>
    calc 16 ^ (m + 1) = 16 * 16 ^ m := by rw [pow_succ, mul_comm]
      _ ≤ a m * convDen a m := Nat.mul_le_mul (zM_a_ge_16 ha m) ih
      _ ≤ convDen a (m + 1) := zM_convDen_step_ge a m

private theorem zM_convDen_rec_pos (a : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    convDen a (k + 1) = a k * convDen a k + convDen a (k - 1) := by
  cases k with
  | zero => omega
  | succ m => rfl

private theorem zM_convNum_rec_pos (a : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    convNum a (k + 1) = a k * convNum a k + convNum a (k - 1) := by
  cases k with
  | zero => omega
  | succ m => rfl

private theorem zM_conv_det (a : ℕ → ℕ) (n : ℕ) :
    (convNum a (n + 1) : ℤ) * (convDen a n : ℤ) -
      (convNum a n : ℤ) * (convDen a (n + 1) : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [convNum, convDen]
  | succ m ih =>
    simp only [convNum, convDen, Nat.cast_add, Nat.cast_mul, pow_succ]
    linarith

private theorem zM_conv_coprime (a : ℕ → ℕ) (n : ℕ) :
    Nat.Coprime (convNum a n) (convDen a n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g : ℕ := Nat.gcd (convNum a n) (convDen a n)
  have hgp : (g : ℤ) ∣ (convNum a n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hgq : (g : ℤ) ∣ (convDen a n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hdvd : (g : ℤ) ∣ (-1 : ℤ) ^ n := by
    rw [← zM_conv_det a n]
    exact dvd_sub (dvd_mul_of_dvd_right hgq _) (dvd_mul_of_dvd_left hgp _)
  have h1 : g ∣ ((-1 : ℤ) ^ n).natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
  have habs : ((-1 : ℤ) ^ n).natAbs = 1 := by simp
  rw [habs] at h1
  exact Nat.dvd_one.mp h1

private theorem zM_conv_ratio_diff {a : ℕ → ℕ} (ha : IsRapidQuotients a) (n : ℕ) :
    (convNum a (n + 1) : ℝ) / (convDen a (n + 1) : ℝ) -
      (convNum a n : ℝ) / (convDen a n : ℝ) =
      (-1 : ℝ) ^ n / ((convDen a n : ℝ) * (convDen a (n + 1) : ℝ)) := by
  have hq0 : (0 : ℝ) < (convDen a n : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha n))
  have hq1 : (0 : ℝ) < (convDen a (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha (n + 1)))
  have hdet : (convNum a (n + 1) : ℝ) * (convDen a n : ℝ) -
      (convNum a n : ℝ) * (convDen a (n + 1) : ℝ) = (-1 : ℝ) ^ n := by
    exact_mod_cast zM_conv_det a n
  rw [div_sub_div _ _ hq1.ne' hq0.ne', mul_comm (convDen a (n + 1) : ℝ)]
  congr 1
  linarith

private theorem zM_conv_tendsto {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    Tendsto (fun n : ℕ => (convNum a n : ℝ) / (convDen a n : ℝ))
      atTop (nhds (rapidAngle a)) := by
  let f : ℕ → ℝ := fun n => (convNum a n : ℝ) / (convDen a n : ℝ)
  have hstep : ∀ n : ℕ, dist (f n) (f (n + 1)) ≤ (1 : ℝ) * (1 / 16 : ℝ) ^ n := by
    intro n
    rw [Real.dist_eq, ← abs_neg, neg_sub, zM_conv_ratio_diff ha n, abs_div]
    have habs1 : |(-1 : ℝ) ^ n| = 1 := by simp
    have hqn : (16 : ℝ) ^ n ≤ (convDen a n : ℝ) := by exact_mod_cast zM_convDen_ge_pow ha n
    have hqn1 : (1 : ℝ) ≤ (convDen a (n + 1) : ℝ) := by
      exact_mod_cast zM_convDen_pos ha (n + 1)
    have hprod : (16 : ℝ) ^ n ≤ (convDen a n : ℝ) * (convDen a (n + 1) : ℝ) :=
      le_trans (by linarith) (mul_le_mul hqn hqn1 zero_le_one (by positivity))
    rw [habs1, abs_of_pos (lt_of_lt_of_le (by positivity) hprod), one_mul, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hprod
  have hcauchy : CauchySeq f :=
    cauchySeq_of_le_geometric (1 / 16 : ℝ) 1 (by norm_num) hstep
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete hcauchy
  have heq : rapidAngle a = α := hα.limUnder_eq
  exact heq ▸ hα

private noncomputable def zM_prevErr (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => convErr a k

private theorem zM_convErr_step (a : ℕ → ℕ) (n : ℕ) :
    zM_prevErr a n = (a n : ℝ) * convErr a n + convErr a (n + 1) := by
  cases n with
  | zero =>
    simp only [zM_prevErr, convErr, convDen, convNum, pow_zero, Nat.cast_zero]
    ring
  | succ m =>
    simp only [zM_prevErr, convErr, convDen, convNum, Nat.cast_add, Nat.cast_mul, pow_succ]
    ring

private theorem zM_convErr_conservation (a : ℕ → ℕ) (n : ℕ) :
    (convDen a (n + 1) : ℝ) * convErr a n + (convDen a n : ℝ) * convErr a (n + 1) = 1 := by
  have hdet : (convNum a (n + 1) : ℝ) * (convDen a n : ℝ) -
      (convNum a n : ℝ) * (convDen a (n + 1) : ℝ) = (-1 : ℝ) ^ n := by
    exact_mod_cast zM_conv_det a n
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  calc (convDen a (n + 1) : ℝ) * convErr a n + (convDen a n : ℝ) * convErr a (n + 1)
      = (-1 : ℝ) ^ n * ((convNum a (n + 1) : ℝ) * (convDen a n : ℝ) -
          (convNum a n : ℝ) * (convDen a (n + 1) : ℝ)) := by
        simp only [convErr, pow_succ]; ring
    _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ n := by rw [hdet]
    _ = 1 := hsq

private theorem zM_convErr_pos {a : ℕ → ℕ} (ha : IsRapidQuotients a) (n : ℕ) :
    0 < convErr a n := by
  let f : ℕ → ℝ := fun k => (convNum a k : ℝ) / (convDen a k : ℝ)
  have hf : Tendsto f atTop (nhds (rapidAngle a)) := zM_conv_tendsto ha
  have hqpos : ∀ k : ℕ, (0 : ℝ) < (convDen a k : ℝ) := fun k =>
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha k))
  have heven_mono : StrictMono (fun m : ℕ => f (2 * m)) :=
    strictMono_nat_of_lt_succ fun m => by
      have h1 := zM_conv_ratio_diff ha (2 * m)
      have h2 := zM_conv_ratio_diff ha (2 * m + 1)
      rw [Even.neg_one_pow ⟨m, by ring⟩] at h1
      rw [Odd.neg_one_pow ⟨m, rfl⟩, neg_div] at h2
      have hqlt : (convDen a (2 * m) : ℝ) < (convDen a (2 * m + 2) : ℝ) := by
        exact_mod_cast zM_convDen_strictMono ha (by omega : 2 * m < 2 * m + 2)
      have hlt : (convDen a (2 * m) : ℝ) * (convDen a (2 * m + 1) : ℝ) <
          (convDen a (2 * m + 1) : ℝ) * (convDen a (2 * m + 2) : ℝ) := by
        nlinarith [hqpos (2 * m + 1)]
      have hinv := one_div_lt_one_div_of_lt (mul_pos (hqpos _) (hqpos _)) hlt
      have he : 2 * (m + 1) = 2 * m + 2 := by omega
      change f (2 * m) < f (2 * (m + 1))
      rw [he]; dsimp [f] at h1 h2 ⊢; linarith
  have hodd_anti : StrictAnti (fun m : ℕ => f (2 * m + 1)) :=
    strictAnti_nat_of_succ_lt fun m => by
      have h1 := zM_conv_ratio_diff ha (2 * m + 1)
      have h2 := zM_conv_ratio_diff ha (2 * m + 2)
      rw [Odd.neg_one_pow ⟨m, rfl⟩, neg_div] at h1
      have hev : Even (2 * m + 2) := ⟨m + 1, by ring⟩
      rw [hev.neg_one_pow] at h2
      have hqlt : (convDen a (2 * m + 1) : ℝ) < (convDen a (2 * m + 3) : ℝ) := by
        exact_mod_cast zM_convDen_strictMono ha (by omega : 2 * m + 1 < 2 * m + 3)
      have hlt : (convDen a (2 * m + 1) : ℝ) * (convDen a (2 * m + 2) : ℝ) <
          (convDen a (2 * m + 2) : ℝ) * (convDen a (2 * m + 3) : ℝ) := by
        nlinarith [hqpos (2 * m + 2)]
      have hinv := one_div_lt_one_div_of_lt (mul_pos (hqpos _) (hqpos _)) hlt
      have he : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      change f (2 * (m + 1) + 1) < f (2 * m + 1)
      rw [he]; dsimp [f] at h1 h2 ⊢; linarith
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h2mono : StrictMono (fun k : ℕ => 2 * k) :=
      strictMono_nat_of_lt_succ fun k => by omega
    have hsub_t : Tendsto (fun k : ℕ => f (2 * k)) atTop (nhds (rapidAngle a)) :=
      hf.comp h2mono.tendsto_atTop
    have hle : f (2 * (m + 1)) ≤ rapidAngle a :=
      ge_of_tendsto hsub_t (eventually_atTop.mpr ⟨m + 1, fun k hk => heven_mono.monotone hk⟩)
    have hlt : f (2 * m) < rapidAngle a := lt_of_lt_of_le (heven_mono (Nat.lt_succ_self m)) hle
    have hpos : 0 < (convDen a (2 * m) : ℝ) * rapidAngle a - (convNum a (2 * m) : ℝ) := by
      have h1 : (convNum a (2 * m) : ℝ) < rapidAngle a * (convDen a (2 * m) : ℝ) :=
        (div_lt_iff₀ (hqpos (2 * m))).mp hlt
      linarith
    rw [convErr, Even.neg_one_pow ⟨m, by ring⟩, one_mul]
    exact hpos
  · have hsub_t : Tendsto (fun k : ℕ => f (2 * k + 1)) atTop (nhds (rapidAngle a)) :=
      hf.comp (strictMono_nat_of_lt_succ
        (fun k => by omega : ∀ k, 2 * k + 1 < 2 * (k + 1) + 1)).tendsto_atTop
    have hge : rapidAngle a ≤ f (2 * (m + 1) + 1) :=
      le_of_tendsto hsub_t (eventually_atTop.mpr ⟨m + 1, fun k hk => hodd_anti.antitone hk⟩)
    have hgt : rapidAngle a < f (2 * m + 1) := lt_of_le_of_lt hge (hodd_anti (Nat.lt_succ_self m))
    have hneg : (convDen a (2 * m + 1) : ℝ) * rapidAngle a - (convNum a (2 * m + 1) : ℝ) < 0 := by
      have h1 : rapidAngle a * (convDen a (2 * m + 1) : ℝ) < (convNum a (2 * m + 1) : ℝ) :=
        (lt_div_iff₀ (hqpos (2 * m + 1))).mp hgt
      linarith
    rw [convErr, Odd.neg_one_pow ⟨m, rfl⟩]
    linarith

private theorem zM_prevErr_pos {a : ℕ → ℕ} (ha : IsRapidQuotients a) (k : ℕ) :
    0 < zM_prevErr a k := by
  cases k with
  | zero => exact one_pos
  | succ m => exact zM_convErr_pos ha m

private theorem zM_convErr_ratio {a : ℕ → ℕ} (ha : IsRapidQuotients a) (n : ℕ) :
    (a n : ℝ) * convErr a n < zM_prevErr a n ∧
      zM_prevErr a n < ((a n : ℝ) + 1) * convErr a n := by
  have h1 := zM_convErr_step a n
  have h2 := zM_convErr_step a (n + 1)
  have hp1 := zM_convErr_pos ha n
  have hp2 := zM_convErr_pos ha (n + 1)
  have hp3 := zM_convErr_pos ha (n + 2)
  have ha1 : (16 : ℝ) ≤ (a (n + 1) : ℝ) := by exact_mod_cast zM_a_ge_16 ha (n + 1)
  have hlt : convErr a (n + 1) < convErr a n := by
    change convErr a n = _ at h2
    nlinarith
  exact ⟨by linarith, by nlinarith⟩

private theorem zM_convErr_anti {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    Antitone (convErr a) :=
  antitone_nat_of_succ_le fun n => by
    have h1 := (zM_convErr_ratio ha (n + 1)).1
    have ha1 : (16 : ℝ) ≤ (a (n + 1) : ℝ) := by exact_mod_cast zM_a_ge_16 ha (n + 1)
    have hp := zM_convErr_pos ha (n + 1)
    change _ < convErr a n at h1
    nlinarith

private theorem zM_convErr_lt_inv_den {a : ℕ → ℕ} (ha : IsRapidQuotients a) (n : ℕ) :
    convErr a n < 1 / (convDen a (n + 1) : ℝ) := by
  have hcons := zM_convErr_conservation a n
  have hqpos : (0 : ℝ) < (convDen a (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha (n + 1)))
  have hrem : 0 < (convDen a n : ℝ) * convErr a (n + 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha n)))
      (zM_convErr_pos ha (n + 1))
  rw [lt_div_iff₀ hqpos]
  linarith

private theorem zM_convErr_abs {a : ℕ → ℕ} (ha : IsRapidQuotients a) (n : ℕ) :
    |(convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ)| = convErr a n := by
  have hpos := zM_convErr_pos ha n
  have heq : |convErr a n| = |(convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ)| := by
    simp [convErr, abs_mul]
  rw [← heq, abs_of_pos hpos]

private theorem zM_convErr_tendsto_zero {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    Tendsto (convErr a) atTop (nhds 0) := by
  refine squeeze_zero (fun n => (zM_convErr_pos ha n).le)
    (fun n => (zM_convErr_lt_inv_den ha n).le.trans
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast zM_convDen_ge_pow ha (n + 1) : (16 : ℝ) ^ (n + 1) ≤ _))) ?_
  have h0 : Tendsto (fun n : ℕ => (1 / 16 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  simpa [one_div_pow] using h0

private theorem zM_prevErr_tendsto_zero {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    Tendsto (zM_prevErr a) atTop (nhds 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact zM_convErr_tendsto_zero ha

private theorem zM_rapidAngle_mem_Ioo {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    rapidAngle a ∈ Ioo (0 : ℝ) (1 / 16) := by
  have heq : convErr a 0 = rapidAngle a := by simp [convErr, convDen, convNum]
  have hpos : 0 < rapidAngle a := heq ▸ zM_convErr_pos ha 0
  have hlt : convErr a 0 < 1 / (convDen a 1 : ℝ) := zM_convErr_lt_inv_den ha 0
  have hle : 1 / (convDen a 1 : ℝ) ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast zM_a_ge_16 ha 0)
  exact ⟨hpos, heq ▸ lt_of_lt_of_le hlt hle⟩

private theorem zM_rapidAngle_irrational {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    Irrational (rapidAngle a) := by
  rintro ⟨q, hq⟩
  let v : ℕ := q.den
  have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr q.pos
  have hpow : v < 16 ^ (v + 1) := by
    induction v with
    | zero => norm_num
    | succ m ih =>
      have h1 : 1 ≤ 16 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]; omega
  have hvlt : (v : ℝ) < (convDen a (v + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hpow (zM_convDen_ge_pow ha (v + 1))
  have herr_pos : 0 < |(convDen a v : ℝ) * rapidAngle a - (convNum a v : ℝ)| := by
    rw [zM_convErr_abs ha v]; exact zM_convErr_pos ha v
  have herr_lt : |(convDen a v : ℝ) * rapidAngle a - (convNum a v : ℝ)| < 1 / (v : ℝ) := by
    rw [zM_convErr_abs ha v]
    exact (zM_convErr_lt_inv_den ha v).trans (one_div_lt_one_div_of_lt hvpos hvlt)
  have hqeq : rapidAngle a = (q.num : ℝ) / (v : ℝ) := by
    rw [← hq]; exact Rat.cast_def q
  let N : ℤ := (convDen a v : ℤ) * q.num - (convNum a v : ℤ) * (v : ℤ)
  have hNeq : (N : ℝ) = (v : ℝ) * ((convDen a v : ℝ) * rapidAngle a - (convNum a v : ℝ)) := by
    rw [hqeq]; dsimp [N]; push_cast; field_simp
  have hNabs : 0 < |(N : ℝ)| ∧ |(N : ℝ)| < 1 := by
    rw [hNeq, abs_mul, abs_of_pos hvpos]
    refine ⟨mul_pos hvpos herr_pos, ?_⟩
    calc (v : ℝ) * |(convDen a v : ℝ) * rapidAngle a - (convNum a v : ℝ)|
        < (v : ℝ) * (1 / (v : ℝ)) := mul_lt_mul_of_pos_left herr_lt hvpos
      _ = 1 := mul_one_div_cancel hvpos.ne'
  have hN0 : N ≠ 0 := fun h => by simp [h] at hNabs
  have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN0
  linarith

private theorem zM_conv_congr {a b : ℕ → ℕ} :
    ∀ k : ℕ, (∀ i < k, a i = b i) → convNum a k = convNum b k ∧ convDen a k = convDen b k
  | 0, _ => ⟨rfl, rfl⟩
  | 1, h => ⟨rfl, h 0 Nat.zero_lt_one⟩
  | m + 2, h => by
    obtain ⟨hp1, hq1⟩ := zM_conv_congr (m + 1) (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨hp0, hq0⟩ := zM_conv_congr m
      (fun i hi => h i (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hi)))
    have hm : a (m + 1) = b (m + 1) := h (m + 1) (Nat.lt_succ_self _)
    simp [convNum, convDen, hp1, hq1, hp0, hq0, hm]

private theorem zM_rapidAngle_injOn : Set.InjOn rapidAngle {a | IsRapidQuotients a} := by
  intro a ha b hb hab
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hfloor : ∀ c : ℕ → ℕ, IsRapidQuotients c →
        ⌊zM_prevErr c n / convErr c n⌋₊ = c n := by
      intro c hc
      obtain ⟨h1, h2⟩ := zM_convErr_ratio hc n
      have hpos := zM_convErr_pos hc n
      have hle : (c n : ℝ) ≤ zM_prevErr c n / convErr c n := (le_div_iff₀ hpos).mpr h1.le
      have hlt : zM_prevErr c n / convErr c n < (c n : ℝ) + 1 := (div_lt_iff₀ hpos).mpr h2
      exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hle)).mpr ⟨hle, hlt⟩
    obtain ⟨hpn, hqn⟩ := zM_conv_congr n ih
    have herr_eq : convErr a n = convErr b n := by simp [convErr, hpn, hqn, hab]
    have hprev_eq : zM_prevErr a n = zM_prevErr b n := by
      cases n with
      | zero => rfl
      | succ m =>
        obtain ⟨hpm, hqm⟩ := zM_conv_congr m (fun i hi => ih i (Nat.lt_succ_of_lt hi))
        simp [zM_prevErr, convErr, hpm, hqm, hab]
    rw [← hfloor a ha, ← hfloor b hb, herr_eq, hprev_eq]

private theorem zM_best_approx {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ} (hk : 1 ≤ k)
    {d p : ℤ} (hd0 : d ≠ 0) (hdlt : d.natAbs < convDen a k) :
    zM_prevErr a k ≤ |(d : ℝ) * rapidAngle a - (p : ℝ)| := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  change convErr a n ≤ _
  have hdet := zM_conv_det a n
  have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  let u : ℤ := (-1 : ℤ) ^ n * (d * (convNum a (n + 1) : ℤ) - p * (convDen a (n + 1) : ℤ))
  let v : ℤ := (-1 : ℤ) ^ n * (p * (convDen a n : ℤ) - d * (convNum a n : ℤ))
  have hduv : u * (convDen a n : ℤ) + v * (convDen a (n + 1) : ℤ) = d := by
    calc u * (convDen a n : ℤ) + v * (convDen a (n + 1) : ℤ)
        = d * ((-1 : ℤ) ^ n * ((convNum a (n + 1) : ℤ) * (convDen a n : ℤ) -
            (convNum a n : ℤ) * (convDen a (n + 1) : ℤ))) := by dsimp [u, v]; ring
      _ = d * ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) := by rw [hdet]
      _ = d := by rw [hsq, mul_one]
  have hpuv : u * (convNum a n : ℤ) + v * (convNum a (n + 1) : ℤ) = p := by
    calc u * (convNum a n : ℤ) + v * (convNum a (n + 1) : ℤ)
        = p * ((-1 : ℤ) ^ n * ((convNum a (n + 1) : ℤ) * (convDen a n : ℤ) -
            (convNum a n : ℤ) * (convDen a (n + 1) : ℤ))) := by dsimp [u, v]; ring
      _ = p * ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) := by rw [hdet]
      _ = p := by rw [hsq, mul_one]
  have hexpr : |(d : ℝ) * rapidAngle a - (p : ℝ)| =
      |(u : ℝ) * convErr a n - (v : ℝ) * convErr a (n + 1)| := by
    have hdr : (d : ℝ) = (u : ℝ) * (convDen a n : ℝ) + (v : ℝ) * (convDen a (n + 1) : ℝ) := by
      exact_mod_cast hduv.symm
    have hpr : (p : ℝ) = (u : ℝ) * (convNum a n : ℝ) + (v : ℝ) * (convNum a (n + 1) : ℝ) := by
      exact_mod_cast hpuv.symm
    have hsqR : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
    have hid : (d : ℝ) * rapidAngle a - (p : ℝ) =
        (-1 : ℝ) ^ n * ((u : ℝ) * convErr a n - (v : ℝ) * convErr a (n + 1)) := by
      rw [hdr, hpr]
      simp only [convErr, pow_succ]
      calc ((u : ℝ) * (convDen a n : ℝ) + (v : ℝ) * (convDen a (n + 1) : ℝ)) * rapidAngle a -
              ((u : ℝ) * (convNum a n : ℝ) + (v : ℝ) * (convNum a (n + 1) : ℝ))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
              ((u : ℝ) * ((convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ)) +
               (v : ℝ) * ((convDen a (n + 1) : ℝ) * rapidAngle a - (convNum a (n + 1) : ℝ))) := by
            rw [hsqR, one_mul]; ring
        _ = (-1 : ℝ) ^ n *
              ((u : ℝ) * ((-1 : ℝ) ^ n *
                ((convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ))) -
               (v : ℝ) * ((-1 : ℝ) ^ n * (-1 : ℝ) *
                ((convDen a (n + 1) : ℝ) * rapidAngle a - (convNum a (n + 1) : ℝ)))) := by ring
    rw [hid, abs_mul]
    simp
  rw [hexpr]
  have hβ0 := zM_convErr_pos ha n
  have hβ1 := zM_convErr_pos ha (n + 1)
  have hdabs : |d| < (convDen a (n + 1) : ℤ) := by
    have h1 : (d.natAbs : ℤ) < (convDen a (n + 1) : ℤ) := by exact_mod_cast hdlt
    rwa [Int.natCast_natAbs] at h1
  have hq0z : (1 : ℤ) ≤ (convDen a n : ℤ) := by exact_mod_cast zM_convDen_pos ha n
  have hq1z : (1 : ℤ) ≤ (convDen a (n + 1) : ℤ) := by exact_mod_cast zM_convDen_pos ha (n + 1)
  rcases eq_or_ne u 0 with hu0 | hu0
  · exfalso
    have hv0 : v ≠ 0 := fun hv => hd0 (by rw [hu0, hv] at hduv; simpa using hduv.symm)
    have hv1 : (1 : ℤ) ≤ |v| := Int.one_le_abs hv0
    have hdge : (convDen a (n + 1) : ℤ) ≤ |d| := by
      rw [← hduv, hu0, zero_mul, zero_add, abs_mul,
        abs_of_pos (show (0 : ℤ) < (convDen a (n + 1) : ℤ) by linarith)]
      nlinarith
    linarith
  · rcases lt_or_gt_of_ne hu0 with huneg | hupos
    · have hvpos : 0 ≤ v := by
        by_contra hvn
        have hv1 : v ≤ -1 := by omega
        have hu1 : u ≤ -1 := by omega
        have hsum : u * (convDen a n : ℤ) + v * (convDen a (n + 1) : ℤ) <
            -(convDen a (n + 1) : ℤ) := by nlinarith
        rw [hduv] at hsum
        linarith [(abs_lt.mp hdabs).1]
      have hur : (u : ℝ) ≤ -1 := by exact_mod_cast (by omega : u ≤ -1)
      have hvr : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvpos
      rw [abs_of_neg (by nlinarith)]
      nlinarith
    · have hvneg : v ≤ 0 := by
        by_contra hvp
        have hv1 : 1 ≤ v := by omega
        have hu1 : 1 ≤ u := by omega
        have hsum : (convDen a (n + 1) : ℤ) <
            u * (convDen a n : ℤ) + v * (convDen a (n + 1) : ℤ) := by nlinarith
        rw [hduv] at hsum
        linarith [(abs_lt.mp hdabs).2]
      have hur : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
      have hvr : (v : ℝ) ≤ 0 := by exact_mod_cast hvneg
      rw [abs_of_pos (by nlinarith)]
      nlinarith

private noncomputable def zM_lo (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  convErr a (k + 1) + ((4 ^ (k + 1) + 1 : ℕ) : ℝ) * convErr a k

private noncomputable def zM_hi (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  zM_prevErr a k - convErr a k

private theorem zM_lo_hi_spec {a : ℕ → ℕ} (ha : IsRapidQuotients a) (k : ℕ) :
    0 < zM_lo a k ∧ zM_lo a k < zM_hi a k ∧ zM_hi a k < zM_prevErr a k ∧
      zM_hi a k - zM_lo a k =
        ((a k : ℝ) - (4 ^ (k + 1) : ℝ) - 2) * convErr a k ∧
      ((2 : ℝ) * convErr a k) < zM_hi a k - zM_lo a k := by
  have hstep := zM_convErr_step a k
  have hβk := zM_convErr_pos ha k
  have hβk1 := zM_convErr_pos ha (k + 1)
  have halt : (4 : ℝ) ^ (k + 1) + 4 < (a k : ℝ) := by exact_mod_cast zM_four_add_lt_a ha k
  have hdiff : zM_hi a k - zM_lo a k = ((a k : ℝ) - (4 ^ (k + 1) : ℝ) - 2) * convErr a k := by
    dsimp [zM_hi, zM_lo]; rw [hstep]; push_cast; ring
  have h2lt : (2 : ℝ) * convErr a k < zM_hi a k - zM_lo a k := by rw [hdiff]; nlinarith
  refine ⟨by dsimp [zM_lo]; positivity, by linarith, by dsimp [zM_hi]; linarith, hdiff, h2lt⟩

private theorem zM_prevErr_le_one_sixteenth {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ}
    (hk : 1 ≤ k) : zM_prevErr a k < 1 / 16 := by
  cases k with
  | zero => omega
  | succ m =>
    calc convErr a m ≤ convErr a 0 := zM_convErr_anti ha (Nat.zero_le m)
      _ = rapidAngle a := by simp [convErr, convDen, convNum]
      _ < 1 / 16 := (zM_rapidAngle_mem_Ioo ha).2

private theorem zM_baseThick_eq (a : ℕ → ℕ) (k : ℕ) :
    baseThickInterval a k =
      if k % 2 = 1 then Icc (zM_lo a k) (zM_hi a k) else Icc (-zM_hi a k) (-zM_lo a k) := by
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

private theorem zM_baseThick_Icc {a : ℕ → ℕ} (ha : IsRapidQuotients a) (k : ℕ) :
    ∃ c d : ℝ, baseThickInterval a k = Icc c d ∧
      d - c = ((a k : ℝ) - (4 ^ (k + 1) : ℝ) - 2) * convErr a k ∧
      0 < d - c ∧ d - c < zM_prevErr a k := by
  obtain ⟨hlo, hlohi, hhi, hdiff, -⟩ := zM_lo_hi_spec ha k
  rw [zM_baseThick_eq]
  by_cases hodd : k % 2 = 1
  · exact ⟨zM_lo a k, zM_hi a k, if_pos hodd, hdiff, by linarith, by linarith⟩
  · exact ⟨-zM_hi a k, -zM_lo a k, if_neg hodd, by linarith, by linarith, by linarith⟩

private theorem zM_thickSet_isClosed (a : ℕ → ℕ) (k : ℕ) : IsClosed (thickSet a k) := by
  refine ((Finset.range (convDen a k)).isCompact_biUnion fun r _ => ?_).isClosed
  have hcmp : IsCompact (baseThickInterval a k) := by
    rw [zM_baseThick_eq]
    by_cases h : k % 2 = 1 <;> simp [h, isCompact_Icc]
  exact (hcmp.image (continuous_id.add continuous_const)).image zM_continuous_coe

private theorem zM_holeSet_isOpen (a : ℕ → ℕ) (k : ℕ) : IsOpen (holeSet a k) :=
  (zM_thickSet_isClosed a k).isOpen_compl

private theorem zM_thickSet_arcs_disjoint {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ}
    (hk : 1 ≤ k) {r₁ r₂ : ℕ} (hr₁ : r₁ < convDen a k) (hr₂ : r₂ < convDen a k)
    (hne : r₁ ≠ r₂) :
    Disjoint ((fun t : ℝ => (t : UnitAddCircle)) ''
        ((fun u : ℝ => u + (r₁ : ℝ) * rapidAngle a) '' baseThickInterval a k))
      ((fun t : ℝ => (t : UnitAddCircle)) ''
        ((fun u : ℝ => u + (r₂ : ℝ) * rapidAngle a) '' baseThickInterval a k)) := by
  obtain ⟨c, d, hB, -, -, hdlt⟩ := zM_baseThick_Icc ha k
  rw [hB]
  refine disjoint_left.mpr ?_
  rintro _ ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩ ⟨_, ⟨u₂, hu₂, rfl⟩, heq⟩
  obtain ⟨m, hm⟩ := (zM_coe_eq_iff _ _).mp heq.symm
  let dz : ℤ := (r₁ : ℤ) - (r₂ : ℤ)
  have hdz0 : dz ≠ 0 := by dsimp [dz]; omega
  have hdzlt : dz.natAbs < convDen a k := by dsimp [dz]; omega
  have hge : zM_prevErr a k ≤ |(dz : ℝ) * rapidAngle a - (m : ℝ)| :=
    zM_best_approx ha hk hdz0 hdzlt
  have heq2 : (dz : ℝ) * rapidAngle a - (m : ℝ) = u₂ - u₁ := by
    dsimp [dz]; push_cast; linarith
  have hlt : |u₂ - u₁| < zM_prevErr a k := by
    rw [abs_lt]; constructor <;> linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]
  rw [heq2] at hge
  linarith

private theorem zM_thickSet_volume {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ} (hk : 1 ≤ k) :
    (volume (thickSet a k)).toReal =
      (convDen a k : ℝ) * ((a k : ℝ) - (4 ^ (k + 1) : ℝ) - 2) * convErr a k := by
  obtain ⟨c, d, hB, hdiff, hpos, hdlt⟩ := zM_baseThick_Icc ha k
  let arc : ℕ → Set UnitAddCircle := fun r =>
    (fun t : ℝ => (t : UnitAddCircle)) ''
      ((fun u : ℝ => u + (r : ℝ) * rapidAngle a) '' baseThickInterval a k)
  have harc_eq : ∀ r : ℕ, arc r =
      (fun t : ℝ => (t : UnitAddCircle)) ''
        Icc (c + (r : ℝ) * rapidAngle a) (d + (r : ℝ) * rapidAngle a) := by
    intro r
    dsimp [arc]; rw [hB]
    congr 1
    ext t
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨t - (r : ℝ) * rapidAngle a, ⟨by linarith, by linarith⟩, by ring⟩
  have harc_meas : ∀ r : ℕ, MeasurableSet (arc r) := fun r => by
    rw [harc_eq r]
    exact (isCompact_Icc.image zM_continuous_coe).isClosed.measurableSet
  have hlen1 : d - c ≤ 1 := (hdlt.trans (zM_prevErr_le_one_sixteenth ha hk)).le.trans (by norm_num)
  have harc_vol : ∀ r : ℕ, volume (arc r) = ENNReal.ofReal (d - c) := fun r => by
    rw [harc_eq r, zM_volume_coe_Icc (by linarith) (by linarith)]
    congr 1; ring
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (convDen a k)) : Set ℕ) arc :=
    fun r₁ hr₁ r₂ hr₂ hne =>
      zM_thickSet_arcs_disjoint ha hk (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) hne
  have hvol : volume (thickSet a k) =
      ∑ r ∈ Finset.range (convDen a k), volume (arc r) :=
    measure_biUnion_finset hdisj (fun r _ => harc_meas r)
  rw [hvol]
  simp only [harc_vol, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hpos.le]
  rw [hdiff]
  ring

private theorem zM_holeSet_volume_bounds {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ}
    (hk : 1 ≤ k) :
    0 < (volume (holeSet a k)).toReal ∧
      (volume (holeSet a k)).toReal < ((4 ^ (k + 1) : ℝ) + 4) / (a k : ℝ) ∧
      (volume (holeSet a k)).toReal < 1 / (2 * (4 : ℝ) ^ k) := by
  have hFmeas : MeasurableSet (thickSet a k) := (zM_thickSet_isClosed a k).measurableSet
  have hsum : (volume (holeSet a k)).toReal = 1 - (volume (thickSet a k)).toReal := by
    have hunion : volume (thickSet a k) + volume (holeSet a k) = 1 := by
      change volume (thickSet a k) + volume (thickSet a k)ᶜ = 1
      rw [← measure_union disjoint_compl_right hFmeas.compl, union_compl_self, zM_volume_univ]
    have htr := congrArg ENNReal.toReal hunion
    rw [ENNReal.toReal_add (zM_volume_ne_top _) (zM_volume_ne_top _), ENNReal.toReal_one] at htr
    linarith
  rw [hsum, zM_thickSet_volume ha hk]
  have hcons := zM_convErr_conservation a k
  have hqrec : (convDen a (k + 1) : ℝ) =
      (a k : ℝ) * (convDen a k : ℝ) + (convDen a (k - 1) : ℝ) := by
    exact_mod_cast zM_convDen_rec_pos a hk
  have hexact : 1 - (convDen a k : ℝ) * ((a k : ℝ) - (4 ^ (k + 1) : ℝ) - 2) * convErr a k =
      (convDen a (k - 1) : ℝ) * convErr a k + (convDen a k : ℝ) * convErr a (k + 1) +
        (convDen a k : ℝ) * ((4 ^ (k + 1) : ℝ) + 2) * convErr a k := by
    rw [← hcons, hqrec]; ring
  rw [hexact]
  have hβk := zM_convErr_pos ha k
  have hβk1 := zM_convErr_pos ha (k + 1)
  have hqk0 : (0 : ℝ) < (convDen a (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha (k - 1)))
  have hqk : (0 : ℝ) < (convDen a k : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha k))
  have hqle : (convDen a (k - 1) : ℝ) ≤ (convDen a k : ℝ) := by
    exact_mod_cast zM_convDen_mono ha (Nat.sub_le k 1)
  have hβle : convErr a (k + 1) ≤ convErr a k := zM_convErr_anti ha (Nat.le_succ k)
  have hakpos : (0 : ℝ) < (a k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 16) (zM_a_ge_16 ha k)
  have hqkβ : (convDen a k : ℝ) * convErr a k < 1 / (a k : ℝ) := by
    rw [lt_div_iff₀ hakpos]
    have h1 : (a k : ℝ) * (convDen a k : ℝ) * convErr a k < 1 := by
      rw [← hcons, hqrec]; nlinarith
    linarith
  have hub1 : (convDen a (k - 1) : ℝ) * convErr a k + (convDen a k : ℝ) * convErr a (k + 1) +
      (convDen a k : ℝ) * ((4 ^ (k + 1) : ℝ) + 2) * convErr a k <
      ((4 ^ (k + 1) : ℝ) + 4) / (a k : ℝ) := by
    calc (convDen a (k - 1) : ℝ) * convErr a k + (convDen a k : ℝ) * convErr a (k + 1) +
            (convDen a k : ℝ) * ((4 ^ (k + 1) : ℝ) + 2) * convErr a k
        ≤ ((4 ^ (k + 1) : ℝ) + 4) * ((convDen a k : ℝ) * convErr a k) := by nlinarith
      _ < ((4 ^ (k + 1) : ℝ) + 4) * (1 / (a k : ℝ)) :=
          mul_lt_mul_of_pos_left hqkβ (by positivity)
      _ = ((4 ^ (k + 1) : ℝ) + 4) / (a k : ℝ) := mul_one_div _ _
  have hub2 : ((4 ^ (k + 1) : ℝ) + 4) / (a k : ℝ) < 1 / (2 * (4 : ℝ) ^ k) := by
    have hak16 : (16 : ℝ) ^ (k + 1) ≤ (a k : ℝ) := by exact_mod_cast ha k
    have hle1 : ((4 ^ (k + 1) : ℝ) + 4) / (a k : ℝ) ≤
        ((4 ^ (k + 1) : ℝ) + 4) / (16 : ℝ) ^ (k + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hak16
    refine lt_of_le_of_lt hle1 ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4gt : (4 : ℝ) < (4 : ℝ) ^ (k + 1) := by
      calc (4 : ℝ) < (4 : ℝ) ^ 2 := by norm_num
        _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h16eq : (16 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) := by
      calc (16 : ℝ) ^ (k + 1) = ((4 : ℝ) * 4) ^ (k + 1) := by norm_num
        _ = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := mul_pow 4 4 (k + 1)
        _ = 4 * (4 : ℝ) ^ k * (4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    rw [h16eq, one_mul]
    have h4k : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    nlinarith
  exact ⟨by positivity, hub1, hub1.trans hub2⟩

private theorem zM_holeSet_tsum_lt {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) :
    Summable (fun j : ℕ => (volume (holeSet a (k₀ + j))).toReal) ∧
      (∑' j : ℕ, (volume (holeSet a (k₀ + j))).toReal) <
        1 / (6 * (4 : ℝ) ^ (k₀ - 1)) := by
  let u : ℕ → ℝ := fun j => (volume (holeSet a (k₀ + j))).toReal
  let c : ℝ := 1 / (2 * (4 : ℝ) ^ k₀)
  let v : ℕ → ℝ := fun j => c * (1 / 4 : ℝ) ^ j
  have hult : ∀ j : ℕ, u j < v j := by
    intro j
    have h1 := (zM_holeSet_volume_bounds ha (by omega : 1 ≤ k₀ + j)).2.2
    have heq : 1 / (2 * (4 : ℝ) ^ (k₀ + j)) = v j := by
      dsimp [v, c]; rw [pow_add, one_div_pow]; field_simp
    rwa [← heq]
  have hvsum : HasSum v (c / (1 - 1 / 4)) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
  have husum : Summable u :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun j => (hult j).le)
      hvsum.summable
  have hval : c / (1 - 1 / 4) = 1 / (6 * (4 : ℝ) ^ (k₀ - 1)) := by
    have hk : (4 : ℝ) ^ k₀ = 4 * (4 : ℝ) ^ (k₀ - 1) := by
      conv_lhs => rw [show k₀ = (k₀ - 1) + 1 by omega, pow_succ]
      ring
    dsimp [c]; rw [hk]; field_simp; ring
  refine ⟨husum, ?_⟩
  rw [← hval, ← hvsum.tsum_eq]
  exact Summable.tsum_lt_tsum (i := 0) (fun j => (hult j).le) (hult 0) husum hvsum.summable

private theorem zM_holeSet_in_interval {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ}
    (hk : 1 ≤ k) {c len : ℝ} (hlen : 3 * zM_prevErr a k ≤ len) :
    ∃ u : ℝ, c ≤ u ∧
      u + ((4 ^ (k + 1) + 1 : ℕ) : ℝ) * convErr a k ≤ c + len ∧
      (fun t : ℝ => (t : UnitAddCircle)) ''
        Ioo u (u + ((4 ^ (k + 1) + 1 : ℕ) : ℝ) * convErr a k) ⊆ holeSet a k := by
  have hβk := zM_convErr_pos ha k
  have hβk1 := zM_convErr_pos ha (k + 1)
  have hprev := zM_prevErr_pos ha k
  obtain ⟨hlo_pos, hlohi, hhi_lt, -, -⟩ := zM_lo_hi_spec ha k
  have hqk_pos : (0 : ℝ) < (convDen a k : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha k))
  have hgrid : ∀ s : ℝ, ∃ r < convDen a k, ∃ m : ℤ,
      s < (r : ℝ) * rapidAngle a - (m : ℝ) ∧
        (r : ℝ) * rapidAngle a - (m : ℝ) < s + zM_prevErr a k + 3 * convErr a k := by
    intro s
    let A : ℤ := ⌈(convDen a k : ℝ) * (s + convErr a k)⌉
    have hA1 : (convDen a k : ℝ) * (s + convErr a k) ≤ (A : ℝ) := Int.le_ceil _
    have hA2 : (A : ℝ) < (convDen a k : ℝ) * (s + convErr a k) + 1 := Int.ceil_lt_add_one _
    have hcop : Nat.Coprime (convNum a k) (convDen a k) := zM_conv_coprime a k
    have hqZ : (0 : ℤ) < (convDen a k : ℤ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha k)
    let f : ℕ → ℕ := fun r => (((r : ℤ) * (convNum a k : ℤ)) % (convDen a k : ℤ)).toNat
    have hfinj : Set.InjOn f (Finset.range (convDen a k)) := by
      intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have e1 := Int.toNat_of_nonneg (Int.emod_nonneg ((r₁ : ℤ) * (convNum a k : ℤ)) hqZ.ne')
      have e2 := Int.toNat_of_nonneg (Int.emod_nonneg ((r₂ : ℤ) * (convNum a k : ℤ)) hqZ.ne')
      have hmod : ((r₁ : ℤ) * (convNum a k : ℤ)) % (convDen a k : ℤ) =
          ((r₂ : ℤ) * (convNum a k : ℤ)) % (convDen a k : ℤ) :=
        e1.symm.trans ((show ((f r₁ : ℕ) : ℤ) = ((f r₂ : ℕ) : ℤ) by exact_mod_cast heq).trans e2)
      have hdvd : (convDen a k : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * (convNum a k : ℤ) := by
        rw [sub_mul]
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
      have hd1 : convDen a k ∣ (((r₁ : ℤ) - (r₂ : ℤ)).natAbs * convNum a k) := by
        have h1 : convDen a k ∣ (((r₁ : ℤ) - (r₂ : ℤ)) * (convNum a k : ℤ)).natAbs :=
          Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
      rw [mul_comm] at hd1
      have hd2 : convDen a k ∣ ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := hcop.symm.dvd_of_dvd_mul_left hd1
      have h0 : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hd2 (by omega)
      omega
    have hfmem : ∀ r ∈ Finset.range (convDen a k), f r ∈ Finset.range (convDen a k) := by
      intro r _
      rw [Finset.mem_range]
      have e1 := Int.toNat_of_nonneg (Int.emod_nonneg ((r : ℤ) * (convNum a k : ℤ)) hqZ.ne')
      have e2 := Int.emod_lt_of_pos ((r : ℤ) * (convNum a k : ℤ)) hqZ
      exact_mod_cast e1.trans_lt e2
    have hfbij : Finset.image f (Finset.range (convDen a k)) = Finset.range (convDen a k) :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hfmem)
        (by rw [Finset.card_image_of_injOn hfinj])
    let tgt : ℕ := (A % (convDen a k : ℤ)).toNat
    have htgt : tgt ∈ Finset.range (convDen a k) := by
      rw [Finset.mem_range]
      have e1 := Int.toNat_of_nonneg (Int.emod_nonneg A hqZ.ne')
      exact_mod_cast e1.trans_lt (Int.emod_lt_of_pos A hqZ)
    obtain ⟨r, hrR, hfr⟩ := Finset.mem_image.mp (hfbij.symm ▸ htgt)
    have hrlt : r < convDen a k := Finset.mem_range.mp hrR
    have hmodA : ((r : ℤ) * (convNum a k : ℤ) - A) % (convDen a k : ℤ) = 0 := by
      have e1 := Int.toNat_of_nonneg (Int.emod_nonneg ((r : ℤ) * (convNum a k : ℤ)) hqZ.ne')
      have e2 := Int.toNat_of_nonneg (Int.emod_nonneg A hqZ.ne')
      have heq : ((r : ℤ) * (convNum a k : ℤ)) % (convDen a k : ℤ) = A % (convDen a k : ℤ) :=
        e1.symm.trans ((show ((f r : ℕ) : ℤ) = ((tgt : ℕ) : ℤ) by exact_mod_cast hfr).trans e2)
      rw [Int.sub_emod, heq, sub_self, Int.zero_emod]
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hmodA
    have hrp : (r : ℝ) * (convNum a k : ℝ) / (convDen a k : ℝ) - (m : ℝ) =
        (A : ℝ) / (convDen a k : ℝ) := by
      have hmr : (r : ℝ) * (convNum a k : ℝ) - (A : ℝ) = (convDen a k : ℝ) * (m : ℝ) := by
        exact_mod_cast hm
      field_simp; linarith
    have hpert : |(r : ℝ) * rapidAngle a - (r : ℝ) * (convNum a k : ℝ) / (convDen a k : ℝ)| <
        convErr a k := by
      have hid : (r : ℝ) * rapidAngle a - (r : ℝ) * (convNum a k : ℝ) / (convDen a k : ℝ) =
          ((r : ℝ) / (convDen a k : ℝ)) *
            ((convDen a k : ℝ) * rapidAngle a - (convNum a k : ℝ)) := by field_simp
      rw [hid, abs_mul, zM_convErr_abs ha k, abs_of_nonneg (by positivity)]
      have hlt1 : (r : ℝ) / (convDen a k : ℝ) < 1 :=
        (div_lt_one hqk_pos).mpr (by exact_mod_cast hrlt)
      nlinarith
    have hinv_qk : 1 / (convDen a k : ℝ) ≤ zM_prevErr a k + convErr a k := by
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
      have hcons := zM_convErr_conservation a n
      have hqle : (convDen a n : ℝ) ≤ (convDen a (n + 1) : ℝ) := by
        exact_mod_cast zM_convDen_mono ha (Nat.le_succ n)
      rw [div_le_iff₀ hqk_pos]
      change 1 ≤ (convErr a n + convErr a (n + 1)) * (convDen a (n + 1) : ℝ)
      nlinarith
    have hAd1 : s + convErr a k ≤ (A : ℝ) / (convDen a k : ℝ) :=
      (le_div_iff₀ hqk_pos).mpr (by linarith)
    have hAd2 : (A : ℝ) / (convDen a k : ℝ) < s + convErr a k + 1 / (convDen a k : ℝ) := by
      rw [div_lt_iff₀ hqk_pos]
      have hexp : (s + convErr a k + 1 / (convDen a k : ℝ)) * (convDen a k : ℝ) =
          (convDen a k : ℝ) * (s + convErr a k) + 1 := by field_simp
      linarith
    have hp_bounds := abs_lt.mp hpert
    refine ⟨r, hrlt, m, by linarith, by linarith⟩
  have h3β : 3 * convErr a k < zM_prevErr a k := by
    have h1 := (zM_convErr_ratio ha k).1
    have ha16 : (16 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast zM_a_ge_16 ha k
    nlinarith
  have hlo_lt_prev : zM_lo a k < zM_prevErr a k := hlohi.trans hhi_lt
  have hprev1 : zM_prevErr a k < 1 := (zM_prevErr_le_one_sixteenth ha hk).trans (by norm_num)
  let L : ℝ := ((4 ^ (k + 1) + 1 : ℕ) : ℝ) * convErr a k
  have hL_lt_lo : L < zM_lo a k := by dsimp [L, zM_lo]; linarith
  by_cases hodd : k % 2 = 1
  · obtain ⟨r, hrlt, m, htr1, htr2⟩ := hgrid c
    set tr : ℝ := (r : ℝ) * rapidAngle a - (m : ℝ)
    refine ⟨tr, htr1.le, by
      have hsum : tr + L < c + 3 * zM_prevErr a k := by
        have h1 : zM_lo a k + 3 * convErr a k < 2 * zM_prevErr a k := by
          have ha4 : (4 : ℝ) ^ (k + 1) + 4 < (a k : ℝ) := by
            exact_mod_cast zM_four_add_lt_a ha k
          have hst := zM_convErr_step a k
          have hmul4 : ((4 : ℝ) ^ (k + 1) + 4) * convErr a k < (a k : ℝ) * convErr a k :=
            mul_lt_mul_of_pos_right ha4 hβk
          dsimp [zM_lo]; push_cast; linarith
        linarith
      linarith, ?_⟩
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩ hF
    obtain ⟨r', hr'R, _, ⟨w, hwB, rfl⟩, heq⟩ := mem_iUnion₂.mp hF
    rw [zM_baseThick_eq, if_pos hodd] at hwB
    have hr'lt : r' < convDen a k := Finset.mem_range.mp hr'R
    obtain ⟨m', hm'⟩ := (zM_coe_eq_iff _ _).mp heq
    have hrel : ((r' : ℝ) - (r : ℝ)) * rapidAngle a - ((m' : ℝ) - (m : ℝ)) =
        (t - tr) - w := by dsimp [tr]; linarith
    have htw1 : 0 < w - (t - tr) := by linarith [hwB.1]
    have htw2 : w - (t - tr) < zM_prevErr a k := by linarith [hwB.2]
    by_cases hrr : r' = r
    · subst hrr
      have hmz : (((m : ℤ) - m' : ℤ) : ℝ) = (t - tr) - w := by push_cast; linarith
      have hm0 : (m - m' : ℤ) < 0 := by exact_mod_cast (show ((m - m' : ℤ) : ℝ) < 0 by linarith)
      have hm1 : (-1 : ℤ) < m - m' := by
        exact_mod_cast (show (-1 : ℝ) < ((m - m' : ℤ) : ℝ) by linarith)
      omega
    · let dz : ℤ := (r' : ℤ) - (r : ℤ)
      have hdz0 : dz ≠ 0 := by dsimp [dz]; omega
      have hdzlt : dz.natAbs < convDen a k := by dsimp [dz]; omega
      have hge : zM_prevErr a k ≤ |(dz : ℝ) * rapidAngle a - ((m' - m : ℤ) : ℝ)| :=
        zM_best_approx ha hk hdz0 hdzlt
      have heq2 : (dz : ℝ) * rapidAngle a - ((m' - m : ℤ) : ℝ) = (t - tr) - w := by
        dsimp [dz]; push_cast; exact hrel
      rw [heq2, abs_of_neg (by linarith)] at hge
      linarith
  · obtain ⟨r, hrlt, m, htr1, htr2⟩ := hgrid (c + zM_lo a k)
    set tr : ℝ := (r : ℝ) * rapidAngle a - (m : ℝ)
    refine ⟨tr - zM_lo a k, by linarith, by
      have h1 : zM_lo a k + 3 * convErr a k < 2 * zM_prevErr a k := by
        have ha4 : (4 : ℝ) ^ (k + 1) + 4 < (a k : ℝ) := by
          exact_mod_cast zM_four_add_lt_a ha k
        have hst := zM_convErr_step a k
        have hmul4 : ((4 : ℝ) ^ (k + 1) + 4) * convErr a k < (a k : ℝ) * convErr a k :=
          mul_lt_mul_of_pos_right ha4 hβk
        dsimp [zM_lo]; push_cast; linarith
      linarith, ?_⟩
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩ hF
    obtain ⟨r', hr'R, _, ⟨w, hwB, rfl⟩, heq⟩ := mem_iUnion₂.mp hF
    rw [zM_baseThick_eq, if_neg hodd] at hwB
    have hr'lt : r' < convDen a k := Finset.mem_range.mp hr'R
    obtain ⟨m', hm'⟩ := (zM_coe_eq_iff _ _).mp heq
    have hrel : ((r' : ℝ) - (r : ℝ)) * rapidAngle a - ((m' : ℝ) - (m : ℝ)) =
        (t - tr) - w := by dsimp [tr]; linarith
    have htw1 : 0 < (t - tr) - w := by linarith [hwB.2]
    have htw2 : (t - tr) - w < zM_prevErr a k := by linarith [hwB.1]
    by_cases hrr : r' = r
    · subst hrr
      have hmz : (((m : ℤ) - m' : ℤ) : ℝ) = (t - tr) - w := by push_cast; linarith
      have hm0 : (0 : ℤ) < m - m' := by
        exact_mod_cast (show (0 : ℝ) < ((m - m' : ℤ) : ℝ) by linarith)
      have hm1 : m - m' < (1 : ℤ) := by
        exact_mod_cast (show ((m - m' : ℤ) : ℝ) < 1 by linarith)
      omega
    · let dz : ℤ := (r' : ℤ) - (r : ℤ)
      have hdz0 : dz ≠ 0 := by dsimp [dz]; omega
      have hdzlt : dz.natAbs < convDen a k := by dsimp [dz]; omega
      have hge : zM_prevErr a k ≤ |(dz : ℝ) * rapidAngle a - ((m' - m : ℤ) : ℝ)| :=
        zM_best_approx ha hk hdz0 hdzlt
      have heq2 : (dz : ℝ) * rapidAngle a - ((m' - m : ℤ) : ℝ) = (t - tr) - w := by
        dsimp [dz]; push_cast; exact hrel
      rw [heq2, abs_of_pos htw1] at hge
      linarith

private theorem zM_iterated_holeSet_in_interval {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) {c len : ℝ} (hlen : 3 * zM_prevErr a m₀ ≤ len) (s : ℕ) :
    ∃ u : ℝ, c ≤ u ∧
      u + 3 * convErr a (m₀ + s) ≤ c + len ∧
      ∀ j ≤ s, (fun t : ℝ => (t : UnitAddCircle)) ''
        Ioo u (u + 3 * convErr a (m₀ + s)) ⊆ holeSet a (m₀ + j) := by
  induction s with
  | zero =>
    obtain ⟨u, hcu, hul, hsub⟩ := zM_holeSet_in_interval ha hm₀ hlen
    have h3 : (3 : ℝ) ≤ ((4 ^ (m₀ + 1) + 1 : ℕ) : ℝ) := by
      have h1 : 3 ≤ 4 ^ (m₀ + 1) + 1 := by
        have h4 : 4 ≤ 4 ^ (m₀ + 1) := le_self_pow₀ (by norm_num) (by omega)
        omega
      exact_mod_cast h1
    have h3mul : 3 * convErr a m₀ ≤ ((4 ^ (m₀ + 1) + 1 : ℕ) : ℝ) * convErr a m₀ :=
      mul_le_mul_of_nonneg_right h3 (zM_convErr_pos ha m₀).le
    refine ⟨u, hcu, by simp; linarith, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using (image_mono (Ioo_subset_Ioo_right (by linarith))).trans hsub
  | succ n ih =>
    obtain ⟨u, hcu, hul, hsub⟩ := ih
    have hprev_eq : 3 * zM_prevErr a (m₀ + n + 1) ≤ 3 * convErr a (m₀ + n) := le_rfl
    obtain ⟨v, huv, hvl, hvsub⟩ :=
      zM_holeSet_in_interval ha (by omega : 1 ≤ m₀ + n + 1) hprev_eq
    have h3 : (3 : ℝ) ≤ ((4 ^ (m₀ + n + 2) + 1 : ℕ) : ℝ) := by
      have h4 : 4 ≤ 4 ^ (m₀ + n + 2) := le_self_pow₀ (by norm_num) (by omega)
      exact_mod_cast (by omega : 3 ≤ 4 ^ (m₀ + n + 2) + 1)
    have h3mul : 3 * convErr a (m₀ + n + 1) ≤
        ((4 ^ (m₀ + n + 2) + 1 : ℕ) : ℝ) * convErr a (m₀ + n + 1) :=
      mul_le_mul_of_nonneg_right h3 (zM_convErr_pos ha (m₀ + n + 1)).le
    have heq : m₀ + (n + 1) = m₀ + n + 1 := by omega
    rw [heq]
    refine ⟨v, hcu.trans huv, by linarith, fun j hj => ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [heq]
      exact (image_mono (Ioo_subset_Ioo_right (by linarith))).trans hvsub
    · have hIsub : Ioo v (v + 3 * convErr a (m₀ + n + 1)) ⊆
          Ioo u (u + 3 * convErr a (m₀ + n)) := fun t ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
      exact (image_mono hIsub).trans (hsub j (by omega))

private theorem zM_harmonic_tail_unbounded (m₀ : ℕ) (_hm₀ : 1 ≤ m₀) (B : ℝ) :
    ∃ s : ℕ, B < ∑ k ∈ Finset.Icc m₀ (m₀ + s), (1 : ℝ) / (k : ℝ) := by
  have hblock : ∀ r : ℕ,
      (r : ℝ) * (1 / 2 : ℝ) ≤
        ∑ k ∈ Finset.Ioc (2 ^ m₀ : ℕ) (2 ^ (m₀ + r) : ℕ), (1 : ℝ) / (k : ℝ) := by
    intro r
    induction r with
    | zero => simp
    | succ j ih =>
      have hsub : Disjoint (Finset.Ioc (2 ^ m₀ : ℕ) (2 ^ (m₀ + j) : ℕ))
          (Finset.Ioc (2 ^ (m₀ + j) : ℕ) (2 ^ (m₀ + j + 1) : ℕ)) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          rw [Finset.mem_Ioc] at h1 h2; omega
      have hunion : Finset.Ioc (2 ^ m₀ : ℕ) (2 ^ (m₀ + j) : ℕ) ∪
          Finset.Ioc (2 ^ (m₀ + j) : ℕ) (2 ^ (m₀ + j + 1) : ℕ) =
          Finset.Ioc (2 ^ m₀ : ℕ) (2 ^ (m₀ + (j + 1)) : ℕ) := by
        ext k; simp only [Finset.mem_union, Finset.mem_Ioc]
        have hle1 : 2 ^ m₀ ≤ 2 ^ (m₀ + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hle2 : 2 ^ (m₀ + j) ≤ 2 ^ (m₀ + j + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have he : m₀ + (j + 1) = m₀ + j + 1 := by omega
        rw [he]; omega
      rw [← hunion, Finset.sum_union hsub]
      have hhalf : (1 / 2 : ℝ) ≤
          ∑ k ∈ Finset.Ioc (2 ^ (m₀ + j) : ℕ) (2 ^ (m₀ + j + 1) : ℕ), (1 : ℝ) / (k : ℝ) := by
        have hge : (∑ _k ∈ Finset.Ioc (2 ^ (m₀ + j) : ℕ) (2 ^ (m₀ + j + 1) : ℕ),
            (1 : ℝ) / ((2 ^ (m₀ + j + 1) : ℕ) : ℝ)) ≤
            ∑ k ∈ Finset.Ioc (2 ^ (m₀ + j) : ℕ) (2 ^ (m₀ + j + 1) : ℕ), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum fun k hk => by
            obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
            have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) h1)
            exact one_div_le_one_div_of_le hkp (by exact_mod_cast h2)
        have hcard :
            (Finset.Ioc (2 ^ (m₀ + j) : ℕ) (2 ^ (m₀ + j + 1) : ℕ)).card = 2 ^ (m₀ + j) := by
          rw [Nat.card_Ioc, pow_succ]; omega
        have hval : (∑ _k ∈ Finset.Ioc (2 ^ (m₀ + j) : ℕ) (2 ^ (m₀ + j + 1) : ℕ),
            (1 : ℝ) / ((2 ^ (m₀ + j + 1) : ℕ) : ℝ)) = 1 / 2 := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, pow_succ]
          push_cast; field_simp
        linarith
      have hcast : ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = (j : ℝ) * (1 / 2 : ℝ) + 1 / 2 := by
        push_cast; ring
      linarith
  let r : ℕ := ⌈2 * max B 0⌉₊ + 1
  have hm_lt : m₀ ≤ 2 ^ m₀ := Nat.le_of_lt Nat.lt_two_pow_self
  have hm_le2 : m₀ ≤ 2 ^ (m₀ + r) :=
    hm_lt.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right m₀ r))
  refine ⟨2 ^ (m₀ + r) - m₀, ?_⟩
  rw [Nat.add_sub_cancel' hm_le2]
  have hsub : Finset.Ioc (2 ^ m₀ : ℕ) (2 ^ (m₀ + r) : ℕ) ⊆
      Finset.Icc m₀ (2 ^ (m₀ + r) : ℕ) := fun k hk => by
    rw [Finset.mem_Ioc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
  have hle_sum : (r : ℝ) * (1 / 2 : ℝ) ≤
      ∑ k ∈ Finset.Icc m₀ (2 ^ (m₀ + r)), (1 : ℝ) / (k : ℝ) :=
    (hblock r).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
  have hrgt : B < (r : ℝ) * (1 / 2 : ℝ) := by
    have h1 : 2 * max B 0 ≤ (⌈2 * max B 0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : B ≤ max B 0 := le_max_left _ _
    have h3 : (r : ℝ) = (⌈2 * max B 0⌉₊ : ℝ) + 1 := by dsimp [r]; push_cast; rfl
    linarith
  linarith

private noncomputable def zM_gapInterval (a : ℕ → ℕ) (j : ℕ) : Set ℝ :=
  if j % 2 = 1 then Icc (-(2 * convErr a j)) (zM_lo a j)
  else Icc (-zM_lo a j) (2 * convErr a j)

private theorem zM_holeSet_subset_gaps {a : ℕ → ℕ} (ha : IsRapidQuotients a) {j : ℕ}
    (hj : 1 ≤ j) :
    holeSet a j ⊆ ⋃ r ∈ Finset.range (convDen a j),
      (fun t : ℝ => (t : UnitAddCircle)) ''
        ((fun u : ℝ => u + (r : ℝ) * rapidAngle a) '' zM_gapInterval a j) := by
  intro z hz
  obtain ⟨x, -, rfl⟩ := AddCircle.eq_coe_Ico z
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨j - 1, by omega⟩
  have hβn := zM_convErr_pos ha n
  have hβj := zM_convErr_pos ha (n + 1)
  have hqn_lt : convDen a n < convDen a (n + 1) := zM_convDen_strictMono ha (Nat.lt_succ_self n)
  have hne_R : (Finset.range (convDen a (n + 1))).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  by_cases hodd : (n + 1) % 2 = 1
  · have hevn : Even n := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · exact ⟨m, by ring⟩
      · omega
    have hqn_eq : (convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ) = convErr a n := by
      have h1 : convErr a n = (-1 : ℝ) ^ n *
          ((convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ)) := rfl
      rw [hevn.neg_one_pow, one_mul] at h1; exact h1.symm
    have hqj_eq : (convDen a (n + 1) : ℝ) * rapidAngle a - (convNum a (n + 1) : ℝ) =
        -convErr a (n + 1) := by
      have h1 : convErr a (n + 1) = (-1 : ℝ) ^ (n + 1) *
          ((convDen a (n + 1) : ℝ) * rapidAngle a - (convNum a (n + 1) : ℝ)) := rfl
      rw [hevn.add_one.neg_one_pow] at h1; linarith
    let mof : ℕ → ℤ := fun r => ⌈(r : ℝ) * rapidAngle a - (x + 2 * convErr a (n + 1))⌉
    let tof : ℕ → ℝ := fun r => (r : ℝ) * rapidAngle a - (mof r : ℝ)
    have htof_le : ∀ r : ℕ, tof r ≤ x + 2 * convErr a (n + 1) := fun r => by
      have h1 := Int.le_ceil ((r : ℝ) * rapidAngle a - (x + 2 * convErr a (n + 1)))
      dsimp [tof, mof]; linarith
    have htof_max : ∀ r : ℕ, ∀ m : ℤ, (r : ℝ) * rapidAngle a - (m : ℝ) ≤
        x + 2 * convErr a (n + 1) → (r : ℝ) * rapidAngle a - (m : ℝ) ≤ tof r := by
      intro r m hm
      have hle : mof r ≤ m := Int.ceil_le.mpr (by linarith)
      have hler : (mof r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
      dsimp [tof]; linarith
    obtain ⟨r, hrR, hrmax⟩ := (Finset.range (convDen a (n + 1))).exists_max_image tof hne_R
    have hrlt : r < convDen a (n + 1) := Finset.mem_range.mp hrR
    have hstep_gt : x + 2 * convErr a (n + 1) < tof r + convErr a n + convErr a (n + 1) := by
      by_cases hsum : r + convDen a n < convDen a (n + 1)
      · let r' : ℕ := r + convDen a n
        let m' : ℤ := mof r + (convNum a n : ℤ)
        have hval : (r' : ℝ) * rapidAngle a - (m' : ℝ) = tof r + convErr a n := by
          dsimp [r', m', tof]; push_cast; linarith
        by_contra hle
        have h1 : (r' : ℝ) * rapidAngle a - (m' : ℝ) ≤ x + 2 * convErr a (n + 1) := by linarith
        have h2 := (htof_max r' m' h1).trans (hrmax r' (Finset.mem_range.mpr hsum))
        linarith
      · let r' : ℕ := r + convDen a n - convDen a (n + 1)
        have hr'lt : r' < convDen a (n + 1) := by
          have hrlt : r < convDen a (n + 1) := Finset.mem_range.mp hrR
          omega
        let m' : ℤ := mof r + (convNum a n : ℤ) - (convNum a (n + 1) : ℤ)
        have hval : (r' : ℝ) * rapidAngle a - (m' : ℝ) =
            tof r + convErr a n + convErr a (n + 1) := by
          have hr'r : (r' : ℝ) = (r : ℝ) + (convDen a n : ℝ) - (convDen a (n + 1) : ℝ) := by
            have hge : convDen a (n + 1) ≤ r + convDen a n := by omega
            dsimp [r']; rw [Nat.cast_sub hge, Nat.cast_add]
          dsimp [m', tof]; rw [hr'r]; push_cast; linarith
        by_contra hle
        have h1 : (r' : ℝ) * rapidAngle a - (m' : ℝ) ≤ x + 2 * convErr a (n + 1) := by linarith
        have h2 := (htof_max r' m' h1).trans (hrmax r' (Finset.mem_range.mpr hr'lt))
        linarith
    have hu1 : -(2 * convErr a (n + 1)) ≤ x - tof r := by linarith [htof_le r]
    have hu2 : x - tof r < zM_hi a (n + 1) := by dsimp [zM_hi, zM_prevErr]; linarith
    have hnot_lo : x - tof r < zM_lo a (n + 1) := by
      by_contra hge
      refine hz (mem_iUnion₂.mpr ⟨r, hrR, x - tof r + (r : ℝ) * rapidAngle a,
        ⟨x - tof r, ?_, rfl⟩, ?_⟩)
      · rw [zM_baseThick_eq, if_pos hodd]; exact ⟨not_lt.mp hge, hu2.le⟩
      · have heq : x - tof r + (r : ℝ) * rapidAngle a = x + (mof r : ℝ) := by dsimp [tof]; ring
        rw [heq]; exact zM_coe_periodic x (mof r)
    refine mem_iUnion₂.mpr ⟨r, hrR, x - tof r + (r : ℝ) * rapidAngle a,
      ⟨x - tof r, ?_, rfl⟩, ?_⟩
    · rw [zM_gapInterval, if_pos hodd]; exact ⟨hu1, hnot_lo.le⟩
    · have heq : x - tof r + (r : ℝ) * rapidAngle a = x + (mof r : ℝ) := by dsimp [tof]; ring
      rw [heq]; exact zM_coe_periodic x (mof r)
  · have hoddn : Odd n := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · omega
      · exact ⟨m, rfl⟩
    have hqn_eq : (convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ) = -convErr a n := by
      have h1 : convErr a n = (-1 : ℝ) ^ n *
          ((convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ)) := rfl
      rw [hoddn.neg_one_pow] at h1; linarith
    have hqj_eq : (convDen a (n + 1) : ℝ) * rapidAngle a - (convNum a (n + 1) : ℝ) =
        convErr a (n + 1) := by
      have h1 : convErr a (n + 1) = (-1 : ℝ) ^ (n + 1) *
          ((convDen a (n + 1) : ℝ) * rapidAngle a - (convNum a (n + 1) : ℝ)) := rfl
      rw [hoddn.add_one.neg_one_pow, one_mul] at h1; exact h1.symm
    let mof : ℕ → ℤ := fun r => ⌊(r : ℝ) * rapidAngle a - (x - 2 * convErr a (n + 1))⌋
    let tof : ℕ → ℝ := fun r => (r : ℝ) * rapidAngle a - (mof r : ℝ)
    have htof_ge : ∀ r : ℕ, x - 2 * convErr a (n + 1) ≤ tof r := fun r => by
      have h1 := Int.floor_le ((r : ℝ) * rapidAngle a - (x - 2 * convErr a (n + 1)))
      dsimp [tof, mof]; linarith
    have htof_min : ∀ r : ℕ, ∀ m : ℤ, x - 2 * convErr a (n + 1) ≤
        (r : ℝ) * rapidAngle a - (m : ℝ) → tof r ≤ (r : ℝ) * rapidAngle a - (m : ℝ) := by
      intro r m hm
      have hle : m ≤ mof r := Int.le_floor.mpr (by linarith)
      have hler : (m : ℝ) ≤ (mof r : ℝ) := by exact_mod_cast hle
      dsimp [tof]; linarith
    obtain ⟨r, hrR, hrmin⟩ := (Finset.range (convDen a (n + 1))).exists_min_image tof hne_R
    have hstep_lt : tof r - convErr a n - convErr a (n + 1) < x - 2 * convErr a (n + 1) := by
      by_cases hsum : r + convDen a n < convDen a (n + 1)
      · let r' : ℕ := r + convDen a n
        let m' : ℤ := mof r + (convNum a n : ℤ)
        have hval : (r' : ℝ) * rapidAngle a - (m' : ℝ) = tof r - convErr a n := by
          dsimp [r', m', tof]; push_cast; linarith
        by_contra hge
        have h1 : x - 2 * convErr a (n + 1) ≤ (r' : ℝ) * rapidAngle a - (m' : ℝ) := by linarith
        have h2 := (hrmin r' (Finset.mem_range.mpr hsum)).trans (htof_min r' m' h1)
        linarith
      · let r' : ℕ := r + convDen a n - convDen a (n + 1)
        have hr'lt : r' < convDen a (n + 1) := by
          have hrlt : r < convDen a (n + 1) := Finset.mem_range.mp hrR
          omega
        let m' : ℤ := mof r + (convNum a n : ℤ) - (convNum a (n + 1) : ℤ)
        have hval : (r' : ℝ) * rapidAngle a - (m' : ℝ) =
            tof r - convErr a n - convErr a (n + 1) := by
          have hr'r : (r' : ℝ) = (r : ℝ) + (convDen a n : ℝ) - (convDen a (n + 1) : ℝ) := by
            have hge : convDen a (n + 1) ≤ r + convDen a n := by omega
            dsimp [r']; rw [Nat.cast_sub hge, Nat.cast_add]
          dsimp [m', tof]; rw [hr'r]; push_cast; linarith
        by_contra hge
        have h1 : x - 2 * convErr a (n + 1) ≤ (r' : ℝ) * rapidAngle a - (m' : ℝ) := by linarith
        have h2 := (hrmin r' (Finset.mem_range.mpr hr'lt)).trans (htof_min r' m' h1)
        linarith
    have hu1 : -zM_hi a (n + 1) < x - tof r := by dsimp [zM_hi, zM_prevErr]; linarith
    have hu2 : x - tof r ≤ 2 * convErr a (n + 1) := by linarith [htof_ge r]
    have hnot_lo : -zM_lo a (n + 1) < x - tof r := by
      by_contra hle
      refine hz (mem_iUnion₂.mpr ⟨r, hrR, x - tof r + (r : ℝ) * rapidAngle a,
        ⟨x - tof r, ?_, rfl⟩, ?_⟩)
      · rw [zM_baseThick_eq, if_neg hodd]; exact ⟨hu1.le, not_lt.mp hle⟩
      · have heq : x - tof r + (r : ℝ) * rapidAngle a = x + (mof r : ℝ) := by dsimp [tof]; ring
        rw [heq]; exact zM_coe_periodic x (mof r)
    refine mem_iUnion₂.mpr ⟨r, hrR, x - tof r + (r : ℝ) * rapidAngle a,
      ⟨x - tof r, ?_, rfl⟩, ?_⟩
    · rw [zM_gapInterval, if_neg hodd]; exact ⟨hnot_lo.le, hu2⟩
    · have heq : x - tof r + (r : ℝ) * rapidAngle a = x + (mof r : ℝ) := by dsimp [tof]; ring
      rw [heq]; exact zM_coe_periodic x (mof r)

private theorem zM_finset_spaced_card {ι : Type*} (R : Finset ι) (hRne : R.Nonempty)
    (f : ι → ℝ) {A B Δ : ℝ} (hΔ : 0 < Δ) (hmem : ∀ r ∈ R, f r ∈ Icc A B)
    (hsep : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → Δ ≤ |f r₁ - f r₂|) :
    (R.card : ℝ) ≤ (B - A) / Δ + 1 := by
  have hinj : Set.InjOn f R := fun r₁ hr₁ r₂ hr₂ heq => by
    by_contra hne
    have h1 := hsep r₁ hr₁ r₂ hr₂ hne
    rw [heq, sub_self, abs_zero] at h1; linarith
  let S : Finset ℝ := R.image f
  have hScard : S.card = R.card := Finset.card_image_of_injOn hinj
  let L : List ℝ := S.sort (· ≤ ·)
  have hLlen : L.length = R.card := (Finset.length_sort (· ≤ ·)).trans hScard
  have hLsort : L.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).sortedLE.sortedLT_of_nodup (S.sort_nodup (· ≤ ·))).pairwise
  have hLmem : ∀ u ∈ L, u ∈ R.image f := fun u hu => (S.mem_sort (· ≤ ·)).mp hu
  have hLstep : ∀ i : ℕ, (hi : i + 1 < L.length) →
      L.get ⟨i, Nat.lt_of_succ_lt hi⟩ + Δ ≤ L.get ⟨i + 1, hi⟩ := by
    intro i hi
    have hlt := List.pairwise_iff_get.mp hLsort ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩
      (Nat.lt_succ_self i)
    obtain ⟨r₁, hr₁, he1⟩ := Finset.mem_image.mp (hLmem _ (List.get_mem L ⟨i, _⟩))
    obtain ⟨r₂, hr₂, he2⟩ := Finset.mem_image.mp (hLmem _ (List.get_mem L ⟨i + 1, hi⟩))
    have hne : r₁ ≠ r₂ := fun h => by rw [h, he2] at he1; linarith
    have hs := hsep r₂ hr₂ r₁ hr₁ hne.symm
    rw [he1, he2, abs_of_pos (by linarith)] at hs
    linarith
  have hRpos : 0 < R.card := Finset.card_pos.mpr hRne
  rcases eq_or_ne L.length 0 with h0 | hne0
  · omega
  · have htelesc : ∀ m : ℕ, (hm : m < L.length) →
        L.get ⟨0, Nat.pos_of_ne_zero hne0⟩ + (m : ℝ) * Δ ≤ L.get ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := ih (Nat.lt_of_succ_lt hj)
        have h2 := hLstep j hj
        have hc : ((j + 1 : ℕ) : ℝ) * Δ = (j : ℝ) * Δ + Δ := by push_cast; ring
        linarith
    have hlast := htelesc (L.length - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.one_pos)
    obtain ⟨r₀, hr₀, he0⟩ :=
      Finset.mem_image.mp (hLmem _ (List.get_mem L ⟨0, Nat.pos_of_ne_zero hne0⟩))
    obtain ⟨r₁, hr₁, he1⟩ := Finset.mem_image.mp
      (hLmem _ (List.get_mem L ⟨L.length - 1, Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.one_pos⟩))
    have hgeA : A ≤ L.get ⟨0, Nat.pos_of_ne_zero hne0⟩ := he0 ▸ (hmem r₀ hr₀).1
    have hleB : L.get ⟨L.length - 1, Nat.sub_lt (Nat.pos_of_ne_zero hne0) Nat.one_pos⟩ ≤ B :=
      he1 ▸ (hmem r₁ hr₁).2
    have hmul : ((R.card : ℝ) - 1) * Δ ≤ B - A := by
      have hrc : ((L.length - 1 : ℕ) : ℝ) = (R.card : ℝ) - 1 := by
        rw [hLlen, Nat.cast_sub (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hLlen ▸ hne0))),
          Nat.cast_one]
      rw [← hrc]; linarith
    have hdiv : (R.card : ℝ) - 1 ≤ (B - A) / Δ := (le_div_iff₀ hΔ).mpr hmul
    linarith

private theorem zM_holeSet_local_volume {a : ℕ → ℕ} (ha : IsRapidQuotients a) {j : ℕ}
    (hj : 1 ≤ j) {c d : ℝ} (hlow : (1 / 2 : ℝ) * zM_prevErr a j ≤ d - c)
    (hhigh : d - c ≤ 1 / 2) :
    (volume (((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) ∩ holeSet a j)).toReal ≤
      (2 / (4 : ℝ) ^ j) * (d - c) := by
  have hprev := zM_prevErr_pos ha j
  have hβj := zM_convErr_pos ha j
  have hcd : c < d := by linarith
  obtain ⟨g₁, g₂, hG, hglen⟩ : ∃ g₁ g₂ : ℝ, zM_gapInterval a j = Icc g₁ g₂ ∧
      g₂ - g₁ = zM_lo a j + 2 * convErr a j := by
    by_cases h : j % 2 = 1
    · exact ⟨-(2 * convErr a j), zM_lo a j, if_pos h, by ring⟩
    · exact ⟨-zM_lo a j, 2 * convErr a j, if_neg h, by ring⟩
  have hglen_pos : 0 < g₂ - g₁ := by rw [hglen]; linarith [(zM_lo_hi_spec ha j).1]
  have hglen_ub : g₂ - g₁ < ((4 ^ (j + 1) : ℝ) + 4) * convErr a j := by
    have hβle : convErr a (j + 1) < convErr a j := by
      have h1 := (zM_convErr_ratio ha (j + 1)).1
      have ha16 : (16 : ℝ) ≤ (a (j + 1) : ℝ) := by exact_mod_cast zM_a_ge_16 ha (j + 1)
      have hp := zM_convErr_pos ha (j + 1)
      change _ < convErr a j at h1; nlinarith
    rw [hglen]; dsimp [zM_lo]; push_cast; linarith
  have hglen_half : g₂ - g₁ < (1 / 2 : ℝ) * zM_prevErr a j := by
    have h1 := (zM_convErr_ratio ha j).1
    have haj : (16 : ℝ) ^ (j + 1) ≤ (a j : ℝ) := by exact_mod_cast ha j
    have h2mul : 2 * ((4 ^ (j + 1) : ℝ) + 4) ≤ (16 : ℝ) ^ (j + 1) := by
      have h4 : (16 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
        calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
          _ ≤ (4 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h16 : (16 : ℝ) ^ (j + 1) = (4 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1) := by
        calc (16 : ℝ) ^ (j + 1) = ((4 : ℝ) * 4) ^ (j + 1) := by norm_num
          _ = _ := mul_pow 4 4 (j + 1)
      rw [h16]; nlinarith
    nlinarith
  let gapArc : ℕ → Set UnitAddCircle := fun r =>
    (fun t : ℝ => (t : UnitAddCircle)) ''
      ((fun u : ℝ => u + (r : ℝ) * rapidAngle a) '' zM_gapInterval a j)
  let hitP : ℕ → Prop := fun r =>
    ∃ m : ℤ, (r : ℝ) * rapidAngle a - (m : ℝ) ∈ Icc (c - g₂) (d - g₁)
  let R : Finset ℕ :=
    @Finset.filter ℕ hitP (Classical.decPred hitP) (Finset.range (convDen a j))
  have hmemR : ∀ r : ℕ, r ∈ R ↔ r < convDen a j ∧ hitP r := fun r => by
    simp [R, Finset.mem_range]
  have hsub : ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) ∩ holeSet a j ⊆
      ⋃ r ∈ R, gapArc r := by
    rintro _ ⟨⟨t, ⟨ht1, ht2⟩, rfl⟩, hzH⟩
    obtain ⟨r, hrR, _, ⟨u, huG, rfl⟩, heq⟩ := mem_iUnion₂.mp (zM_holeSet_subset_gaps ha hj hzH)
    rw [hG] at huG
    obtain ⟨m, hm⟩ := (zM_coe_eq_iff _ _).mp heq
    refine mem_iUnion₂.mpr ⟨r, (hmemR r).mpr ⟨Finset.mem_range.mp hrR,
      m, by linarith [huG.2], by linarith [huG.1]⟩, ?_⟩
    exact ⟨u + (r : ℝ) * rapidAngle a, ⟨u, hG.symm ▸ huG, rfl⟩, heq⟩
  let f : ℕ → ℝ := fun r => (r : ℝ) * rapidAngle a - (⌊(r : ℝ) * rapidAngle a - (c - g₂)⌋ : ℝ)
  have hf_eq : ∀ r ∈ R, f r ∈ Icc (c - g₂) (d - g₁) ∧
      ∃ m : ℤ, f r = (r : ℝ) * rapidAngle a - (m : ℝ) := by
    intro r hr
    obtain ⟨-, m, hm1, hm2⟩ := (hmemR r).mp hr
    have hspan : (d - g₁) - (c - g₂) < 1 := by
      have hp16 := zM_prevErr_le_one_sixteenth ha hj
      linarith
    have hmeq : m = ⌊(r : ℝ) * rapidAngle a - (c - g₂)⌋ :=
      (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
    exact ⟨⟨by dsimp [f]; rw [← hmeq]; exact hm1, by dsimp [f]; rw [← hmeq]; exact hm2⟩,
      ⌊(r : ℝ) * rapidAngle a - (c - g₂)⌋, rfl⟩
  have hRcard : (R.card : ℝ) ≤ 4 * (d - c) / zM_prevErr a j := by
    by_cases hRne : R.Nonempty
    · have h1 := zM_finset_spaced_card R hRne f hprev (fun r hr => (hf_eq r hr).1)
        (fun r₁ hr₁ r₂ hr₂ hne => by
          obtain ⟨m₁, hm₁⟩ := (hf_eq r₁ hr₁).2
          obtain ⟨m₂, hm₂⟩ := (hf_eq r₂ hr₂).2
          have hl1 := ((hmemR r₁).mp hr₁).1
          have hl2 := ((hmemR r₂).mp hr₂).1
          let dz : ℤ := (r₁ : ℤ) - (r₂ : ℤ)
          have hdz0 : dz ≠ 0 := by dsimp [dz]; omega
          have hdzlt : dz.natAbs < convDen a j := by dsimp [dz]; omega
          have hge : zM_prevErr a j ≤ |(dz : ℝ) * rapidAngle a - ((m₁ - m₂ : ℤ) : ℝ)| :=
            zM_best_approx ha hj hdz0 hdzlt
          have hid : f r₁ - f r₂ = (dz : ℝ) * rapidAngle a - ((m₁ - m₂ : ℤ) : ℝ) := by
            rw [hm₁, hm₂]; dsimp [dz]; push_cast; ring
          rwa [hid])
      have hspan : ((d - g₁) - (c - g₂)) / zM_prevErr a j + 1 ≤
          4 * (d - c) / zM_prevErr a j := by
        rw [div_add_one hprev.ne', div_le_div_iff₀ hprev hprev]
        nlinarith
      exact h1.trans hspan
    · rw [Finset.not_nonempty_iff_eq_empty.mp hRne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hgarc_vol : ∀ r : ℕ, volume (gapArc r) = ENNReal.ofReal (g₂ - g₁) := by
    intro r
    have heq : gapArc r = (fun t : ℝ => (t : UnitAddCircle)) ''
        Icc (g₁ + (r : ℝ) * rapidAngle a) (g₂ + (r : ℝ) * rapidAngle a) := by
      dsimp [gapArc]; rw [hG]; congr 1; ext t
      exact ⟨fun ⟨u, ⟨h1, h2⟩, ht⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨t - (r : ℝ) * rapidAngle a, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hlen1 : g₂ - g₁ ≤ 1 := by linarith [zM_prevErr_le_one_sixteenth ha hj]
    rw [heq, zM_volume_coe_Icc (by linarith) (by linarith)]
    congr 1; ring
  have hvol_le : volume (((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) ∩ holeSet a j) ≤
      ENNReal.ofReal ((R.card : ℝ) * (g₂ - g₁)) := by
    calc volume (((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) ∩ holeSet a j)
        ≤ ∑ r ∈ R, volume (gapArc r) := (measure_mono hsub).trans (measure_biUnion_finset_le R _)
      _ = ENNReal.ofReal ((R.card : ℝ) * (g₂ - g₁)) := by
          simp only [hgarc_vol, Finset.sum_const, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have htr_le :
      (volume (((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) ∩ holeSet a j)).toReal ≤
        (R.card : ℝ) * (g₂ - g₁) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hglen_pos.le)] at h1
  have hprod : (R.card : ℝ) * (g₂ - g₁) ≤ (2 / (4 : ℝ) ^ j) * (d - c) := by
    have hstep1 : (R.card : ℝ) * (g₂ - g₁) ≤
        (4 * (d - c) / zM_prevErr a j) * (((4 ^ (j + 1) : ℝ) + 4) * convErr a j) :=
      mul_le_mul hRcard hglen_ub.le hglen_pos.le (by positivity)
    have hprev_ge : (16 : ℝ) ^ (j + 1) * convErr a j ≤ zM_prevErr a j := by
      have haj : (16 : ℝ) ^ (j + 1) ≤ (a j : ℝ) := by exact_mod_cast ha j
      exact (mul_le_mul_of_nonneg_right haj hβj.le).trans (zM_convErr_ratio ha j).1.le
    have hcoef : 4 * ((4 ^ (j + 1) : ℝ) + 4) * convErr a j / zM_prevErr a j ≤
        2 / (4 : ℝ) ^ j := by
      rw [div_le_div_iff₀ hprev (by positivity)]
      have h16 : (16 : ℝ) ^ (j + 1) = (4 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1) := by
        calc (16 : ℝ) ^ (j + 1) = ((4 : ℝ) * 4) ^ (j + 1) := by norm_num
          _ = _ := mul_pow 4 4 (j + 1)
      have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := le_self_pow₀ (by norm_num) (by omega)
      have hnum : 4 * ((4 ^ (j + 1) : ℝ) + 4) * (4 : ℝ) ^ j ≤ 2 * (16 : ℝ) ^ (j + 1) := by
        have hfj : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by rw [pow_succ]; ring
        rw [h16]; nlinarith [show (0 : ℝ) < (4 : ℝ) ^ j by positivity]
      calc 4 * ((4 ^ (j + 1) : ℝ) + 4) * convErr a j * (4 : ℝ) ^ j
          = (4 * ((4 ^ (j + 1) : ℝ) + 4) * (4 : ℝ) ^ j) * convErr a j := by ring
        _ ≤ (2 * (16 : ℝ) ^ (j + 1)) * convErr a j := mul_le_mul_of_nonneg_right hnum hβj.le
        _ = 2 * ((16 : ℝ) ^ (j + 1) * convErr a j) := by ring
        _ ≤ 2 * zM_prevErr a j := mul_le_mul_of_nonneg_left hprev_ge (by norm_num)
    have hrew : (4 * (d - c) / zM_prevErr a j) * (((4 ^ (j + 1) : ℝ) + 4) * convErr a j) =
        (4 * ((4 ^ (j + 1) : ℝ) + 4) * convErr a j / zM_prevErr a j) * (d - c) := by ring
    rw [hrew] at hstep1
    exact hstep1.trans (mul_le_mul_of_nonneg_right hcoef (by linarith))
  exact htr_le.trans hprod

private theorem zM_arc_diff_tail_pos {a : ℕ → ℕ} (ha : IsRapidQuotients a) {M : ℕ} (hM : 1 ≤ M)
    {c d : ℝ} (hlow : (1 / 2 : ℝ) * zM_prevErr a M ≤ d - c) (hhigh : d - c ≤ 1 / 2) :
    0 < volume (((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) \
      ⋃ j : ℕ, holeSet a (M + j)) := by
  let I : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d
  let T : Set UnitAddCircle := ⋃ j : ℕ, I ∩ holeSet a (M + j)
  have hprevM := zM_prevErr_pos ha M
  have hcd : 0 < d - c := by linarith
  have hIvol : volume I = ENNReal.ofReal (d - c) :=
    zM_volume_coe_Ioo (by linarith) (by linarith)
  have hstep : ∀ j : ℕ,
      volume (I ∩ holeSet a (M + j)) ≤ ENNReal.ofReal ((2 / (4 : ℝ) ^ (M + j)) * (d - c)) := by
    intro j
    have hprev_le : zM_prevErr a (M + j) ≤ zM_prevErr a M := by
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = m + 1 := ⟨M - 1, by omega⟩
      have he : m + 1 + j = (m + j) + 1 := by omega
      rw [he]
      exact zM_convErr_anti ha (Nat.le_add_right m j)
    have hj := zM_holeSet_local_volume ha (by omega : 1 ≤ M + j)
      (le_trans (mul_le_mul_of_nonneg_left hprev_le (by norm_num)) hlow) hhigh
    rw [← ENNReal.ofReal_toReal (zM_volume_ne_top (I ∩ holeSet a (M + j)))]
    exact ENNReal.ofReal_le_ofReal hj
  have hsum : HasSum (fun j : ℕ => (2 / (4 : ℝ) ^ (M + j)) * (d - c))
      (((2 / (4 : ℝ) ^ M) * (d - c)) / (1 - 1 / 4)) := by
    have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
      ((2 / (4 : ℝ) ^ M) * (d - c))
    have hfun : (fun j : ℕ => (2 / (4 : ℝ) ^ (M + j)) * (d - c)) =
        (fun j : ℕ => ((2 / (4 : ℝ) ^ M) * (d - c)) * (1 / 4 : ℝ) ^ j) := by
      funext j; rw [pow_add, one_div_pow]; field_simp
    rwa [← hfun] at h1
  have hTle : volume T ≤ ENNReal.ofReal ((2 / 3 : ℝ) * (d - c)) := by
    calc volume T ≤ ∑' j : ℕ, volume (I ∩ holeSet a (M + j)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 / (4 : ℝ) ^ (M + j)) * (d - c)) :=
          ENNReal.tsum_le_tsum hstep
      _ = ENNReal.ofReal (∑' j : ℕ, (2 / (4 : ℝ) ^ (M + j)) * (d - c)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable).symm
      _ = ENNReal.ofReal (((2 / (4 : ℝ) ^ M) * (d - c)) / (1 - 1 / 4)) := by rw [hsum.tsum_eq]
      _ ≤ ENNReal.ofReal ((2 / 3 : ℝ) * (d - c)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h4M : (4 : ℝ) ≤ (4 : ℝ) ^ M := le_self_pow₀ (by norm_num) (by omega)
          have h24 : 2 / (4 : ℝ) ^ M ≤ 2 / 4 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4M
          have hmul : (2 / (4 : ℝ) ^ M) * (d - c) ≤ (1 / 2 : ℝ) * (d - c) :=
            (mul_le_mul_of_nonneg_right h24 hcd.le).trans_eq (by ring)
          have hdiv3 : ((2 / (4 : ℝ) ^ M) * (d - c)) / (3 / 4 : ℝ) ≤
              ((1 / 2 : ℝ) * (d - c)) / (3 / 4 : ℝ) :=
            div_le_div_of_nonneg_right hmul (by norm_num)
          have hsub4 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
          rw [hsub4]; linarith
  have hTlt : volume T < volume I := by
    rw [hIvol]
    have h23 : (2 / 3 : ℝ) * (d - c) < d - c := by linarith
    exact lt_of_le_of_lt hTle ((ENNReal.ofReal_lt_ofReal_iff hcd).mpr h23)
  have hsubI : I ⊆ (I \ ⋃ j : ℕ, holeSet a (M + j)) ∪ T := by
    intro z hzI
    by_cases hz : z ∈ ⋃ j : ℕ, holeSet a (M + j)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨j, hzI, hj⟩)
    · exact Or.inl ⟨hzI, hz⟩
  by_contra hle
  have h0 : volume (I \ ⋃ j : ℕ, holeSet a (M + j)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hIle : volume I ≤ volume T := by
    calc volume I ≤ volume (I \ ⋃ j : ℕ, holeSet a (M + j)) + volume T :=
          (measure_mono hsubI).trans (measure_union_le _ _)
      _ = volume T := by rw [h0, zero_add]
  exact (not_lt_of_ge hIle) hTlt

private def zM_endptSet (a : ℕ → ℕ) (k : ℕ) : Set UnitAddCircle :=
  {z | ∃ t : ℕ, convDen a k < t ∧ t < convDen a (k + 1) ∧
    z = (((t : ℝ) * rapidAngle a : ℝ) : UnitAddCircle)}

private theorem zM_endptSet_finite (a : ℕ → ℕ) (k : ℕ) : (zM_endptSet a k).Finite := by
  refine ((Finset.Ioo (convDen a k) (convDen a (k + 1))).finite_toSet.image
    (fun t : ℕ => (((t : ℝ) * rapidAngle a : ℝ) : UnitAddCircle))).subset ?_
  rintro _ ⟨t, ht1, ht2, rfl⟩
  exact ⟨t, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr ⟨ht1, ht2⟩), rfl⟩

private theorem zM_baseThick_endpts_in_endptSet {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ}
    (hk : 1 ≤ k) {r : ℕ} (hr : r < convDen a k) :
    let p : ℝ × ℝ := if k % 2 = 1 then (zM_lo a k, zM_hi a k) else (-zM_hi a k, -zM_lo a k)
    (((p.1 + (r : ℝ) * rapidAngle a : ℝ) : UnitAddCircle) ∈ zM_endptSet a k) ∧
      (((p.2 + (r : ℝ) * rapidAngle a : ℝ) : UnitAddCircle) ∈ zM_endptSet a k) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  have hqn_pos : 1 ≤ convDen a n := zM_convDen_pos ha n
  have hqk_pos : 1 ≤ convDen a (n + 1) := zM_convDen_pos ha (n + 1)
  have ha4 : 4 ^ (n + 2) + 4 < a (n + 1) := zM_four_add_lt_a ha (n + 1)
  let s : ℕ := a (n + 1) - 4 ^ (n + 2) - 1
  have hs_ge : 2 ≤ s := by dsimp [s]; omega
  have hs_lt : s < a (n + 1) := by
    have ha1 : 4 ≤ a (n + 1) := le_trans (by norm_num) (zM_a_ge_16 ha (n + 1))
    have h4p : 1 ≤ 4 ^ (n + 2) := Nat.one_le_pow _ _ (by norm_num)
    exact @Nat.sub_lt (a (n + 1)) (4 ^ (n + 2) + 1) (by omega) (by omega)
  let t₁ : ℕ := convDen a n + convDen a (n + 1) + r
  let t₂ : ℕ := convDen a n + s * convDen a (n + 1) + r
  have ht₁_b : convDen a (n + 1) < t₁ ∧ t₁ < convDen a (n + 2) := by
    refine ⟨by dsimp [t₁]; omega, ?_⟩
    have hrec : convDen a (n + 2) = a (n + 1) * convDen a (n + 1) + convDen a n := rfl
    have h3 : 3 * convDen a (n + 1) ≤ a (n + 1) * convDen a (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp [t₁]; omega
  have ht₂_b : convDen a (n + 1) < t₂ ∧ t₂ < convDen a (n + 2) := by
    refine ⟨by dsimp [t₂]; nlinarith, ?_⟩
    have hrec : convDen a (n + 2) = a (n + 1) * convDen a (n + 1) + convDen a n := rfl
    have hs1 : (s + 1) * convDen a (n + 1) ≤ a (n + 1) * convDen a (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp [t₂]; nlinarith
  have hlo_alt : zM_lo a (n + 1) = convErr a n - (s : ℝ) * convErr a (n + 1) := by
    have hst := zM_convErr_step a (n + 1)
    have hsr : (s : ℝ) = (a (n + 1) : ℝ) - (4 ^ (n + 2) : ℝ) - 1 := by
      have h1 : 4 ^ (n + 2) + 1 ≤ a (n + 1) := by omega
      have he : s = a (n + 1) - (4 ^ (n + 2) + 1) := by omega
      rw [he, Nat.cast_sub h1]; push_cast; ring
    change convErr a n = _ at hst
    have hlo_d : zM_lo a (n + 1) =
        convErr a (n + 2) + ((4 : ℝ) ^ (n + 2) + 1) * convErr a (n + 1) := by
      dsimp [zM_lo]; push_cast; ring
    rw [hlo_d, hsr]; linarith
  by_cases hodd : (n + 1) % 2 = 1
  · have hevn : Even n := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · exact ⟨m, by ring⟩
      · omega
    have hqn : convErr a n = (convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ) := by
      simp [convErr, hevn.neg_one_pow]
    have hqk : convErr a (n + 1) =
        -((convDen a (n + 1) : ℝ) * rapidAngle a - (convNum a (n + 1) : ℝ)) := by
      simp [convErr, hevn.add_one.neg_one_pow]
    simp only [if_pos hodd]
    refine ⟨⟨t₂, ht₂_b.1, ht₂_b.2, (zM_coe_eq_iff _ _).mpr
      ⟨-((convNum a n : ℤ) + (s : ℤ) * (convNum a (n + 1) : ℤ)), ?_⟩⟩,
      ⟨t₁, ht₁_b.1, ht₁_b.2, (zM_coe_eq_iff _ _).mpr
      ⟨-((convNum a n : ℤ) + (convNum a (n + 1) : ℤ)), ?_⟩⟩⟩
    · rw [hlo_alt, hqn, hqk]; dsimp [t₂]; push_cast; ring
    · dsimp [zM_hi, zM_prevErr, t₁]; rw [hqn, hqk]; push_cast; ring
  · have hoddn : Odd n := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · omega
      · exact ⟨m, rfl⟩
    have hqn : convErr a n = -((convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ)) := by
      simp [convErr, hoddn.neg_one_pow]
    have hqk : convErr a (n + 1) =
        (convDen a (n + 1) : ℝ) * rapidAngle a - (convNum a (n + 1) : ℝ) := by
      simp [convErr, hoddn.add_one.neg_one_pow]
    simp only [if_neg hodd]
    refine ⟨⟨t₁, ht₁_b.1, ht₁_b.2, (zM_coe_eq_iff _ _).mpr
      ⟨-((convNum a n : ℤ) + (convNum a (n + 1) : ℤ)), ?_⟩⟩,
      ⟨t₂, ht₂_b.1, ht₂_b.2, (zM_coe_eq_iff _ _).mpr
      ⟨-((convNum a n : ℤ) + (s : ℤ) * (convNum a (n + 1) : ℤ)), ?_⟩⟩⟩
    · dsimp [zM_hi, zM_prevErr, t₁]; rw [hqn, hqk]; push_cast; ring
    · rw [hlo_alt, hqn, hqk]; dsimp [t₂]; push_cast; ring

private theorem zM_thickSet_diff_endpt_isOpen {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ}
    (hk : 1 ≤ k) : IsOpen (thickSet a k \ zM_endptSet a k) := by
  let Bopen : Set ℝ :=
    if k % 2 = 1 then Ioo (zM_lo a k) (zM_hi a k) else Ioo (-zM_hi a k) (-zM_lo a k)
  let U : Set UnitAddCircle := ⋃ r ∈ Finset.range (convDen a k),
    (fun t : ℝ => (t : UnitAddCircle)) '' ((fun u : ℝ => u + (r : ℝ) * rapidAngle a) '' Bopen)
  have hUopen : IsOpen U := isOpen_biUnion fun r _ =>
    zM_isOpenMap_coe _ ((isOpenMap_add_right _ _ (by
      dsimp [Bopen]; by_cases h : k % 2 = 1 <;> simp [h, isOpen_Ioo])))
  have heq : thickSet a k \ zM_endptSet a k = U \ zM_endptSet a k := by
    ext z
    change z ∈ thickSet a k ∧ z ∉ zM_endptSet a k ↔ z ∈ U ∧ z ∉ zM_endptSet a k
    rw [and_congr_left_iff]
    intro hnot
    constructor
    · intro hzF
      obtain ⟨r, hrR, _, ⟨u, huB, rfl⟩, rfl⟩ := mem_iUnion₂.mp hzF
      have hend := zM_baseThick_endpts_in_endptSet ha hk (Finset.mem_range.mp hrR)
      refine mem_iUnion₂.mpr ⟨r, hrR, u + (r : ℝ) * rapidAngle a, ⟨u, ?_, rfl⟩, rfl⟩
      rw [zM_baseThick_eq] at huB
      by_cases hodd : k % 2 = 1
      · simp only [if_pos hodd] at huB hend
        simp only [Bopen, if_pos hodd]
        refine ⟨lt_of_le_of_ne huB.1 fun he => hnot (he ▸ hend.1),
          lt_of_le_of_ne huB.2 fun he => hnot (he.symm ▸ hend.2)⟩
      · simp only [if_neg hodd] at huB hend
        simp only [Bopen, if_neg hodd]
        refine ⟨lt_of_le_of_ne huB.1 fun he => hnot (he ▸ hend.1),
          lt_of_le_of_ne huB.2 fun he => hnot (he.symm ▸ hend.2)⟩
    · intro hzU
      obtain ⟨r, hrR, _, ⟨u, huO, rfl⟩, rfl⟩ := mem_iUnion₂.mp hzU
      refine mem_iUnion₂.mpr ⟨r, hrR, u + (r : ℝ) * rapidAngle a, ⟨u, ?_, rfl⟩, rfl⟩
      rw [zM_baseThick_eq]
      by_cases hodd : k % 2 = 1 <;> simp only [Bopen, hodd, ↓reduceIte] at huO ⊢ <;>
        exact Ioo_subset_Icc_self huO
  rw [heq]
  exact hUopen.sdiff (zM_endptSet_finite a k).isClosed

private theorem zM_endptSet_disjoint {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k₁ k₂ : ℕ}
    (hne : k₁ ≠ k₂) : Disjoint (zM_endptSet a k₁) (zM_endptSet a k₂) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨t₁, h1a, h1b, rfl⟩ ⟨t₂, h2a, h2b, heq⟩
  have htne : t₁ ≠ t₂ := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hle : convDen a (k₁ + 1) ≤ convDen a k₂ := zM_convDen_mono ha (by omega)
      omega
    · have hle : convDen a (k₂ + 1) ≤ convDen a k₁ := zM_convDen_mono ha (by omega)
      omega
  obtain ⟨m, hm⟩ := (zM_coe_eq_iff _ _).mp heq.symm
  have hd0 : ((t₁ : ℝ) - (t₂ : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast htne)
  have hqr : (((t₁ : ℚ) - (t₂ : ℚ) : ℚ) : ℝ) = (t₁ : ℝ) - (t₂ : ℝ) := by push_cast; rfl
  exact zM_rapidAngle_irrational ha ⟨(-m : ℚ) / ((t₁ : ℚ) - (t₂ : ℚ)), by
    rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, hqr, div_eq_iff hd0]
    linarith⟩

private theorem zM_endptSet_spacing {a : ℕ → ℕ} (ha : IsRapidQuotients a) {M k₁ k₂ : ℕ}
    (hM : 1 ≤ M) (hk₁ : k₁ < M) (hk₂ : k₂ < M) (hne : k₁ ≠ k₂) {u₁ u₂ : ℝ}
    (hu₁ : (u₁ : UnitAddCircle) ∈ zM_endptSet a k₁)
    (hu₂ : (u₂ : UnitAddCircle) ∈ zM_endptSet a k₂) :
    zM_prevErr a M ≤ |u₁ - u₂| := by
  obtain ⟨t₁, h1a, h1b, he1⟩ := hu₁
  obtain ⟨t₂, h2a, h2b, he2⟩ := hu₂
  obtain ⟨m₁, hm₁⟩ := (zM_coe_eq_iff _ _).mp he1
  obtain ⟨m₂, hm₂⟩ := (zM_coe_eq_iff _ _).mp he2
  have ht1M : t₁ < convDen a M := lt_of_lt_of_le h1b (zM_convDen_mono ha (by omega))
  have ht2M : t₂ < convDen a M := lt_of_lt_of_le h2b (zM_convDen_mono ha (by omega))
  have htne : t₁ ≠ t₂ := by
    intro he; subst he
    exact disjoint_left.mp (zM_endptSet_disjoint ha hne)
      (⟨t₁, h1a, h1b, he1⟩ : (u₁ : UnitAddCircle) ∈ zM_endptSet a k₁)
      (he1.trans he2.symm ▸ (⟨t₁, h2a, h2b, he2⟩ : (u₂ : UnitAddCircle) ∈ zM_endptSet a k₂))
  let dz : ℤ := (t₁ : ℤ) - (t₂ : ℤ)
  have hdz0 : dz ≠ 0 := by dsimp [dz]; omega
  have hdzlt : dz.natAbs < convDen a M := by dsimp [dz]; omega
  have hge : zM_prevErr a M ≤ |(dz : ℝ) * rapidAngle a - ((m₂ - m₁ : ℤ) : ℝ)| :=
    zM_best_approx ha hM hdz0 hdzlt
  have hid : u₁ - u₂ = (dz : ℝ) * rapidAngle a - ((m₂ - m₁ : ℤ) : ℝ) := by
    dsimp [dz]; push_cast; linarith
  rwa [hid]

private theorem zM_Ioo_const_of_no_endpt {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ}
    (hk : 1 ≤ k) {c d : ℝ} (hno : ∀ t ∈ Ioo c d, (t : UnitAddCircle) ∉ zM_endptSet a k) :
    ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d ⊆ thickSet a k) ∨
      ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d ⊆ holeSet a k) := by
  let U₁ : Set ℝ := (fun t : ℝ => (t : UnitAddCircle)) ⁻¹' (thickSet a k \ zM_endptSet a k)
  let U₂ : Set ℝ := (fun t : ℝ => (t : UnitAddCircle)) ⁻¹' holeSet a k
  have ho₁ : IsOpen U₁ := (zM_thickSet_diff_endpt_isOpen ha hk).preimage zM_continuous_coe
  have ho₂ : IsOpen U₂ := (zM_holeSet_isOpen a k).preimage zM_continuous_coe
  have hcov : Ioo c d ⊆ U₁ ∪ U₂ := fun t ht => by
    by_cases h : (t : UnitAddCircle) ∈ thickSet a k
    · exact Or.inl ⟨h, hno t ht⟩
    · exact Or.inr h
  have hdisj : Disjoint (Ioo c d ∩ U₁) (Ioo c d ∩ U₂) :=
    disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2.1
  by_contra hnor
  obtain ⟨hn1, hn2⟩ := not_or.mp hnor
  have hne1 : (Ioo c d ∩ U₁).Nonempty := by
    obtain ⟨_, ⟨t, ht, rfl⟩, htF⟩ := not_subset.mp hn2
    exact ⟨t, ht, not_not.mp htF, hno t ht⟩
  have hne2 : (Ioo c d ∩ U₂).Nonempty := by
    obtain ⟨_, ⟨t, ht, rfl⟩, htH⟩ := not_subset.mp hn1
    exact ⟨t, ht, htH⟩
  obtain ⟨t, ht, hu1, hu2⟩ := isPreconnected_Ioo U₁ U₂ ho₁ ho₂ hcov hne1 hne2
  exact disjoint_left.mp hdisj ⟨ht, hu1⟩ ⟨ht, hu2⟩

private theorem zM_one_sided_thick_preserve {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    (x₀ : ℝ) (K : ℕ) :
    ∃ s : Bool, ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ k ∈ Finset.Icc 1 K, (x₀ : UnitAddCircle) ∈ thickSet a k →
        ∀ t ∈ (if s then Ioo x₀ (x₀ + r₀) else Ioo (x₀ - r₀) x₀),
          (t : UnitAddCircle) ∈ thickSet a k := by
  let z₀ : UnitAddCircle := (x₀ : UnitAddCircle)
  have hside_endpt : ∀ k : ℕ, 1 ≤ k → z₀ ∈ thickSet a k → z₀ ∈ zM_endptSet a k →
      ∃ s : Bool, ∃ δ : ℝ, 0 < δ ∧
        ∀ t ∈ (if s then Ioo x₀ (x₀ + δ) else Ioo (x₀ - δ) x₀),
          (t : UnitAddCircle) ∈ thickSet a k := by
    intro k _ hzF _
    obtain ⟨r, hrR, _, ⟨u, huB, rfl⟩, heq⟩ := mem_iUnion₂.mp hzF
    obtain ⟨c, d, hB, -, hpos, -⟩ := zM_baseThick_Icc ha k
    rw [hB] at huB
    obtain ⟨m, hm⟩ := (zM_coe_eq_iff _ _).mp heq
    by_cases hmid : u < d
    · refine ⟨true, d - u, sub_pos.mpr hmid, fun t ⟨ht1, ht2⟩ => ?_⟩
      refine mem_iUnion₂.mpr ⟨r, hrR, (u + (t - x₀)) + (r : ℝ) * rapidAngle a,
        ⟨u + (t - x₀), hB.symm ▸ ⟨by linarith [huB.1], by linarith⟩, rfl⟩, ?_⟩
      exact (zM_coe_eq_iff _ _).mpr ⟨m, by linarith⟩
    · have hud : u = d := le_antisymm huB.2 (not_lt.mp hmid)
      refine ⟨false, d - c, hpos, fun t ⟨ht1, ht2⟩ => ?_⟩
      refine mem_iUnion₂.mpr ⟨r, hrR, (d - (x₀ - t)) + (r : ℝ) * rapidAngle a,
        ⟨d - (x₀ - t), hB.symm ▸ ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      exact (zM_coe_eq_iff _ _).mpr ⟨m, by linarith⟩
  have hboth_non : ∀ k : ℕ, 1 ≤ k → z₀ ∈ thickSet a k → z₀ ∉ zM_endptSet a k →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t - x₀| < δ → (t : UnitAddCircle) ∈ thickSet a k := by
    intro k hk hzF hnot
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      ((zM_thickSet_diff_endpt_isOpen ha hk).preimage zM_continuous_coe) x₀ ⟨hzF, hnot⟩
    exact ⟨δ, hδ, fun t ht => (hball (by rwa [Metric.mem_ball, Real.dist_eq])).1⟩
  have hex_s : ∃ s : Bool, ∀ k ∈ Finset.Icc 1 K, z₀ ∈ thickSet a k →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ (if s then Ioo x₀ (x₀ + δ) else Ioo (x₀ - δ) x₀),
        (t : UnitAddCircle) ∈ thickSet a k := by
    by_cases hE : ∃ ks ∈ Finset.Icc 1 K, z₀ ∈ thickSet a ks ∧ z₀ ∈ zM_endptSet a ks
    · obtain ⟨ks, hks, hzFs, hzEs⟩ := hE
      obtain ⟨s, δs, hδs, hss⟩ := hside_endpt ks (Finset.mem_Icc.mp hks).1 hzFs hzEs
      refine ⟨s, fun k hk hzF => ?_⟩
      by_cases hkk : k = ks
      · subst hkk; exact ⟨δs, hδs, hss⟩
      · have hnot : z₀ ∉ zM_endptSet a k :=
          fun h => disjoint_left.mp (zM_endptSet_disjoint ha hkk) h hzEs
        obtain ⟨δ, hδ, hall⟩ := hboth_non k (Finset.mem_Icc.mp hk).1 hzF hnot
        refine ⟨δ, hδ, fun t ht => hall t ?_⟩
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioo] at ht <;>
          rw [abs_lt] <;> constructor <;> linarith
    · refine ⟨true, fun k hk hzF => ?_⟩
      have hnot : z₀ ∉ zM_endptSet a k := fun h => hE ⟨k, hk, hzF, h⟩
      obtain ⟨δ, hδ, hall⟩ := hboth_non k (Finset.mem_Icc.mp hk).1 hzF hnot
      exact ⟨δ, hδ, fun t ⟨ht1, ht2⟩ => hall t (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  obtain ⟨s, hspec⟩ := hex_s
  have hfin : ∀ m : ℕ, m ≤ K → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ k ∈ Finset.Icc 1 m, z₀ ∈ thickSet a k →
        ∀ t ∈ (if s then Ioo x₀ (x₀ + r₀) else Ioo (x₀ - r₀) x₀),
          (t : UnitAddCircle) ∈ thickSet a k := by
    intro m
    induction m with
    | zero => intro _; exact ⟨1, one_pos, fun k hk => by simp at hk⟩
    | succ j ih =>
      intro hjK
      obtain ⟨r₁, hr₁, h₁⟩ := ih (by omega)
      by_cases hzF : z₀ ∈ thickSet a (j + 1)
      · obtain ⟨δ, hδ, h₂⟩ := hspec (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hjK⟩) hzF
        refine ⟨min r₁ δ, lt_min hr₁ hδ, fun k hk hzk t ht => ?_⟩
        have hsub1 : t ∈ (if s then Ioo x₀ (x₀ + r₁) else Ioo (x₀ - r₁) x₀) := by
          have hm1 : min r₁ δ ≤ r₁ := min_le_left _ _
          cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioo] at ht ⊢ <;>
            exact ⟨by linarith, by linarith⟩
        have hsub2 : t ∈ (if s then Ioo x₀ (x₀ + δ) else Ioo (x₀ - δ) x₀) := by
          have hm2 : min r₁ δ ≤ δ := min_le_right _ _
          cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioo] at ht ⊢ <;>
            exact ⟨by linarith, by linarith⟩
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).2 with rfl | hlt
        · exact h₂ t hsub2
        · exact h₁ k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩) hzk t hsub1
      · refine ⟨r₁, hr₁, fun k hk hzk t ht => ?_⟩
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hk).2 with rfl | hlt
        · exact False.elim (hzF hzk)
        · exact h₁ k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩) hzk t ht
  obtain ⟨r₀, hr₀, hfinK⟩ := hfin K le_rfl
  exact ⟨s, r₀, hr₀, hfinK⟩

private theorem zM_essCore_at_most_one_extra_hole {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    (z₀ : UnitAddCircle) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ K₀, ∃ S : Set UnitAddCircle, 0 < volume S ∧ S ⊆ Metric.ball z₀ ε ∧
      ∃ j_star : ℕ, K < j_star ∧
        ∀ z ∈ S, ∀ k : ℕ, 1 ≤ k → k ≠ j_star → z ∈ holeSet a k → z₀ ∈ holeSet a k := by
  let K : ℕ :=
    @dite ℕ (∃ k : ℕ, 1 ≤ k ∧ z₀ ∈ zM_endptSet a k) (Classical.propDecidable _)
      (fun h => max K₀ (zM_find h)) (fun _ => K₀)
  have hKge : K₀ ≤ K := by
    dsimp [K]
    by_cases h : ∃ k : ℕ, 1 ≤ k ∧ z₀ ∈ zM_endptSet a k
    · rw [@dif_pos _ (Classical.propDecidable _) h]; exact le_max_left _ _
    · rw [@dif_neg _ (Classical.propDecidable _) h]
  have hno_endpt_gt : ∀ k : ℕ, K < k → z₀ ∉ zM_endptSet a k := by
    intro k hk hzE
    have hex : ∃ m : ℕ, 1 ≤ m ∧ z₀ ∈ zM_endptSet a m := ⟨k, by omega, hzE⟩
    have hm_le : zM_find hex ≤ K := by
      dsimp [K]; rw [@dif_pos _ (Classical.propDecidable _) hex]; exact le_max_right _ _
    have hmspec := zM_find_spec hex
    exact disjoint_left.mp (zM_endptSet_disjoint ha (by omega : k ≠ zM_find hex)) hzE hmspec.2
  obtain ⟨x₀, -, rfl⟩ := AddCircle.eq_coe_Ico z₀
  obtain ⟨s, r₀, hr₀, hside⟩ := zM_one_sided_thick_preserve ha x₀ K
  let r₁ : ℝ := min r₀ (min ε (1 / 2))
  have hr₁ : 0 < r₁ := lt_min hr₀ (lt_min hε (by norm_num))
  obtain ⟨M₀, hM₀⟩ :=
    ((zM_prevErr_tendsto_zero ha).eventually (gt_mem_nhds hr₁)).exists
  let M : ℕ := max (K + 1) M₀
  have hMgt : K < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _)
  have hM1 : 1 ≤ M := by omega
  have hprevM_lt : zM_prevErr a M < r₁ := by
    rcases eq_or_lt_of_le (show M₀ ≤ M from le_max_right (K + 1) M₀) with heq | hlt
    · rw [← heq]; exact hM₀
    · have hM₀_val : zM_prevErr a M₀ < r₁ := hM₀
      cases hM0c : M₀ with
      | zero =>
        rw [hM0c] at hM₀_val
        have h1 : r₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
        change (1 : ℝ) < r₁ at hM₀_val; linarith
      | succ m₀ =>
        obtain ⟨m, hm⟩ : ∃ m : ℕ, M = m + 1 := ⟨M - 1, by omega⟩
        rw [hm]; rw [hM0c] at hM₀_val
        exact lt_of_le_of_lt (zM_convErr_anti ha (by omega : m₀ ≤ m)) hM₀_val
  let len : ℝ := (1 / 2 : ℝ) * zM_prevErr a M
  have hlen_pos : 0 < len := mul_pos (by norm_num) (zM_prevErr_pos ha M)
  let c : ℝ := if s then x₀ else x₀ - len
  let d : ℝ := if s then x₀ + len else x₀
  have hcd_len : d - c = len := by cases s <;> simp [c, d]
  have hlen_lt_r1 : len < r₁ := by
    have hp := zM_prevErr_pos ha M
    dsimp [len]; linarith
  have hI_side : Ioo c d ⊆ (if s then Ioo x₀ (x₀ + r₀) else Ioo (x₀ - r₀) x₀) := by
    have hlt_r0 : len < r₀ := lt_of_lt_of_le hlen_lt_r1 (min_le_left _ _)
    intro t ht
    cases s <;> simp only [c, d, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at ht ⊢ <;>
      exact ⟨by linarith, by linarith⟩
  let S : Set UnitAddCircle :=
    ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) \ ⋃ j : ℕ, holeSet a (M + j)
  have hlen_le_half : d - c ≤ 1 / 2 := by
    rw [hcd_len]
    exact hlen_lt_r1.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSpos : 0 < volume S :=
    zM_arc_diff_tail_pos ha hM1 (by rw [hcd_len]) hlen_le_half
  have hSball : S ⊆ Metric.ball (x₀ : UnitAddCircle) ε := by
    rintro _ ⟨⟨t, ht, rfl⟩, -⟩
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt (zM_dist_coe_le t x₀) ?_
    have hle_e : r₁ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
    have htabs : |t - x₀| < len := by
      cases s <;> simp only [c, d, Bool.false_eq_true, ↓reduceIte, mem_Ioo] at ht <;>
        rw [abs_lt] <;> exact ⟨by linarith, by linarith⟩
    dsimp [len] at htabs; linarith
  have hat_most_one : ∃ j_star : ℕ, K < j_star ∧
      ∀ k : ℕ, K < k → k < M → k ≠ j_star →
        ∀ t ∈ Ioo c d, (t : UnitAddCircle) ∉ zM_endptSet a k := by
    by_cases hex : ∃ j : ℕ, K < j ∧ j < M ∧ ∃ t ∈ Ioo c d, (t : UnitAddCircle) ∈ zM_endptSet a j
    · obtain ⟨js, hj1, hj2, ts, hts, htes⟩ := hex
      refine ⟨js, hj1, fun k hk1 hk2 hkne t ht hte => ?_⟩
      have hsp := zM_endptSet_spacing ha hM1 hk2 hj2 hkne hte htes
      have hdist : |t - ts| < len := by
        have hlen_eq : d - c = len := hcd_len
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hts.1, hts.2]
      have hlen_lt : len < zM_prevErr a M := by
        have hp := zM_prevErr_pos ha M; dsimp [len]; linarith
      linarith
    · refine ⟨K + 1, Nat.lt_succ_self K, fun k hk1 hk2 _ t ht hte => hex ⟨k, hk1, hk2, t, ht, hte⟩⟩
  obtain ⟨j_star, hj_gt, hno_mid⟩ := hat_most_one
  refine ⟨K, hKge, S, hSpos, hSball, j_star, hj_gt, fun z hzS k hk1 hkne hzH => ?_⟩
  by_contra hzF0
  have hzF : (x₀ : UnitAddCircle) ∈ thickSet a k := not_not.mp hzF0
  obtain ⟨⟨t, ht, rfl⟩, hnot_tail⟩ := hzS
  by_cases hkK : k ≤ K
  · exact hzH (hside k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩) hzF t (hI_side ht))
  · by_cases hkM : k < M
    · rcases zM_Ioo_const_of_no_endpt ha hk1 (hno_mid k (by omega) hkM hkne) with hF | hH
      · exact hzH (hF ⟨t, ht, rfl⟩)
      · have hno0 : (x₀ : UnitAddCircle) ∉ zM_endptSet a k := hno_endpt_gt k (by omega)
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
          ((zM_thickSet_diff_endpt_isOpen ha hk1).preimage zM_continuous_coe) x₀ ⟨hzF, hno0⟩
        let u : ℝ := if s then x₀ + min (len / 2) (δ / 2) else x₀ - min (len / 2) (δ / 2)
        have hmp : 0 < min (len / 2) (δ / 2) := lt_min (half_pos hlen_pos) (half_pos hδ)
        have hm1 : min (len / 2) (δ / 2) ≤ len / 2 := min_le_left _ _
        have hm2 : min (len / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
        have huI : u ∈ Ioo c d := by
          cases s <;> simp only [u, c, d, Bool.false_eq_true, ↓reduceIte, mem_Ioo] <;>
            exact ⟨by linarith, by linarith⟩
        have huB : u ∈ Metric.ball x₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq]
          cases s <;> simp only [u, Bool.false_eq_true, ↓reduceIte] <;>
            rw [abs_lt] <;> exact ⟨by linarith, by linarith⟩
        exact (hH ⟨u, huI, rfl⟩) (hball huB).1
    · exact hnot_tail (mem_iUnion.mpr ⟨k - M, by rwa [Nat.add_sub_cancel' (by omega)]⟩)

private theorem zM_mem_harmonicCantor_of_strict {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {z₀ : UnitAddCircle} {B : ℝ} (hB : B < Real.sqrt 2)
    (hsum : ∀ N : ℕ, (∑ k ∈ Finset.Icc k₀ N,
      (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z₀) ≤ B) :
    z₀ ∈ harmonicCantor a k₀ := by
  intro ε hε
  let η : ℝ := Real.sqrt 2 - B
  have hη : 0 < η := sub_pos.mpr hB
  let K₀ : ℕ := max k₀ (⌈1 / η⌉₊ + 1)
  obtain ⟨K, hKge, S, hSpos, hSball, j_star, hj_gt, hpres⟩ :=
    zM_essCore_at_most_one_extra_hole ha z₀ K₀ (by omega) hε
  refine lt_of_lt_of_le hSpos (measure_mono fun z hzS => ⟨fun N => ?_, hSball hzS⟩)
  have hle_pt : (∑ k ∈ Finset.Icc k₀ N,
      (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤
      (∑ k ∈ Finset.Icc k₀ N,
        (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z₀) +
      (1 : ℝ) / (j_star : ℝ) := by
    by_cases hjmem : j_star ∈ Finset.Icc k₀ N
    · rw [← Finset.add_sum_erase _ _ hjmem,
        ← Finset.add_sum_erase (Finset.Icc k₀ N)
          (fun k => (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z₀) hjmem]
      have h1 : (holeSet a j_star).indicator (fun _ => (1 : ℝ) / (j_star : ℝ)) z ≤
          (1 : ℝ) / (j_star : ℝ) := by
        by_cases h : z ∈ holeSet a j_star
        · simp [h]
        · simp only [indicator_of_notMem h]; positivity
      have h2 : (0 : ℝ) ≤ (holeSet a j_star).indicator (fun _ => (1 : ℝ) / (j_star : ℝ)) z₀ :=
        indicator_nonneg (fun _ _ => by positivity) _
      have h3 : (∑ k ∈ (Finset.Icc k₀ N).erase j_star,
          (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤
          ∑ k ∈ (Finset.Icc k₀ N).erase j_star,
            (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z₀ :=
        Finset.sum_le_sum fun k hk => by
          obtain ⟨hkne, hkI⟩ := Finset.mem_erase.mp hk
          have hk1 : 1 ≤ k := le_trans hk₀ (Finset.mem_Icc.mp hkI).1
          by_cases h : z ∈ holeSet a k
          · simp [h, hpres z hzS k hk1 hkne h]
          · simp only [indicator_of_notMem h]
            exact indicator_nonneg (fun _ _ => by positivity) _
      linarith
    · have h3 : (∑ k ∈ Finset.Icc k₀ N,
          (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤
          ∑ k ∈ Finset.Icc k₀ N,
            (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z₀ :=
        Finset.sum_le_sum fun k hk => by
          have hkne : k ≠ j_star := fun he => hjmem (he ▸ hk)
          have hk1 : 1 ≤ k := le_trans hk₀ (Finset.mem_Icc.mp hk).1
          by_cases h : z ∈ holeSet a k
          · simp [h, hpres z hzS k hk1 hkne h]
          · simp only [indicator_of_notMem h]
            exact indicator_nonneg (fun _ _ => by positivity) _
      have hj0 : (0 : ℝ) ≤ 1 / (j_star : ℝ) := by positivity
      linarith
  have hj_inv : (1 : ℝ) / (j_star : ℝ) ≤ η := by
    have hj_gt_inv : 1 / η < (j_star : ℝ) := by
      have h1 : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈1 / η⌉₊ + 1 < j_star :=
        lt_of_le_of_lt ((le_max_right k₀ _).trans hKge) hj_gt
      have h2r : ((⌈1 / η⌉₊ + 1 : ℕ) : ℝ) < (j_star : ℝ) := by exact_mod_cast h2
      push_cast at h2r; linarith
    have hmul : 1 < η * (j_star : ℝ) := by
      have h1 := (div_lt_iff₀ hη).mp hj_gt_inv
      linarith
    have hjpos : (0 : ℝ) < (j_star : ℝ) :=
      Nat.cast_pos.mpr (by omega : 0 < j_star)
    exact ((div_lt_iff₀ hjpos).mpr hmul).le
  linarith [hsum N]

private theorem zM_mem_countingCantor_of_lt {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    {r : ℕ} (hr : 1 ≤ r) {z₀ : UnitAddCircle}
    (hcnt : ∀ N : ℕ, (∑ k ∈ Finset.Icc 1 N,
      (holeSet a k).indicator (fun _ => (1 : ℕ)) z₀) ≤ r - 1) :
    z₀ ∈ countingCantor a r := by
  intro ε hε
  obtain ⟨K, -, S, hSpos, hSball, j_star, -, hpres⟩ :=
    zM_essCore_at_most_one_extra_hole ha z₀ 1 le_rfl hε
  refine lt_of_lt_of_le hSpos (measure_mono fun z hzS => ⟨fun N => ?_, hSball hzS⟩)
  have hle : (∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z) ≤
      (∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z₀) + 1 := by
    by_cases hjmem : j_star ∈ Finset.Icc 1 N
    · rw [← Finset.add_sum_erase _ _ hjmem,
        ← Finset.add_sum_erase (Finset.Icc 1 N)
          (fun k => (holeSet a k).indicator (fun _ => (1 : ℕ)) z₀) hjmem]
      have h1 : (holeSet a j_star).indicator (fun _ => (1 : ℕ)) z ≤ 1 := by
        by_cases h : z ∈ holeSet a j_star <;> simp [h]
      have h2 : (∑ k ∈ (Finset.Icc 1 N).erase j_star,
          (holeSet a k).indicator (fun _ => (1 : ℕ)) z) ≤
          ∑ k ∈ (Finset.Icc 1 N).erase j_star,
            (holeSet a k).indicator (fun _ => (1 : ℕ)) z₀ :=
        Finset.sum_le_sum fun k hk => by
          obtain ⟨hkne, hkI⟩ := Finset.mem_erase.mp hk
          by_cases h : z ∈ holeSet a k
          · simp [h, hpres z hzS k (Finset.mem_Icc.mp hkI).1 hkne h]
          · simp [h]
      omega
    · have h2 : (∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z) ≤
          ∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z₀ :=
        Finset.sum_le_sum fun k hk => by
          have hkne : k ≠ j_star := fun he => hjmem (he ▸ hk)
          by_cases h : z ∈ holeSet a k
          · simp [h, hpres z hzS k (Finset.mem_Icc.mp hk).1 hkne h]
          · simp [h]
      omega
  have h0 := hcnt N
  omega

private noncomputable def zM_trimBase (a : ℕ → ℕ) (k : ℕ) : Set ℝ :=
  if k % 2 = 1 then Icc (zM_lo a k + convErr a k) (zM_hi a k - convErr a k)
  else Icc (-(zM_hi a k - convErr a k)) (-(zM_lo a k + convErr a k))

private def zM_trimThick (a : ℕ → ℕ) (k : ℕ) : Set UnitAddCircle :=
  ⋃ r ∈ Finset.range (convDen a k),
    (fun t : ℝ => (t : UnitAddCircle)) ''
      ((fun u : ℝ => u + (r : ℝ) * rapidAngle a) '' zM_trimBase a k)

private theorem zM_trimThick_ball_subset {a : ℕ → ℕ} (_ha : IsRapidQuotients a) (k : ℕ)
    {x₀ t : ℝ} (hz : (x₀ : UnitAddCircle) ∈ zM_trimThick a k)
    (ht : |t - x₀| ≤ convErr a k) :
    (t : UnitAddCircle) ∈ thickSet a k := by
  obtain ⟨r, hrR, _, ⟨u, huT, rfl⟩, heq⟩ := mem_iUnion₂.mp hz
  obtain ⟨m, hm⟩ := (zM_coe_eq_iff _ _).mp heq
  have htb := abs_le.mp ht
  refine mem_iUnion₂.mpr ⟨r, hrR, (u + (t - x₀)) + (r : ℝ) * rapidAngle a,
    ⟨u + (t - x₀), ?_, rfl⟩, (zM_coe_eq_iff _ _).mpr ⟨m, by linarith⟩⟩
  rw [zM_baseThick_eq]
  by_cases hodd : k % 2 = 1 <;> simp only [zM_trimBase, hodd, ↓reduceIte, mem_Icc] at huT ⊢ <;>
    exact ⟨by linarith, by linarith⟩

private theorem zM_essCore_of_trimmed_tail {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    {T U : Set UnitAddCircle} (hU : IsOpen U) {z₀ : UnitAddCircle} (hzU : z₀ ∈ U)
    {K : ℕ} (_hK : 1 ≤ K) (htail : ∀ m ≥ K, z₀ ∈ zM_trimThick a m)
    (hinc : ∀ z ∈ U, (∀ m ≥ K, z ∈ thickSet a m) → z ∈ T) :
    z₀ ∈ essCore T := by
  intro ε hε
  obtain ⟨x₀, -, rfl⟩ := AddCircle.eq_coe_Ico z₀
  obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.mp hU (x₀ : UnitAddCircle) hzU
  let r₁ : ℝ := min (min ε δ) (1 / 4)
  have hr₁ : 0 < r₁ := lt_min (lt_min hε hδ) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := ((zM_convErr_tendsto_zero ha).eventually (gt_mem_nhds hr₁)).exists
  let M : ℕ := max K M₀
  have hMK : K ≤ M := le_max_left _ _
  have hβM_lt : convErr a M < r₁ :=
    lt_of_le_of_lt (zM_convErr_anti ha (le_max_right K M₀)) hM₀
  have hβM_pos : 0 < convErr a M := zM_convErr_pos ha M
  let c : ℝ := x₀ - convErr a M
  let d : ℝ := x₀ + convErr a M
  let S : Set UnitAddCircle :=
    ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo c d) \ ⋃ j : ℕ, holeSet a (M + 1 + j)
  have hlow : (1 / 2 : ℝ) * zM_prevErr a (M + 1) ≤ d - c := by
    change (1 / 2 : ℝ) * convErr a M ≤ (x₀ + convErr a M) - (x₀ - convErr a M)
    linarith
  have hhigh : d - c ≤ 1 / 2 := by
    have h1 : r₁ ≤ 1 / 4 := min_le_right _ _
    dsimp [c, d]; linarith
  have hSpos : 0 < volume S := zM_arc_diff_tail_pos ha (Nat.succ_pos M) hlow hhigh
  refine lt_of_lt_of_le hSpos (measure_mono fun z hzS => ?_)
  obtain ⟨⟨t, ⟨ht1, ht2⟩, rfl⟩, hnot⟩ := hzS
  have htabs : |t - x₀| < convErr a M := abs_lt.mpr ⟨by dsimp [c] at ht1; linarith,
    by dsimp [d] at ht2; linarith⟩
  have hdist : dist (t : UnitAddCircle) (x₀ : UnitAddCircle) < min ε δ :=
    lt_of_le_of_lt (zM_dist_coe_le t x₀)
      (htabs.trans (lt_of_lt_of_le hβM_lt (min_le_left _ _)))
  have htU : (t : UnitAddCircle) ∈ U :=
    hballU (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_right _ _)))
  have htB : (t : UnitAddCircle) ∈ Metric.ball (x₀ : UnitAddCircle) ε :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _))
  refine ⟨hinc _ htU fun m hmK => ?_, htB⟩
  by_cases hmM : m ≤ M
  · exact zM_trimThick_ball_subset ha m (htail m hmK)
      (htabs.le.trans (zM_convErr_anti ha hmM))
  · by_contra hH
    exact hnot (mem_iUnion.mpr ⟨m - (M + 1), by rwa [Nat.add_sub_cancel' (by omega)]⟩)

private theorem zM_not_thickSet_of_small_gap {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ}
    (hk : 1 ≤ k) {v : ℝ} {r₁ : ℕ} (hr₁ : r₁ < convDen a k)
    (hv : if k % 2 = 1 then v ∈ Ioo (0 : ℝ) (zM_lo a k) else v ∈ Ioo (-zM_lo a k) 0) :
    (((v + (r₁ : ℝ) * rapidAngle a : ℝ) : UnitAddCircle)) ∈ holeSet a k := by
  intro hF
  obtain ⟨r₂, hr₂R, _, ⟨w, hwB, rfl⟩, heq⟩ := mem_iUnion₂.mp hF
  have hr₂ : r₂ < convDen a k := Finset.mem_range.mp hr₂R
  obtain ⟨m, hm⟩ := (zM_coe_eq_iff _ _).mp heq
  obtain ⟨hlo, hlohi, hhi, -, -⟩ := zM_lo_hi_spec ha k
  have hprev1 : zM_prevErr a k < 1 := (zM_prevErr_le_one_sixteenth ha hk).trans (by norm_num)
  rw [zM_baseThick_eq] at hwB
  have hvw : 0 < |v - w| ∧ |v - w| < zM_prevErr a k := by
    by_cases hodd : k % 2 = 1
    · simp only [if_pos hodd, mem_Ioo, mem_Icc] at hv hwB
      rw [abs_of_neg (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · simp only [if_neg hodd, mem_Ioo, mem_Icc] at hv hwB
      rw [abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith⟩
  by_cases hrr : r₂ = r₁
  · subst hrr
    have hmeq : |(m : ℝ)| = |v - w| := by
      have h1 : (m : ℝ) = w - v := by linarith
      rw [h1, abs_sub_comm]
    have hm0 : m ≠ 0 := fun h => by rw [h, Int.cast_zero, abs_zero] at hmeq; linarith [hvw.1]
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    linarith [hvw.2]
  · let dz : ℤ := (r₂ : ℤ) - (r₁ : ℤ)
    have hdz0 : dz ≠ 0 := by dsimp [dz]; omega
    have hdzlt : dz.natAbs < convDen a k := by dsimp [dz]; omega
    have hge : zM_prevErr a k ≤ |(dz : ℝ) * rapidAngle a - (m : ℝ)| :=
      zM_best_approx ha hk hdz0 hdzlt
    have hid : (dz : ℝ) * rapidAngle a - (m : ℝ) = v - w := by dsimp [dz]; push_cast; linarith
    rw [hid] at hge
    linarith [hvw.2]

private theorem zM_zero_mem_holeSet {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ} (hk : 1 ≤ k) :
    (0 : UnitAddCircle) ∈ holeSet a k := by
  intro hF
  obtain ⟨r, hrR, _, ⟨w, hwB, rfl⟩, heq⟩ := mem_iUnion₂.mp hF
  have hr : r < convDen a k := Finset.mem_range.mp hrR
  obtain ⟨m, hm⟩ := (zM_coe_eq_iff _ (0 : ℝ)).mp heq
  obtain ⟨hlo, hlohi, hhi, -, -⟩ := zM_lo_hi_spec ha k
  have hprev1 : zM_prevErr a k < 1 := (zM_prevErr_le_one_sixteenth ha hk).trans (by norm_num)
  rw [zM_baseThick_eq] at hwB
  have hwabs : 0 < |w| ∧ |w| < zM_prevErr a k := by
    by_cases hodd : k % 2 = 1
    · simp only [if_pos hodd, mem_Icc] at hwB
      rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
    · simp only [if_neg hodd, mem_Icc] at hwB
      rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
  by_cases hr0 : r = 0
  · subst hr0
    have hmw : (m : ℝ) = w := by simp at hm; linarith
    have hm0 : m ≠ 0 := fun h => by
      rw [h, Int.cast_zero] at hmw; rw [← hmw, abs_zero] at hwabs; linarith
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    rw [hmw] at hm1; linarith
  · let dz : ℤ := (r : ℤ)
    have hdz0 : dz ≠ 0 := by dsimp [dz]; omega
    have hdzlt : dz.natAbs < convDen a k := by dsimp [dz]; omega
    have hge : zM_prevErr a k ≤ |(dz : ℝ) * rapidAngle a - (m : ℝ)| :=
      zM_best_approx ha hk hdz0 hdzlt
    have hid : (dz : ℝ) * rapidAngle a - (m : ℝ) = -w := by
      rw [sub_zero] at hm; change (r : ℝ) * rapidAngle a - (m : ℝ) = -w; linarith
    rw [hid, abs_neg] at hge; linarith

private theorem zM_signed_convErr (a : ℕ → ℕ) (n : ℕ) :
    (convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ) =
      if n % 2 = 1 then -convErr a n else convErr a n := by
  by_cases hodd : n % 2 = 1
  · have ho : Odd n := Nat.odd_iff.mpr hodd
    have h1 : convErr a n = (-1 : ℝ) ^ n *
        ((convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ)) := rfl
    rw [if_pos hodd]; rw [ho.neg_one_pow] at h1; linarith
  · have he : Even n := Nat.even_iff.mpr (by omega)
    have h1 : convErr a n = (-1 : ℝ) ^ n *
        ((convDen a n : ℝ) * rapidAngle a - (convNum a n : ℝ)) := rfl
    rw [if_neg hodd]; rw [he.neg_one_pow, one_mul] at h1; exact h1.symm

private theorem zM_coe_add_nsmul (t α : ℝ) (i : ℕ) :
    (t : UnitAddCircle) + i • (α : UnitAddCircle) = (((t + (i : ℝ) * α : ℝ) : UnitAddCircle)) := by
  simp [QuotientAddGroup.mk_add]

private theorem zM_coe_sub_nsmul (t α : ℝ) (i : ℕ) :
    (t : UnitAddCircle) - i • (α : UnitAddCircle) = (((t - (i : ℝ) * α : ℝ) : UnitAddCircle)) := by
  simp [QuotientAddGroup.mk_sub]

private theorem zM_forward_thick_step {a : ℕ → ℕ} (ha : IsRapidQuotients a) {m : ℕ}
    (hm : 2 ≤ m) {x : UnitAddCircle} {i : ℕ} (hi : i ≤ 4 ^ m * convDen a (m - 1))
    (hxm1 : x ∈ thickSet a (m - 1)) :
    (x ∈ thickSet a m → x + i • (rapidAngle a : UnitAddCircle) ∈ thickSet a m) ∧
      (x ∈ zM_trimThick a m → x + i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a m) := by
  have hm1 : 1 ≤ m - 1 := by omega
  have hqm1_pos : 1 ≤ convDen a (m - 1) := zM_convDen_pos ha (m - 1)
  have hi_lt_qm : i < convDen a m := by
    have h4 : 4 ^ m < a (m - 1) := by
      have h1 := zM_four_add_lt_a ha (m - 1)
      have he : m - 1 + 1 = m := by omega
      rw [he] at h1; omega
    have hmul : 4 ^ m * convDen a (m - 1) < a (m - 1) * convDen a (m - 1) :=
      Nat.mul_lt_mul_of_pos_right h4 (by omega)
    have hst : a (m - 1) * convDen a (m - 1) ≤ convDen a m := by
      have h2 := zM_convDen_step_ge a (m - 1)
      have he : m - 1 + 1 = m := by omega
      rwa [he] at h2
    omega
  have hβm := zM_convErr_pos ha m
  have hβm1 := zM_convErr_pos ha (m - 1)
  have hβmp1 := zM_convErr_pos ha (m + 1)
  have hbad_contradiction : ∀ (r : ℕ) (u : ℝ), r < convDen a m → convDen a m ≤ r + i →
      (if m % 2 = 1 then u ∈ Ico (zM_lo a m) (zM_lo a m + 2 * convErr a m)
        else u ∈ Ioc (-(zM_lo a m + 2 * convErr a m)) (-zM_lo a m)) →
      (((u + (r : ℝ) * rapidAngle a : ℝ) : UnitAddCircle)) = x → False := by
    intro r u hr hge hu hx
    let s : ℕ := convDen a m - r
    have hs1 : 1 ≤ s := by omega
    have hsi : s ≤ 4 ^ m * convDen a (m - 1) := by omega
    let d : ℕ := s / convDen a (m - 1)
    let t : ℕ := s % convDen a (m - 1)
    have hsdiv : s = d * convDen a (m - 1) + t := by
      rw [mul_comm]; exact (Nat.div_add_mod s (convDen a (m - 1))).symm
    have ht_lt : t < convDen a (m - 1) := Nat.mod_lt s (by omega)
    let c : ℕ := if t = 0 then d else d + 1
    let r₁ : ℕ := if t = 0 then 0 else convDen a (m - 1) - t
    have hr₁_lt : r₁ < convDen a (m - 1) := by
      dsimp [r₁]; split_ifs with ht0 <;> omega
    have hc_bounds : 1 ≤ c ∧ c ≤ 4 ^ m + 1 := by
      dsimp [c]; split_ifs with ht0
      · have hd1 : 1 ≤ d := by
          by_contra h0; have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
          have hs0 : s = 0 := by rw [hsdiv, hd0, ht0, zero_mul, add_zero]
          omega
        have hdle : d ≤ 4 ^ m := by
          by_contra hgt
          have h1 : (4 ^ m + 1) * convDen a (m - 1) ≤ d * convDen a (m - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith
        exact ⟨hd1, by omega⟩
      · have hdle : d ≤ 4 ^ m := by
          by_contra hgt
          have h1 : (4 ^ m + 1) * convDen a (m - 1) ≤ d * convDen a (m - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have hdlt : d < 4 ^ m := lt_of_le_of_ne hdle fun he => by
          have hsgt : 4 ^ m * convDen a (m - 1) < s := by rw [hsdiv, he]; omega
          omega
        exact ⟨Nat.succ_pos d, Nat.succ_le_of_lt (Nat.lt_succ_of_lt hdlt)⟩
    have hr_rel : (r : ℝ) =
        (convDen a m : ℝ) - (c : ℝ) * (convDen a (m - 1) : ℝ) + (r₁ : ℝ) := by
      have hsr : (s : ℝ) = (convDen a m : ℝ) - (r : ℝ) := Nat.cast_sub hr.le
      dsimp [c, r₁]; split_ifs with ht0
      · have h1 : (s : ℝ) = (d : ℝ) * (convDen a (m - 1) : ℝ) := by
          rw [hsdiv, ht0, add_zero]; push_cast; rfl
        push_cast; linarith
      · have h1 : (s : ℝ) = (d : ℝ) * (convDen a (m - 1) : ℝ) + (t : ℝ) := by
          rw [hsdiv]; push_cast; rfl
        have h2 : ((convDen a (m - 1) - t : ℕ) : ℝ) = (convDen a (m - 1) : ℝ) - (t : ℝ) :=
          Nat.cast_sub ht_lt.le
        rw [h2]; push_cast; linarith
    have hlom_ub : zM_lo a m + convErr a m < convErr a (m - 1) := by
      have hst := zM_convErr_step a m
      have ha4 : (4 : ℝ) ^ (m + 1) + 4 < (a m : ℝ) := by exact_mod_cast zM_four_add_lt_a ha m
      have hmul : ((4 : ℝ) ^ (m + 1) + 4) * convErr a m < (a m : ℝ) * convErr a m :=
        mul_lt_mul_of_pos_right ha4 hβm
      have hprev_eq : zM_prevErr a m = convErr a (m - 1) := by
        cases m with | zero => omega | succ n => rfl
      rw [hprev_eq] at hst
      dsimp [zM_lo]; push_cast; linarith
    have hlom_gt : convErr a m < zM_lo a m := by
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      dsimp [zM_lo]; push_cast; nlinarith
    have hlom1 : ((4 : ℝ) ^ m + 1) * convErr a (m - 1) < zM_lo a (m - 1) := by
      have he : m - 1 + 1 = m := by omega
      dsimp [zM_lo]; rw [he]; push_cast; linarith
    have hcr1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_bounds.1
    have hcr2 : (c : ℝ) ≤ (4 : ℝ) ^ m + 1 := by exact_mod_cast hc_bounds.2
    have hsm := zM_signed_convErr a m
    have hsm1 := zM_signed_convErr a (m - 1)
    by_cases hodd : m % 2 = 1
    · have hevm1 : ¬ ((m - 1) % 2 = 1) := by omega
      rw [if_pos hodd] at hsm hu
      rw [if_neg hevm1] at hsm1
      let v : ℝ := u - convErr a m - (c : ℝ) * convErr a (m - 1)
      have hxeq : (((v + (r₁ : ℝ) * rapidAngle a : ℝ) : UnitAddCircle)) = x := by
        rw [← hx]
        refine (zM_coe_eq_iff _ _).mpr
          ⟨-((convNum a m : ℤ) - (c : ℤ) * (convNum a (m - 1) : ℤ)), ?_⟩
        have hcm : (c : ℝ) * ((convDen a (m - 1) : ℝ) * rapidAngle a - (convNum a (m - 1) : ℝ)) =
            (c : ℝ) * convErr a (m - 1) := by rw [hsm1]
        dsimp [v]; rw [hr_rel]; push_cast; linarith
      have hv1 : -zM_lo a (m - 1) < v := by
        have hcm : (c : ℝ) * convErr a (m - 1) ≤ ((4 : ℝ) ^ m + 1) * convErr a (m - 1) :=
          mul_le_mul_of_nonneg_right hcr2 hβm1.le
        dsimp [v]; linarith [hu.1]
      have hv2 : v < 0 := by
        have hcm : convErr a (m - 1) ≤ (c : ℝ) * convErr a (m - 1) :=
          le_mul_of_one_le_left hβm1.le hcr1
        dsimp [v]; linarith [hu.2]
      have hH := zM_not_thickSet_of_small_gap ha hm1 hr₁_lt (by rw [if_neg hevm1]; exact ⟨hv1, hv2⟩)
      rw [hxeq] at hH; exact hH hxm1
    · have hoddm1 : (m - 1) % 2 = 1 := by omega
      rw [if_neg hodd] at hsm hu
      rw [if_pos hoddm1] at hsm1
      let v : ℝ := u + convErr a m + (c : ℝ) * convErr a (m - 1)
      have hxeq : (((v + (r₁ : ℝ) * rapidAngle a : ℝ) : UnitAddCircle)) = x := by
        rw [← hx]
        refine (zM_coe_eq_iff _ _).mpr
          ⟨-((convNum a m : ℤ) - (c : ℤ) * (convNum a (m - 1) : ℤ)), ?_⟩
        have hcm : (c : ℝ) * ((convDen a (m - 1) : ℝ) * rapidAngle a - (convNum a (m - 1) : ℝ)) =
            -(c : ℝ) * convErr a (m - 1) := by rw [hsm1]; ring
        dsimp [v]; rw [hr_rel]; push_cast; linarith
      have hv1 : 0 < v := by
        have hcm : convErr a (m - 1) ≤ (c : ℝ) * convErr a (m - 1) :=
          le_mul_of_one_le_left hβm1.le hcr1
        dsimp [v]; linarith [hu.1]
      have hv2 : v < zM_lo a (m - 1) := by
        have hcm : (c : ℝ) * convErr a (m - 1) ≤ ((4 : ℝ) ^ m + 1) * convErr a (m - 1) :=
          mul_le_mul_of_nonneg_right hcr2 hβm1.le
        dsimp [v]; linarith [hu.2]
      have hH := zM_not_thickSet_of_small_gap ha hm1 hr₁_lt
        (by rw [if_pos hoddm1]; exact ⟨hv1, hv2⟩)
      rw [hxeq] at hH; exact hH hxm1
  have hsm := zM_signed_convErr a m
  constructor
  · intro hxm
    obtain ⟨r, hrR, _, ⟨u, huB, rfl⟩, hx⟩ := mem_iUnion₂.mp hxm
    have hr : r < convDen a m := Finset.mem_range.mp hrR
    rw [← hx, zM_coe_add_nsmul]
    by_cases hlt : r + i < convDen a m
    · refine mem_iUnion₂.mpr ⟨r + i, Finset.mem_range.mpr hlt,
        u + ((r + i : ℕ) : ℝ) * rapidAngle a, ⟨u, huB, rfl⟩, ?_⟩
      congr 1; push_cast; ring
    · have hge : convDen a m ≤ r + i := not_lt.mp hlt
      let r' : ℕ := r + i - convDen a m
      have hr' : r' < convDen a m := by omega
      have hrr : (r : ℝ) + (i : ℝ) = (r' : ℝ) + (convDen a m : ℝ) := by
        have h1 : (r' : ℝ) = ((r + i : ℕ) : ℝ) - (convDen a m : ℝ) := Nat.cast_sub hge
        rw [h1]; push_cast; ring
      let u' : ℝ := if m % 2 = 1 then u - convErr a m else u + convErr a m
      refine mem_iUnion₂.mpr ⟨r', Finset.mem_range.mpr hr',
        u' + (r' : ℝ) * rapidAngle a, ⟨u', ?_, rfl⟩, ?_⟩
      · rw [zM_baseThick_eq] at huB ⊢
        by_cases hodd : m % 2 = 1
        · simp only [u', if_pos hodd, mem_Icc] at huB ⊢
          refine ⟨?_, by linarith⟩
          by_contra hlow
          exact hbad_contradiction r u hr hge
            (by rw [if_pos hodd]; exact ⟨huB.1, by linarith⟩) hx
        · simp only [u', if_neg hodd, mem_Icc] at huB ⊢
          refine ⟨by linarith, ?_⟩
          by_contra hhigh
          exact hbad_contradiction r u hr hge
            (by rw [if_neg hodd]; exact ⟨by linarith, huB.2⟩) hx
      · refine (zM_coe_eq_iff _ _).mpr ⟨-(convNum a m : ℤ), ?_⟩
        by_cases hodd : m % 2 = 1
        · simp only [u', if_pos hodd] at hsm ⊢
          have h1 : u + (r : ℝ) * rapidAngle a + (i : ℝ) * rapidAngle a =
              u + ((r : ℝ) + (i : ℝ)) * rapidAngle a := by ring
          rw [h1, hrr]; push_cast; linarith
        · simp only [u', if_neg hodd] at hsm ⊢
          have h1 : u + (r : ℝ) * rapidAngle a + (i : ℝ) * rapidAngle a =
              u + ((r : ℝ) + (i : ℝ)) * rapidAngle a := by ring
          rw [h1, hrr]; push_cast; linarith
  · intro hxm
    obtain ⟨r, hrR, _, ⟨u, huB, rfl⟩, hx⟩ := mem_iUnion₂.mp hxm
    have hr : r < convDen a m := Finset.mem_range.mp hrR
    rw [← hx, zM_coe_add_nsmul]
    by_cases hlt : r + i < convDen a m
    · refine mem_iUnion₂.mpr ⟨r + i, Finset.mem_range.mpr hlt,
        u + ((r + i : ℕ) : ℝ) * rapidAngle a, ⟨u, huB, rfl⟩, ?_⟩
      congr 1; push_cast; ring
    · have hge : convDen a m ≤ r + i := not_lt.mp hlt
      let r' : ℕ := r + i - convDen a m
      have hr' : r' < convDen a m := by omega
      have hrr : (r : ℝ) + (i : ℝ) = (r' : ℝ) + (convDen a m : ℝ) := by
        have h1 : (r' : ℝ) = ((r + i : ℕ) : ℝ) - (convDen a m : ℝ) := Nat.cast_sub hge
        rw [h1]; push_cast; ring
      let u' : ℝ := if m % 2 = 1 then u - convErr a m else u + convErr a m
      refine mem_iUnion₂.mpr ⟨r', Finset.mem_range.mpr hr',
        u' + (r' : ℝ) * rapidAngle a, ⟨u', ?_, rfl⟩, ?_⟩
      · dsimp [zM_trimBase] at huB ⊢
        by_cases hodd : m % 2 = 1
        · simp only [u', if_pos hodd, mem_Icc] at huB ⊢
          refine ⟨?_, by linarith⟩
          by_contra hlow
          exact hbad_contradiction r u hr hge
            (by rw [if_pos hodd]; exact ⟨by linarith, by linarith⟩) hx
        · simp only [u', if_neg hodd, mem_Icc] at huB ⊢
          refine ⟨by linarith, ?_⟩
          by_contra hhigh
          exact hbad_contradiction r u hr hge
            (by rw [if_neg hodd]; exact ⟨by linarith, by linarith⟩) hx
      · refine (zM_coe_eq_iff _ _).mpr ⟨-(convNum a m : ℤ), ?_⟩
        by_cases hodd : m % 2 = 1
        · simp only [u', if_pos hodd] at hsm ⊢
          have h1 : u + (r : ℝ) * rapidAngle a + (i : ℝ) * rapidAngle a =
              u + ((r : ℝ) + (i : ℝ)) * rapidAngle a := by ring
          rw [h1, hrr]; push_cast; linarith
        · simp only [u', if_neg hodd] at hsm ⊢
          have h1 : u + (r : ℝ) * rapidAngle a + (i : ℝ) * rapidAngle a =
              u + ((r : ℝ) + (i : ℝ)) * rapidAngle a := by ring
          rw [h1, hrr]; push_cast; linarith

private theorem zM_forward_predecessor {a : ℕ → ℕ} (ha : IsRapidQuotients a) {m : ℕ}
    (hm : 2 ≤ m) {x : UnitAddCircle} {i : ℕ} (hi : i ≤ 4 ^ m * convDen a (m - 1))
    (hhit : x + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m) :
    x ∈ holeSet a m ∨ x ∈ holeSet a (m - 1) := by
  by_contra hnor
  have h1 : x ∈ thickSet a m := not_not.mp (not_or.mp hnor).1
  have h2 : x ∈ thickSet a (m - 1) := not_not.mp (not_or.mp hnor).2
  exact hhit ((zM_forward_thick_step ha hm hi h2).1 h1)

private theorem zM_backward_thick_step {a : ℕ → ℕ} (ha : IsRapidQuotients a) {m : ℕ}
    (hm : 2 ≤ m) {y : UnitAddCircle} {i : ℕ} (hi : i < convDen a (m - 1))
    (hym1 : y ∈ thickSet a (m - 1)) :
    (y ∈ thickSet a m → y - i • (rapidAngle a : UnitAddCircle) ∈ thickSet a m) ∧
      (y ∈ zM_trimThick a m → y - i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a m) := by
  have hm1 : 1 ≤ m - 1 := by omega
  have hi_lt_qm : i < convDen a m :=
    lt_of_lt_of_le hi (zM_convDen_mono ha (by omega : m - 1 ≤ m))
  have hβm := zM_convErr_pos ha m
  have hprev_eq : zM_prevErr a m = convErr a (m - 1) := by
    cases m with | zero => omega | succ n => rfl
  have hbad : ∀ (r : ℕ) (u : ℝ), r < convDen a (m - 1) →
      (if m % 2 = 1 then u ∈ Ioc (0 : ℝ) (convErr a (m - 1) - convErr a m)
        else u ∈ Ico (-(convErr a (m - 1) - convErr a m)) 0) →
      (((u + (r : ℝ) * rapidAngle a : ℝ) : UnitAddCircle)) = y → False := by
    intro r u hr hu hy
    rw [← hy] at hym1
    obtain ⟨r₂, hr₂R, _, ⟨w, hwB, rfl⟩, heq⟩ := mem_iUnion₂.mp hym1
    have hr₂ : r₂ < convDen a (m - 1) := Finset.mem_range.mp hr₂R
    obtain ⟨mz, hmz⟩ := (zM_coe_eq_iff _ _).mp heq
    obtain ⟨hlo1, hlohi1, -, -, -⟩ := zM_lo_hi_spec ha (m - 1)
    have hprevm1_1 : zM_prevErr a (m - 1) < 1 :=
      (zM_prevErr_le_one_sixteenth ha hm1).trans (by norm_num)
    rw [zM_baseThick_eq] at hwB
    have huw : 0 < |u - w| ∧ |u - w| < zM_prevErr a (m - 1) := by
      by_cases hodd : m % 2 = 1
      · have hevm1 : ¬ ((m - 1) % 2 = 1) := by omega
        simp only [if_pos hodd, mem_Ioc] at hu
        simp only [if_neg hevm1, mem_Icc, zM_hi] at hwB
        rw [abs_of_pos (by linarith)]
        exact ⟨by linarith, by linarith⟩
      · have hoddm1 : (m - 1) % 2 = 1 := by omega
        simp only [if_neg hodd, mem_Ico] at hu
        simp only [if_pos hoddm1, mem_Icc, zM_hi] at hwB
        rw [abs_of_neg (by linarith)]
        exact ⟨by linarith, by linarith⟩
    by_cases hrr : r₂ = r
    · subst hrr
      have hmeq : |(mz : ℝ)| = |u - w| := by
        have h1 : (mz : ℝ) = w - u := by linarith
        rw [h1, abs_sub_comm]
      have hm0 : mz ≠ 0 := fun h => by
        rw [h, Int.cast_zero, abs_zero] at hmeq; linarith [huw.1]
      have hm1' : (1 : ℝ) ≤ |(mz : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      linarith [huw.2]
    · let dz : ℤ := (r₂ : ℤ) - (r : ℤ)
      have hdz0 : dz ≠ 0 := by dsimp [dz]; omega
      have hdzlt : dz.natAbs < convDen a (m - 1) := by dsimp [dz]; omega
      have hge : zM_prevErr a (m - 1) ≤ |(dz : ℝ) * rapidAngle a - (mz : ℝ)| :=
        zM_best_approx ha hm1 hdz0 hdzlt
      have hid : (dz : ℝ) * rapidAngle a - (mz : ℝ) = u - w := by dsimp [dz]; push_cast; linarith
      rw [hid] at hge; linarith [huw.2]
  have hsm := zM_signed_convErr a m
  obtain ⟨hlo_pos, hlohi, -, -, h2lt⟩ := zM_lo_hi_spec ha m
  constructor
  · intro hym
    obtain ⟨r, hrR, _, ⟨u, huB, rfl⟩, hy⟩ := mem_iUnion₂.mp hym
    have hr : r < convDen a m := Finset.mem_range.mp hrR
    rw [← hy, zM_coe_sub_nsmul]
    by_cases hge : i ≤ r
    · refine mem_iUnion₂.mpr ⟨r - i, Finset.mem_range.mpr (by omega),
        u + ((r - i : ℕ) : ℝ) * rapidAngle a, ⟨u, huB, rfl⟩, ?_⟩
      congr 1; rw [Nat.cast_sub hge]; ring
    · have hrlt : r < convDen a (m - 1) := by omega
      let r' : ℕ := r + convDen a m - i
      have hr' : r' < convDen a m := by omega
      have hrr : (r : ℝ) - (i : ℝ) = (r' : ℝ) - (convDen a m : ℝ) := by
        have h1 : (r' : ℝ) = ((r + convDen a m : ℕ) : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
        rw [h1]; push_cast; ring
      let u' : ℝ := if m % 2 = 1 then u + convErr a m else u - convErr a m
      refine mem_iUnion₂.mpr ⟨r', Finset.mem_range.mpr hr',
        u' + (r' : ℝ) * rapidAngle a, ⟨u', ?_, rfl⟩, ?_⟩
      · rw [zM_baseThick_eq] at huB ⊢
        by_cases hodd : m % 2 = 1
        · simp only [u', if_pos hodd, mem_Icc] at huB ⊢
          refine ⟨by linarith, ?_⟩
          by_contra hgt
          exact hbad r u hrlt
            (by rw [if_pos hodd]; exact ⟨by linarith, by dsimp [zM_hi] at huB; linarith⟩) hy
        · simp only [u', if_neg hodd, mem_Icc] at huB ⊢
          refine ⟨?_, by linarith⟩
          by_contra hlt
          exact hbad r u hrlt
            (by rw [if_neg hodd]; exact ⟨by dsimp [zM_hi] at huB; linarith, by linarith⟩) hy
      · refine (zM_coe_eq_iff _ _).mpr ⟨(convNum a m : ℤ), ?_⟩
        have h1 : u + (r : ℝ) * rapidAngle a - (i : ℝ) * rapidAngle a =
            u + ((r : ℝ) - (i : ℝ)) * rapidAngle a := by ring
        rw [h1, hrr]
        by_cases hodd : m % 2 = 1 <;> simp only [u', hodd, ↓reduceIte] at hsm ⊢ <;>
          (push_cast; linarith)
  · intro hym
    obtain ⟨r, hrR, _, ⟨u, huB, rfl⟩, hy⟩ := mem_iUnion₂.mp hym
    have hr : r < convDen a m := Finset.mem_range.mp hrR
    rw [← hy, zM_coe_sub_nsmul]
    by_cases hge : i ≤ r
    · refine mem_iUnion₂.mpr ⟨r - i, Finset.mem_range.mpr (by omega),
        u + ((r - i : ℕ) : ℝ) * rapidAngle a, ⟨u, huB, rfl⟩, ?_⟩
      congr 1; rw [Nat.cast_sub hge]; ring
    · have hrlt : r < convDen a (m - 1) := by omega
      let r' : ℕ := r + convDen a m - i
      have hr' : r' < convDen a m := by omega
      have hrr : (r : ℝ) - (i : ℝ) = (r' : ℝ) - (convDen a m : ℝ) := by
        have h1 : (r' : ℝ) = ((r + convDen a m : ℕ) : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
        rw [h1]; push_cast; ring
      let u' : ℝ := if m % 2 = 1 then u + convErr a m else u - convErr a m
      refine mem_iUnion₂.mpr ⟨r', Finset.mem_range.mpr hr',
        u' + (r' : ℝ) * rapidAngle a, ⟨u', ?_, rfl⟩, ?_⟩
      · dsimp [zM_trimBase] at huB ⊢
        by_cases hodd : m % 2 = 1
        · simp only [u', if_pos hodd, mem_Icc] at huB ⊢
          refine ⟨by linarith, ?_⟩
          by_contra hgt
          exact hbad r u hrlt
            (by rw [if_pos hodd]; exact ⟨by linarith, by dsimp [zM_hi] at huB; linarith⟩) hy
        · simp only [u', if_neg hodd, mem_Icc] at huB ⊢
          refine ⟨?_, by linarith⟩
          by_contra hlt
          exact hbad r u hrlt
            (by rw [if_neg hodd]; exact ⟨by dsimp [zM_hi] at huB; linarith, by linarith⟩) hy
      · refine (zM_coe_eq_iff _ _).mpr ⟨(convNum a m : ℤ), ?_⟩
        have h1 : u + (r : ℝ) * rapidAngle a - (i : ℝ) * rapidAngle a =
            u + ((r : ℝ) - (i : ℝ)) * rapidAngle a := by ring
        rw [h1, hrr]
        by_cases hodd : m % 2 = 1 <;> simp only [u', hodd, ↓reduceIte] at hsm ⊢ <;>
          (push_cast; linarith)

private theorem zM_backward_predecessor {a : ℕ → ℕ} (ha : IsRapidQuotients a) {m : ℕ}
    (hm : 2 ≤ m) {y : UnitAddCircle} {i : ℕ} (hi : i < convDen a (m - 1))
    (hhit : y - i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m) :
    y ∈ holeSet a m ∨ y ∈ holeSet a (m - 1) := by
  by_contra hnor
  have h1 : y ∈ thickSet a m := not_not.mp (not_or.mp hnor).1
  have h2 : y ∈ thickSet a (m - 1) := not_not.mp (not_or.mp hnor).2
  exact hhit ((zM_backward_thick_step ha hm hi h2).1 h1)

private theorem zM_orbit_hit_singleton_le_one {α : ℝ} (hα : Irrational α)
    (w z : UnitAddCircle) (q : ℕ) :
    (∑ i ∈ Finset.range q, ({z} : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
      (w + i • (α : UnitAddCircle))) ≤ 1 := by
  let P : ℕ → Prop := fun i => w + i • (α : UnitAddCircle) = z
  let d : DecidablePred P := Classical.decPred P
  let F : Finset ℕ := @Finset.filter ℕ P d (Finset.range q)
  have hsum : (∑ i ∈ Finset.range q, ({z} : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
      (w + i • (α : UnitAddCircle))) = (F.card : ℝ) := by
    rw [← zM_finset_indicator_one_eq_card (Finset.range q) P d]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : P i <;> simp [P, h]
  rw [hsum]
  have hle : F.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    have h1 : w + i • (α : UnitAddCircle) = z := ((@Finset.mem_filter ℕ P d _ i).mp hi).2
    have h2 : w + j • (α : UnitAddCircle) = z := ((@Finset.mem_filter ℕ P d _ j).mp hj).2
    by_contra hne
    have hsub : (((i : ℝ) * α : ℝ) : UnitAddCircle) = (((j : ℝ) * α : ℝ) : UnitAddCircle) := by
      have heq : i • (α : UnitAddCircle) = j • (α : UnitAddCircle) :=
        add_left_cancel (h1.trans h2.symm)
      simpa using heq
    obtain ⟨m, hm⟩ := (zM_coe_eq_iff _ _).mp hsub
    have hd0 : (i : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hqr : (((i : ℚ) - (j : ℚ) : ℚ) : ℝ) = (i : ℝ) - (j : ℝ) := by push_cast; rfl
    exact hα ⟨(m : ℚ) / ((i : ℚ) - (j : ℚ)), by
      rw [Rat.cast_div, Rat.cast_intCast, hqr, div_eq_iff hd0]; linarith⟩
  exact_mod_cast hle

private theorem zM_sum_convDen_le {a : ℕ → ℕ} (ha : IsRapidQuotients a) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, convDen a m) ≤ 2 * convDen a n := by
  induction n with
  | zero => simp
  | succ j ih =>
    have hdisj : Disjoint (Finset.Icc 1 j) {j + 1} := by simp
    have hunion : Finset.Icc 1 j ∪ {j + 1} = Finset.Icc 1 (j + 1) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
    have hstep : 16 * convDen a j ≤ convDen a (j + 1) :=
      (Nat.mul_le_mul_right _ (zM_a_ge_16 ha j)).trans (zM_convDen_step_ge a j)
    omega

private theorem zM_prefix_bool_equidist {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ}
    (hk : 1 ≤ k) (Φ : (ℕ → Prop) → Prop)
    (hcongr : ∀ p₁ p₂ : ℕ → Prop, (∀ m ∈ Finset.Ico 1 k, p₁ m ↔ p₂ m) → (Φ p₁ ↔ Φ p₂)) :
    let E : Set UnitAddCircle := {z | Φ (fun m => z ∈ holeSet a m)}
    ∃ U : Set UnitAddCircle, IsOpen U ∧ U ⊆ E ∧
      MeasurableSet E ∧
      volume U = volume E ∧
      (∀ w : UnitAddCircle,
        |(∑ i ∈ Finset.range (convDen a k),
            U.indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))) -
          (convDen a k : ℝ) * (volume E).toReal| ≤ 30 * (convDen a (k - 1) : ℝ)) ∧
      (∀ w : UnitAddCircle,
        |(∑ i ∈ Finset.range (convDen a k),
            E.indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))) -
          (convDen a k : ℝ) * (volume E).toReal| ≤ 36 * (convDen a (k - 1) : ℝ)) := by
  intro E
  let endPair : ℕ → ℕ → Finset ℝ := fun m r =>
    let p : ℝ × ℝ := if m % 2 = 1 then (zM_lo a m, zM_hi a m) else (-zM_hi a m, -zM_lo a m)
    {Int.fract (p.1 + (r : ℝ) * rapidAngle a), Int.fract (p.2 + (r : ℝ) * rapidAngle a)}
  let cuts : Finset ℝ := ({0, 1} : Finset ℝ) ∪
    (Finset.Ico 1 k).biUnion (fun m => (Finset.range (convDen a m)).biUnion (endPair m))
  have hcuts_card : cuts.card ≤ 6 * convDen a (k - 1) := by
    have hsum : ((Finset.Ico 1 k).biUnion
        (fun m => (Finset.range (convDen a m)).biUnion (endPair m))).card ≤
        4 * convDen a (k - 1) := by
      calc ((Finset.Ico 1 k).biUnion
              (fun m => (Finset.range (convDen a m)).biUnion (endPair m))).card
          ≤ ∑ m ∈ Finset.Ico 1 k, ((Finset.range (convDen a m)).biUnion (endPair m)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ m ∈ Finset.Ico 1 k, ∑ _r ∈ Finset.range (convDen a m), 2 :=
            Finset.sum_le_sum fun m _ => Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun r _ => Finset.card_le_two)
        _ = 2 * ∑ m ∈ Finset.Icc 1 (k - 1), convDen a m := by
            have he : Finset.Ico 1 k = Finset.Icc 1 (k - 1) := by
              ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
            rw [he, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp [mul_comm]
        _ ≤ 2 * (2 * convDen a (k - 1)) := Nat.mul_le_mul_left 2 (zM_sum_convDen_le ha (k - 1))
        _ = 4 * convDen a (k - 1) := by ring
    have htot : cuts.card ≤ 2 + 4 * convDen a (k - 1) :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_le_two hsum)
    have hq1 : 1 ≤ convDen a (k - 1) := zM_convDen_pos ha (k - 1)
    omega
  have hcuts_01 : ∀ u ∈ cuts, 0 ≤ u ∧ u ≤ 1 := by
    intro u hu
    rcases Finset.mem_union.mp hu with h01 | hrest
    · rcases Finset.mem_insert.mp h01 with rfl | h1
      · exact ⟨le_rfl, zero_le_one⟩
      · rw [Finset.mem_singleton.mp h1]; exact ⟨zero_le_one, le_rfl⟩
    · obtain ⟨m, -, hmr⟩ := Finset.mem_biUnion.mp hrest
      obtain ⟨r, -, hur⟩ := Finset.mem_biUnion.mp hmr
      rcases Finset.mem_insert.mp hur with rfl | h2
      · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · rw [Finset.mem_singleton.mp h2]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let s : List ℝ := cuts.sort (· ≤ ·)
  have hs_sort : s.Pairwise (· < ·) :=
    ((cuts.pairwise_sort (· ≤ ·)).sortedLE.sortedLT_of_nodup (cuts.sort_nodup (· ≤ ·))).pairwise
  have hs_len : s.length = cuts.card := Finset.length_sort (· ≤ ·)
  let cells : List (ℝ × ℝ) := (List.finRange (s.length - 1)).map fun i =>
    (s.get ⟨i.1, by omega⟩, s.get ⟨i.1 + 1, by omega⟩)
  have hcells_b : ∀ c ∈ cells, 0 ≤ c.1 ∧ c.1 < c.2 ∧ c.2 ≤ 1 := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    have h1 := hcuts_01 _ ((cuts.mem_sort (· ≤ ·)).mp (List.get_mem s ⟨i.1, by omega⟩))
    have h2 := hcuts_01 _ ((cuts.mem_sort (· ≤ ·)).mp (List.get_mem s ⟨i.1 + 1, by omega⟩))
    have hlt := List.pairwise_iff_get.mp hs_sort ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
      (Nat.lt_succ_self _)
    exact ⟨h1.1, hlt, h2.2⟩
  have hcells_disj : cells.Pairwise (fun c₁ c₂ => Disjoint (Ico c₁.1 c₁.2) (Ico c₂.1 c₂.2)) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange _).pairwise_of_forall_ne fun i _ j _ hij => ?_
    have hmono := List.pairwise_iff_get.mp hs_sort
    have hmle : ∀ a' b' : Fin s.length, a' ≤ b' → s.get a' ≤ s.get b' := fun a' b' hab =>
      if h : a' = b' then h ▸ le_rfl else (hmono a' b' (lt_of_le_of_ne hab h)).le
    refine disjoint_left.mpr fun t ht1 ht2 => ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have hle := hmle ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      linarith [ht1.2, ht2.1]
    · have hle := hmle ⟨j.1 + 1, by omega⟩ ⟨i.1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      linarith [ht2.2, ht1.1]
  have hno_cut : ∀ c ∈ cells, ∀ u ∈ cuts, ¬ (c.1 < u ∧ u < c.2) := by
    intro c hc u hu ⟨h1, h2⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((cuts.mem_sort (· ≤ ·)).mpr hu)
    have hmono := List.pairwise_iff_get.mp hs_sort
    by_cases hji : j.1 ≤ i.1
    · rcases eq_or_lt_of_le hji with heq | hlt
      · have hj : j = ⟨i.1, by omega⟩ := Fin.ext heq
        rw [hj] at h1; exact lt_irrefl _ h1
      · exact not_lt_of_ge (hmono j ⟨i.1, by omega⟩ (Fin.mk_lt_mk.mpr hlt)).le h1
    · rcases eq_or_lt_of_le (show i.1 + 1 ≤ j.1 by omega) with heq | hlt
      · have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext heq.symm
        rw [hj] at h2; exact lt_irrefl _ h2
      · exact not_lt_of_ge (hmono ⟨i.1 + 1, by omega⟩ j (Fin.mk_lt_mk.mpr hlt)).le h2
  have hcell_const : ∀ c ∈ cells, ∀ m ∈ Finset.Ico 1 k, ∀ t₁ ∈ Ioo c.1 c.2, ∀ t₂ ∈ Ioo c.1 c.2,
      ((t₁ : UnitAddCircle) ∈ holeSet a m ↔ (t₂ : UnitAddCircle) ∈ holeSet a m) := by
    intro c hc m hm
    obtain ⟨hc0, -, hc1⟩ := hcells_b c hc
    let p : ℝ × ℝ := if m % 2 = 1 then (zM_lo a m, zM_hi a m) else (-zM_hi a m, -zM_lo a m)
    let Bm_o : Set ℝ := Ioo p.1 p.2
    let Fm_o : Set UnitAddCircle := ⋃ r ∈ Finset.range (convDen a m),
      (fun t : ℝ => (t : UnitAddCircle)) '' ((fun u : ℝ => u + (r : ℝ) * rapidAngle a) '' Bm_o)
    have ho1 : IsOpen ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' Fm_o) :=
      (isOpen_biUnion fun r _ =>
        zM_isOpenMap_coe _ (isOpenMap_add_right _ _ isOpen_Ioo)).preimage zM_continuous_coe
    have ho2 : IsOpen ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' holeSet a m) :=
      (zM_holeSet_isOpen a m).preimage zM_continuous_coe
    have hFm_sub : Fm_o ⊆ thickSet a m := by
      rintro _ hz
      obtain ⟨r, hrR, _, ⟨u, huo, rfl⟩, rfl⟩ := mem_iUnion₂.mp hz
      refine mem_iUnion₂.mpr ⟨r, hrR, u + (r : ℝ) * rapidAngle a, ⟨u, ?_, rfl⟩, rfl⟩
      rw [zM_baseThick_eq]
      by_cases hodd : m % 2 = 1 <;> simp only [Bm_o, p, hodd, ↓reduceIte] at huo ⊢ <;>
        exact Ioo_subset_Icc_self huo
    have hcov : Ioo c.1 c.2 ⊆
        ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' Fm_o) ∪
          ((fun t : ℝ => (t : UnitAddCircle)) ⁻¹' holeSet a m) := by
      intro t ht
      by_cases htF : (t : UnitAddCircle) ∈ thickSet a m
      · left
        obtain ⟨r, hrR, _, ⟨u, huB, rfl⟩, heq⟩ := mem_iUnion₂.mp htF
        have hnot_ep : ∀ ep : ℝ, ep = p.1 ∨ ep = p.2 → u ≠ ep := by
          intro ep hep hue
          have htf : Int.fract t = t :=
            Int.fract_eq_iff.mpr ⟨by linarith [ht.1], by linarith [ht.2], ⟨0, by simp⟩⟩
          obtain ⟨mz, hmz⟩ := (zM_coe_eq_iff _ _).mp heq
          have hfeq : Int.fract (ep + (r : ℝ) * rapidAngle a) = t := by
            rw [← hue, ← htf]
            exact Int.fract_eq_fract.mpr ⟨mz, hmz⟩
          have hmem_c : t ∈ cuts := by
            rw [← hfeq]
            refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨m, hm,
              Finset.mem_biUnion.mpr ⟨r, hrR, ?_⟩⟩))
            rcases hep with he | he <;> rw [he]
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact hno_cut c hc t hmem_c ht
        refine mem_iUnion₂.mpr ⟨r, hrR, u + (r : ℝ) * rapidAngle a, ⟨u, ?_, rfl⟩, heq⟩
        rw [zM_baseThick_eq] at huB
        have huB' : u ∈ Icc p.1 p.2 := by
          by_cases hodd : m % 2 = 1 <;> simp only [p, hodd, ↓reduceIte] at huB ⊢ <;> exact huB
        exact ⟨lt_of_le_of_ne huB'.1 (fun h => hnot_ep p.1 (Or.inl rfl) h.symm),
          lt_of_le_of_ne huB'.2 (fun h => hnot_ep p.2 (Or.inr rfl) h)⟩
      · exact Or.inr htF
    have hdisj : Disjoint (Ioo c.1 c.2 ∩ (fun t : ℝ => (t : UnitAddCircle)) ⁻¹' Fm_o)
        (Ioo c.1 c.2 ∩ (fun t : ℝ => (t : UnitAddCircle)) ⁻¹' holeSet a m) :=
      disjoint_left.mpr fun _ h1 h2 => h2.2 (hFm_sub h1.2)
    have hor : Ioo c.1 c.2 ⊆ (fun t : ℝ => (t : UnitAddCircle)) ⁻¹' Fm_o ∨
        Ioo c.1 c.2 ⊆ (fun t : ℝ => (t : UnitAddCircle)) ⁻¹' holeSet a m := by
      by_contra hnor
      obtain ⟨hn1, hn2⟩ := not_or.mp hnor
      obtain ⟨s₁, hs₁, hns₁⟩ := not_subset.mp hn2
      obtain ⟨s₂, hs₂, hns₂⟩ := not_subset.mp hn1
      obtain ⟨s₀, hs₀, hu1, hu2⟩ := isPreconnected_Ioo _ _ ho1 ho2 hcov
        ⟨s₁, hs₁, (hcov hs₁).resolve_right hns₁⟩ ⟨s₂, hs₂, (hcov hs₂).resolve_left hns₂⟩
      exact disjoint_left.mp hdisj ⟨hs₀, hu1⟩ ⟨hs₀, hu2⟩
    rcases hor with h1 | h2
    · intro t₁ ht₁ t₂ ht₂
      have hn1 : (t₁ : UnitAddCircle) ∉ holeSet a m := fun h => h (hFm_sub (h1 ht₁))
      have hn2 : (t₂ : UnitAddCircle) ∉ holeSet a m := fun h => h (hFm_sub (h1 ht₂))
      simp [hn1, hn2]
    · intro t₁ ht₁ t₂ ht₂
      have hp1 : (t₁ : UnitAddCircle) ∈ holeSet a m := h2 ht₁
      have hp2 : (t₂ : UnitAddCircle) ∈ holeSet a m := h2 ht₂
      simp [hp1, hp2]
  have hcover_noncut : ∀ t ∈ Ico (0 : ℝ) 1, t ∉ cuts → ∃ c ∈ cells, t ∈ Ioo c.1 c.2 := by
    intro t ⟨ht0, ht1⟩ htn
    have h0c : (0 : ℝ) ∈ cuts := Finset.mem_union.mpr (Or.inl (by simp))
    have h1c : (1 : ℝ) ∈ cuts := Finset.mem_union.mpr (Or.inl (by simp))
    obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp ((cuts.mem_sort (· ≤ ·)).mpr h0c)
    obtain ⟨j1, hj1⟩ := List.mem_iff_get.mp ((cuts.mem_sort (· ≤ ·)).mpr h1c)
    have hex : ∃ idx : ℕ, ∃ hi : idx < s.length, t < s.get ⟨idx, hi⟩ :=
      ⟨j1.1, j1.2, hj1 ▸ ht1⟩
    let idx : ℕ := zM_find hex
    obtain ⟨hi, hti⟩ := zM_find_spec hex
    have hidx1 : 1 ≤ idx := by
      by_contra h0
      have hi0 : idx = 0 := by omega
      have hfin : (⟨idx, hi⟩ : Fin s.length) = ⟨0, hi0 ▸ hi⟩ := Fin.ext hi0
      have hle : s.get ⟨0, hi0 ▸ hi⟩ ≤ s.get j0 := by
        rcases eq_or_lt_of_le (Nat.zero_le j0.1) with heq | hlt
        · exact (congrArg s.get (Fin.ext heq)).le
        · exact (List.pairwise_iff_get.mp hs_sort ⟨0, hi0 ▸ hi⟩ j0 (Fin.mk_lt_mk.mpr hlt)).le
      rw [hj0] at hle
      linarith [show t < s.get ⟨0, hi0 ▸ hi⟩ from hfin ▸ hti]
    have hprev_le : s.get ⟨idx - 1, by omega⟩ ≤ t := by
      by_contra hlt
      exact zM_find_min hex (by omega : idx - 1 < idx) ⟨by omega, not_le.mp hlt⟩
    have hprev_lt : s.get ⟨idx - 1, by omega⟩ < t := lt_of_le_of_ne hprev_le fun he =>
      htn (he ▸ (cuts.mem_sort (· ≤ ·)).mp (List.get_mem s ⟨idx - 1, by omega⟩))
    refine ⟨(s.get ⟨idx - 1, by omega⟩, s.get ⟨idx, hi⟩), ?_, hprev_lt, hti⟩
    refine List.mem_map.mpr ⟨⟨idx - 1, by omega⟩, List.mem_finRange _, ?_⟩
    have he : idx - 1 + 1 = idx := by omega
    simp [he]
  let decE : ∀ z : UnitAddCircle, Decidable (z ∈ E) := fun z => Classical.propDecidable _
  let D : List (ℝ × ℝ) := cells.filter
    (fun c => @decide ((((c.1 + c.2) / 2 : ℝ) : UnitAddCircle) ∈ E) (decE _))
  have hDlen : D.length ≤ 6 * convDen a (k - 1) := by
    have h1 : D.length ≤ cells.length := List.length_filter_le _ _
    have h2 : cells.length = s.length - 1 := by simp [cells]
    omega
  have hDb : ∀ c ∈ D, 0 ≤ c.1 ∧ c.1 < c.2 ∧ c.2 ≤ 1 :=
    fun c hc => hcells_b c (List.mem_of_mem_filter hc)
  have hDdisj : D.Pairwise (fun c₁ c₂ => Disjoint (Ico c₁.1 c₁.2) (Ico c₂.1 c₂.2)) :=
    hcells_disj.filter _
  let U : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' (⋃ c ∈ D, Ioo c.1 c.2)
  let V : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' (⋃ c ∈ D, Ico c.1 c.2)
  let Bset : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' (cuts : Set ℝ)
  have hUopen : IsOpen U := zM_isOpenMap_coe _ (isOpen_biUnion fun c _ => isOpen_Ioo)
  have hUE : U ⊆ E := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨c, hcD, htc⟩ := mem_iUnion₂.mp ht
    have hc : c ∈ cells := List.mem_of_mem_filter hcD
    have hmidE : (((c.1 + c.2) / 2 : ℝ) : UnitAddCircle) ∈ E :=
      @of_decide_eq_true _ (decE _) (List.mem_filter.mp hcD).2
    have hcb := hcells_b c hc
    have hmidI : (c.1 + c.2) / 2 ∈ Ioo c.1 c.2 := ⟨by linarith, by linarith⟩
    exact (hcongr _ _ fun m hm => hcell_const c hc m hm t htc _ hmidI).mpr hmidE
  have hE_sub_UB : E ⊆ U ∪ Bset := by
    intro z hzE
    have hcov01 := AddCircle.coe_image_Ico_eq (p := (1 : ℝ)) (a := (0 : ℝ))
    rw [zero_add] at hcov01
    obtain ⟨t, ht01, rfl⟩ := hcov01 ▸ mem_univ z
    by_cases htc : t ∈ cuts
    · exact Or.inr ⟨t, htc, rfl⟩
    · obtain ⟨c, hc, htcI⟩ := hcover_noncut t ht01 htc
      have hcb := hcells_b c hc
      have hmidI : (c.1 + c.2) / 2 ∈ Ioo c.1 c.2 := ⟨by linarith, by linarith⟩
      have hmidE : (((c.1 + c.2) / 2 : ℝ) : UnitAddCircle) ∈ E :=
        (hcongr _ _ fun m hm => hcell_const c hc m hm _ hmidI t htcI).mpr hzE
      have hcD : c ∈ D := List.mem_filter.mpr ⟨hc, @decide_eq_true _ (decE _) hmidE⟩
      exact Or.inl ⟨t, mem_iUnion₂.mpr ⟨c, hcD, htcI⟩, rfl⟩
  have hEmeas : MeasurableSet E := by
    have hEB : E = U ∪ (E ∩ Bset) :=
      Subset.antisymm (fun z hz => (hE_sub_UB hz).imp id (fun hb => ⟨hz, hb⟩))
        (union_subset hUE inter_subset_left)
    have hEfin : (E ∩ Bset).Finite :=
      ((cuts.finite_toSet.image (fun t : ℝ => (t : UnitAddCircle))).subset inter_subset_right)
    rw [hEB]
    exact hUopen.measurableSet.union hEfin.isClosed.measurableSet
  have hBnull : volume Bset = 0 := by
    have hBeq : Bset = ⋃ u ∈ cuts, ({(u : UnitAddCircle)} : Set UnitAddCircle) := by
      ext z; simp [Bset, eq_comm]
    rw [hBeq]
    exact (measure_biUnion_null_iff cuts.countable_toSet).mpr fun u _ => zM_volume_singleton _
  have hUV : U ⊆ V := image_mono (iUnion₂_mono fun c _ => Ioo_subset_Ico_self)
  let leftPts : Finset UnitAddCircle := D.toFinset.image (fun c : ℝ × ℝ => (c.1 : UnitAddCircle))
  have hVU_sub : V ⊆ U ∪ (leftPts : Set UnitAddCircle) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨c, hcD, htc⟩ := mem_iUnion₂.mp ht
    rcases eq_or_lt_of_le htc.1 with rfl | hlt
    · right
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨c, List.mem_toFinset.mpr hcD, rfl⟩)
    · exact Or.inl ⟨t, mem_iUnion₂.mpr ⟨c, hcD, hlt, htc.2⟩, rfl⟩
  have hLnull : volume (leftPts : Set UnitAddCircle) = 0 := by
    have he : (leftPts : Set UnitAddCircle) = ⋃ z ∈ leftPts, ({z} : Set UnitAddCircle) := by
      ext z; simp
    rw [he]
    exact (measure_biUnion_null_iff leftPts.countable_toSet).mpr fun z _ => zM_volume_singleton z
  have hvolUE : volume U = volume E := le_antisymm (measure_mono hUE)
    ((measure_mono hE_sub_UB).trans ((measure_union_le _ _).trans_eq (by rw [hBnull, add_zero])))
  have hvolUV : volume U = volume V := le_antisymm (measure_mono hUV)
    ((measure_mono hVU_sub).trans ((measure_union_le _ _).trans_eq (by rw [hLnull, add_zero])))
  obtain ⟨hVvol, hVcnt⟩ := zM_disjoint_Ico_volume_and_count (rapidAngle a) D hDb hDdisj
  have hsum_eq_vol : (D.map fun c => c.2 - c.1).sum = (volume E).toReal := by
    rw [← hVvol, ← hvolUV, hvolUE]
  have hqk1 : 1 ≤ convDen a k := zM_convDen_pos ha k
  have hcop : Nat.Coprime ((convNum a k : ℤ)).natAbs (convDen a k) := zM_conv_coprime a k
  have herr : |(convDen a k : ℝ) * rapidAngle a - ((convNum a k : ℤ) : ℝ)| <
      1 / (convDen a k : ℝ) := by
    rw [Int.cast_natCast, zM_convErr_abs ha k]
    refine (zM_convErr_lt_inv_den ha k).trans (one_div_lt_one_div_of_lt ?_ ?_)
    · exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hqk1)
    · exact_mod_cast zM_convDen_strictMono ha (Nat.lt_succ_self k)
  have hα := zM_rapidAngle_irrational ha
  have hfin_hit : ∀ (G : Finset UnitAddCircle) (w : UnitAddCircle),
      (∑ i ∈ Finset.range (convDen a k),
        (G : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
          (w + i • (rapidAngle a : UnitAddCircle))) ≤ (G.card : ℝ) := by
    intro G w
    have hle : (∑ i ∈ Finset.range (convDen a k),
        (G : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
          (w + i • (rapidAngle a : UnitAddCircle))) ≤
        ∑ i ∈ Finset.range (convDen a k), ∑ z ∈ G,
          ({z} : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
            (w + i • (rapidAngle a : UnitAddCircle)) :=
      Finset.sum_le_sum fun i _ => by
        by_cases h : w + i • (rapidAngle a : UnitAddCircle) ∈ (G : Set UnitAddCircle)
        · rw [indicator_of_mem h]
          have hmem : w + i • (rapidAngle a : UnitAddCircle) ∈ G := Finset.mem_coe.mp h
          have h1 : (1 : ℝ) = ({w + i • (rapidAngle a : UnitAddCircle)} :
              Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
              (w + i • (rapidAngle a : UnitAddCircle)) := by simp
          exact h1.trans_le (Finset.single_le_sum (f := fun z =>
            ({z} : Set UnitAddCircle).indicator
              (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle)))
            (fun z _ => indicator_nonneg (fun _ _ => zero_le_one) _) hmem)
        · rw [indicator_of_notMem h]
          exact Finset.sum_nonneg fun z _ => indicator_nonneg (fun _ _ => zero_le_one) _
    rw [Finset.sum_comm] at hle
    refine hle.trans ?_
    calc (∑ z ∈ G, ∑ i ∈ Finset.range (convDen a k),
            ({z} : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
              (w + i • (rapidAngle a : UnitAddCircle)))
        ≤ ∑ _z ∈ G, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => zM_orbit_hit_singleton_le_one hα w z (convDen a k)
      _ = (G.card : ℝ) := by simp
  have hU_bound : ∀ w : UnitAddCircle,
      |(∑ i ∈ Finset.range (convDen a k),
          U.indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))) -
        (convDen a k : ℝ) * (volume E).toReal| ≤ 30 * (convDen a (k - 1) : ℝ) := by
    intro w
    set sU : ℝ := ∑ i ∈ Finset.range (convDen a k),
      U.indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))
    set sV : ℝ := ∑ i ∈ Finset.range (convDen a k),
      V.indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))
    have hUV_le : sU ≤ sV := Finset.sum_le_sum fun i _ =>
      indicator_le_indicator_of_subset hUV (fun _ => zero_le_one) _
    have hVU_le : sV ≤ sU + (leftPts.card : ℝ) := by
      have h1 : sV ≤ sU + ∑ i ∈ Finset.range (convDen a k),
          (leftPts : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
            (w + i • (rapidAngle a : UnitAddCircle)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hv : w + i • (rapidAngle a : UnitAddCircle) ∈ V
        · rw [indicator_of_mem hv]
          rcases hVU_sub hv with hu | hl
          · rw [indicator_of_mem hu]
            linarith [indicator_nonneg (s := (leftPts : Set UnitAddCircle))
              (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (w + i • (rapidAngle a : UnitAddCircle))]
          · rw [indicator_of_mem hl]
            linarith [indicator_nonneg (s := U)
              (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (w + i • (rapidAngle a : UnitAddCircle))]
        · rw [indicator_of_notMem hv]
          exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
            (indicator_nonneg (fun _ _ => zero_le_one) _)
      exact h1.trans (add_le_add le_rfl (hfin_hit leftPts w))
    have hLcard : (leftPts.card : ℝ) ≤ (D.length : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans (List.toFinset_card_le D)
    have hVb := hVcnt hqk1 hcop herr w
    rw [hsum_eq_vol] at hVb
    have hDr : (D.length : ℝ) ≤ 6 * (convDen a (k - 1) : ℝ) := by exact_mod_cast hDlen
    have hVb' := abs_le.mp hVb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hE_bound : ∀ w : UnitAddCircle,
      |(∑ i ∈ Finset.range (convDen a k),
          E.indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))) -
        (convDen a k : ℝ) * (volume E).toReal| ≤ 36 * (convDen a (k - 1) : ℝ) := by
    intro w
    set sU : ℝ := ∑ i ∈ Finset.range (convDen a k),
      U.indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))
    set sE : ℝ := ∑ i ∈ Finset.range (convDen a k),
      E.indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))
    have hUE_le : sU ≤ sE := Finset.sum_le_sum fun i _ =>
      indicator_le_indicator_of_subset hUE (fun _ => zero_le_one) _
    let Bfin : Finset UnitAddCircle := cuts.image (fun t : ℝ => (t : UnitAddCircle))
    have hBfin_coe : (Bfin : Set UnitAddCircle) = Bset := by simp [Bfin, Bset]
    have hEU_le : sE ≤ sU + (Bfin.card : ℝ) := by
      have h1 : sE ≤ sU + ∑ i ∈ Finset.range (convDen a k),
          (Bfin : Set UnitAddCircle).indicator (fun _ => (1 : ℝ))
            (w + i • (rapidAngle a : UnitAddCircle)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases he : w + i • (rapidAngle a : UnitAddCircle) ∈ E
        · rw [indicator_of_mem he]
          rcases hE_sub_UB he with hu | hb
          · rw [indicator_of_mem hu]
            linarith [indicator_nonneg (s := (Bfin : Set UnitAddCircle))
              (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (w + i • (rapidAngle a : UnitAddCircle))]
          · rw [← hBfin_coe] at hb
            rw [indicator_of_mem hb]
            linarith [indicator_nonneg (s := U)
              (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) (w + i • (rapidAngle a : UnitAddCircle))]
        · rw [indicator_of_notMem he]
          exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
            (indicator_nonneg (fun _ _ => zero_le_one) _)
      exact h1.trans (add_le_add le_rfl (hfin_hit Bfin w))
    have hBcard : (Bfin.card : ℝ) ≤ 6 * (convDen a (k - 1) : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans hcuts_card
    have hUb := abs_le.mp (hU_bound w)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨U, hUopen, hUE, hEmeas, hvolUE, hU_bound, hE_bound⟩

private noncomputable def zM_scaleSelect {a : ℕ → ℕ} (ha : IsRapidQuotients a) {K : ℕ} {M : ℕ}
    (hM : 4 ^ (K + 1) * convDen a K ≤ M) :
    {k : ℕ // K ≤ k ∧ 4 ^ (k + 1) * convDen a k ≤ M ∧ M < 4 ^ (k + 2) * convDen a (k + 1)} := by
  have hex : ∃ j : ℕ, M < 4 ^ (K + j + 2) * convDen a (K + j + 1) := by
    refine ⟨M, ?_⟩
    have hq1 : 1 ≤ convDen a (K + M + 1) := zM_convDen_pos ha _
    have h4 : M < 4 ^ (K + M + 2) := by
      have h2 : M < 2 ^ M := Nat.lt_two_pow_self
      have hle : 2 ^ M ≤ 4 ^ (K + M + 2) :=
        (Nat.pow_le_pow_left (by norm_num) M).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    nlinarith
  let j : ℕ := zM_find hex
  refine ⟨K + j, Nat.le_add_right K j, ?_, by
    have h1 := zM_find_spec hex
    have he : K + j + 1 = (K + j) + 1 := rfl
    exact h1⟩
  rcases eq_or_ne j 0 with hj0 | hjne
  · simpa [hj0] using hM
  · have hmin := not_lt.mp (zM_find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hjne) Nat.one_pos))
    have he1 : K + (j - 1) + 2 = K + j + 1 := by omega
    have he2 : K + (j - 1) + 1 = K + j := by omega
    rwa [he1, he2] at hmin

private def zM_rawHarmonic (a : ℕ → ℕ) (k₀ : ℕ) : Set UnitAddCircle :=
  {z | ∀ N : ℕ,
    (∑ k ∈ Finset.Icc k₀ N,
      (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤ Real.sqrt 2}

private def zM_rawInterval (a : ℕ → ℕ) (k₀ : ℕ) : Set UnitAddCircle :=
  {z | ∀ k : ℕ, k₀ ≤ k → z ∈ thickSet a k}

private def zM_rawCounting (a : ℕ → ℕ) (r : ℕ) : Set UnitAddCircle :=
  {z | ∀ N : ℕ,
    (∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z) ≤ r}

private theorem zM_isClosed_sum_le {a : ℕ → ℕ} (k₀ : ℕ) (B : ℝ) :
    IsClosed {z : UnitAddCircle | ∀ N : ℕ,
      (∑ k ∈ Finset.Icc k₀ N,
        (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤ B} := by
  have hsingle' : ∀ N : ℕ, IsOpen {z : UnitAddCircle |
      B < ∑ k ∈ Finset.Icc k₀ N,
        (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z} := fun N => by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    let A : Finset ℕ := @Finset.filter ℕ (fun k => z ∈ holeSet a k)
      (Classical.decPred _) (Finset.Icc k₀ N)
    have hmemA : ∀ k : ℕ, k ∈ A ↔ k ∈ Finset.Icc k₀ N ∧ z ∈ holeSet a k := fun k => by
      simp [A]
    let W : Set UnitAddCircle := ⋂ k ∈ A, holeSet a k
    refine ⟨W, fun w hw => ?_, isOpen_biInter_finset fun k _ => zM_holeSet_isOpen a k,
      mem_iInter₂.mpr fun k hk => ((hmemA k).mp hk).2⟩
    change B < _ at hz ⊢
    refine lt_of_lt_of_le hz (Finset.sum_le_sum fun k hk => ?_)
    by_cases hzk : z ∈ holeSet a k
    · have hwk : w ∈ holeSet a k := mem_iInter₂.mp hw k ((hmemA k).mpr ⟨hk, hzk⟩)
      simp [hzk, hwk]
    · simp only [indicator_of_notMem hzk]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have heq : {z : UnitAddCircle | ∀ N : ℕ,
      (∑ k ∈ Finset.Icc k₀ N,
        (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤ B} =
      ⋂ N : ℕ, {z : UnitAddCircle |
        B < ∑ k ∈ Finset.Icc k₀ N,
          (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z}ᶜ := by
    ext z; simp [not_lt]
  rw [heq]
  exact isClosed_iInter fun N => (hsingle' N).isClosed_compl

private theorem zM_isClosed_rawHarmonic (a : ℕ → ℕ) (k₀ : ℕ) :
    IsClosed (zM_rawHarmonic a k₀) :=
  zM_isClosed_sum_le k₀ (Real.sqrt 2)

private theorem zM_isClosed_rawInterval (a : ℕ → ℕ) (k₀ : ℕ) :
    IsClosed (zM_rawInterval a k₀) := by
  have heq : zM_rawInterval a k₀ = ⋂ k : ℕ, ⋂ (_ : k₀ ≤ k), thickSet a k := by
    ext z; simp [zM_rawInterval]
  rw [heq]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => zM_thickSet_isClosed a k

private theorem zM_isClosed_rawCounting (a : ℕ → ℕ) (r : ℕ) :
    IsClosed (zM_rawCounting a r) := by
  have hopen : ∀ N : ℕ, IsOpen {z : UnitAddCircle |
      r < ∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z} := fun N => by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    let A : Finset ℕ := @Finset.filter ℕ (fun k => z ∈ holeSet a k)
      (Classical.decPred _) (Finset.Icc 1 N)
    have hmemA : ∀ k : ℕ, k ∈ A ↔ k ∈ Finset.Icc 1 N ∧ z ∈ holeSet a k := fun k => by simp [A]
    refine ⟨⋂ k ∈ A, holeSet a k, fun w hw => ?_,
      isOpen_biInter_finset fun k _ => zM_holeSet_isOpen a k,
      mem_iInter₂.mpr fun k hk => ((hmemA k).mp hk).2⟩
    change r < _ at hz ⊢
    refine lt_of_lt_of_le hz (Finset.sum_le_sum fun k hk => ?_)
    by_cases hzk : z ∈ holeSet a k
    · have hwk : w ∈ holeSet a k := mem_iInter₂.mp hw k ((hmemA k).mpr ⟨hk, hzk⟩)
      simp [hzk, hwk]
    · simp [hzk]
  have heq : zM_rawCounting a r = ⋂ N : ℕ,
      {z : UnitAddCircle |
        r < ∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z}ᶜ := by
    ext z; simp [zM_rawCounting, not_lt]
  rw [heq]
  exact isClosed_iInter fun N => (hopen N).isClosed_compl

private theorem zM_rawInterval_volume_bounds {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) :
    1 - 1 / (6 * (4 : ℝ) ^ (k₀ - 1)) < (volume (zM_rawInterval a k₀)).toReal ∧
      (volume (zM_rawInterval a k₀)).toReal < 1 := by
  have hcomp : (zM_rawInterval a k₀)ᶜ = ⋃ j : ℕ, holeSet a (k₀ + j) := by
    ext z; simp only [zM_rawInterval, mem_compl_iff, mem_iUnion]
    constructor
    · intro hn
      have hex : ∃ k : ℕ, ¬ (k₀ ≤ k → z ∈ thickSet a k) := not_forall.mp hn
      obtain ⟨k, hk⟩ := hex
      rw [Classical.not_imp] at hk
      exact ⟨k - k₀, by rw [Nat.add_sub_cancel' hk.1]; exact hk.2⟩
    · rintro ⟨j, hj⟩ hall
      exact hj (hall (k₀ + j) (Nat.le_add_right k₀ j))
  have hmeas : MeasurableSet (zM_rawInterval a k₀) := (zM_isClosed_rawInterval a k₀).measurableSet
  have hsum1 : (volume (zM_rawInterval a k₀)).toReal +
      (volume (zM_rawInterval a k₀)ᶜ).toReal = 1 := by
    have hu : volume (zM_rawInterval a k₀) + volume (zM_rawInterval a k₀)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hmeas.compl, union_compl_self, zM_volume_univ]
    have htr := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_add (zM_volume_ne_top _) (zM_volume_ne_top _), ENNReal.toReal_one] at htr
    exact htr
  obtain ⟨hsumm, htsum_lt⟩ := zM_holeSet_tsum_lt ha hk₀
  have hcle : (volume (zM_rawInterval a k₀)ᶜ).toReal < 1 / (6 * (4 : ℝ) ^ (k₀ - 1)) := by
    have h1 : volume (zM_rawInterval a k₀)ᶜ ≤
        ∑' j : ℕ, ENNReal.ofReal (volume (holeSet a (k₀ + j))).toReal := by
      rw [hcomp]
      refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)
      rw [ENNReal.ofReal_toReal (zM_volume_ne_top _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsumm] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ => ENNReal.toReal_nonneg)] at h2
    exact lt_of_le_of_lt h2 htsum_lt
  have hcpos : 0 < (volume (zM_rawInterval a k₀)ᶜ).toReal :=
    lt_of_lt_of_le (zM_holeSet_volume_bounds ha hk₀).1
      (ENNReal.toReal_mono (zM_volume_ne_top _)
        (measure_mono (by rw [hcomp]; intro z hz; exact mem_iUnion.mpr ⟨0, by simpa using hz⟩)))
  exact ⟨by linarith, by linarith⟩

private theorem zM_rawInterval_fatCantor {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) :
    FatCantor (intervalCantor a k₀) ∧
      1 - 1 / (6 * (4 : ℝ) ^ (k₀ - 1)) < (volume (intervalCantor a k₀)).toReal ∧
      (volume (intervalCantor a k₀)).toReal < 1 := by
  have hcl := zM_isClosed_rawInterval a k₀
  obtain ⟨hv1, hv2⟩ := zM_rawInterval_volume_bounds ha hk₀
  have hvpos : 0 < (volume (zM_rawInterval a k₀)).toReal := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (k₀ - 1) := one_le_pow₀ (by norm_num)
    have h6 : 1 / (6 * (4 : ℝ) ^ (k₀ - 1)) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hint : interior (zM_rawInterval a k₀) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨x₀, -, rfl⟩ := AddCircle.eq_coe_Ico z
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hz
    obtain ⟨M₀, hM₀⟩ :=
      ((zM_prevErr_tendsto_zero ha).eventually (gt_mem_nhds (by linarith : 0 < δ / 3))).exists
    let m₀ : ℕ := max (max k₀ 1) (M₀ + 1)
    have hprev_lt : 3 * zM_prevErr a m₀ ≤ δ := by
      have hmle : zM_prevErr a m₀ ≤ zM_prevErr a M₀ := by
        cases hMc : M₀ with
        | zero =>
          have h1 : zM_prevErr a m₀ < 1 :=
            (zM_prevErr_le_one_sixteenth ha (by omega)).trans (by norm_num)
          change zM_prevErr a m₀ ≤ 1; exact h1.le
        | succ n =>
          have hm1 : zM_prevErr a m₀ = convErr a (m₀ - 1) := by
            cases hm : m₀ with | zero => omega | succ j => rfl
          rw [hm1]; exact zM_convErr_anti ha (by omega)
      have hM₀' : zM_prevErr a M₀ < δ / 3 := hM₀
      linarith
    obtain ⟨u, hxu, hud, hsub⟩ :=
      zM_iterated_holeSet_in_interval ha (by omega : 1 ≤ m₀) (c := x₀) hprev_lt 0
    have hβ := zM_convErr_pos ha m₀
    let t : ℝ := u + convErr a m₀
    have htI : t ∈ Ioo u (u + 3 * convErr a (m₀ + 0)) := by
      simp only [Nat.add_zero]; exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have htB : (t : UnitAddCircle) ∈ Metric.ball (x₀ : UnitAddCircle) δ := by
      rw [Metric.mem_ball]
      refine lt_of_le_of_lt (zM_dist_coe_le t x₀) ?_
      have hud' : u + 3 * convErr a m₀ ≤ x₀ + δ := by simpa only [Nat.add_zero] using hud
      have hnn : 0 ≤ t - x₀ := show 0 ≤ u + convErr a m₀ - x₀ by linarith
      rw [abs_of_nonneg hnn]; change u + convErr a m₀ - x₀ < δ; linarith
    exact hsub 0 le_rfl ⟨t, htI, rfl⟩ (interior_subset (hball htB) m₀ (by omega))
  have hposE : 0 < volume (zM_rawInterval a k₀) :=
    pos_iff_ne_zero.mpr fun h0 => by simp [h0] at hvpos
  have hveq : volume (intervalCantor a k₀) = volume (zM_rawInterval a k₀) :=
    zM_volume_essCore hcl
  exact ⟨zM_fatCantor_essCore hcl hint hposE, hveq.symm ▸ hv1, hveq.symm ▸ hv2⟩

private theorem zM_harmonicCantor_fatCantor {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) :
    FatCantor (harmonicCantor a k₀) ∧
      1 - 1 / (6 * (4 : ℝ) ^ k₀) < (volume (harmonicCantor a k₀)).toReal ∧
      (volume (harmonicCantor a k₀)).toReal < 1 := by
  have hcl := zM_isClosed_rawHarmonic a k₀
  have hinc : zM_rawInterval a (k₀ + 1) ⊆ zM_rawHarmonic a k₀ := by
    intro z hz N
    have hle : (∑ k ∈ Finset.Icc k₀ N,
        (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤ 1 := by
      by_cases hkN : k₀ ≤ N
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hkN⟩)]
        have hrest : (∑ k ∈ (Finset.Icc k₀ N).erase k₀,
            (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            obtain ⟨hkne, hkI⟩ := Finset.mem_erase.mp hk
            have hkgt : k₀ + 1 ≤ k := by have h1 := (Finset.mem_Icc.mp hkI).1; omega
            have hnot : z ∉ holeSet a k := fun h => h (hz k hkgt)
            exact indicator_of_notMem hnot _
        rw [hrest, add_zero]
        have hk1 : (1 : ℝ) / (k₀ : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast hk₀) (by positivity)
        by_cases h : z ∈ holeSet a k₀
        · rw [indicator_of_mem h]; exact hk1
        · rw [indicator_of_notMem h]; exact zero_le_one
      · have hemp : Finset.Icc k₀ N = ∅ := Finset.Icc_eq_empty hkN
        rw [hemp, Finset.sum_empty]; exact zero_le_one
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact hle.trans hsqrt
  have hv1 : 1 - 1 / (6 * (4 : ℝ) ^ k₀) < (volume (zM_rawHarmonic a k₀)).toReal := by
    have hb := (zM_rawInterval_volume_bounds ha (by omega : 1 ≤ k₀ + 1)).1
    simp only [Nat.add_sub_cancel] at hb
    exact lt_of_lt_of_le hb (ENNReal.toReal_mono (zM_volume_ne_top _) (measure_mono hinc))
  obtain ⟨s, hs⟩ := zM_harmonic_tail_unbounded k₀ hk₀ (Real.sqrt 2)
  have hbad_arc : ∀ (c len : ℝ) (m₀ : ℕ), k₀ ≤ m₀ → 3 * zM_prevErr a m₀ ≤ len →
      ∃ u : ℝ, ∃ r > 0, c ≤ u ∧ u + r ≤ c + len ∧
        Disjoint ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo u (u + r))
          (zM_rawHarmonic a k₀) := by
    intro c len m₀ hm₀ hlen
    obtain ⟨sm, hsm⟩ := zM_harmonic_tail_unbounded m₀ (by omega) (Real.sqrt 2)
    obtain ⟨u, hcu, hul, hsub⟩ :=
      zM_iterated_holeSet_in_interval ha (by omega : 1 ≤ m₀) hlen sm
    refine ⟨u, 3 * convErr a (m₀ + sm), mul_pos (by norm_num) (zM_convErr_pos ha _),
      hcu, hul, disjoint_left.mpr ?_⟩
    rintro _ ⟨t, ht, rfl⟩ hzR
    have hN := hzR (m₀ + sm)
    have hsubF : Finset.Icc m₀ (m₀ + sm) ⊆ Finset.Icc k₀ (m₀ + sm) :=
      Finset.Icc_subset_Icc_left hm₀
    have hge : (∑ k ∈ Finset.Icc m₀ (m₀ + sm), (1 : ℝ) / (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc k₀ (m₀ + sm),
          (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) (t : UnitAddCircle) := by
      calc (∑ k ∈ Finset.Icc m₀ (m₀ + sm), (1 : ℝ) / (k : ℝ))
          = ∑ k ∈ Finset.Icc m₀ (m₀ + sm),
              (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) (t : UnitAddCircle) :=
            Finset.sum_congr rfl fun k hk => by
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
              have hmem : (t : UnitAddCircle) ∈ holeSet a k := by
                have he : k = m₀ + (k - m₀) := by omega
                rw [he]; exact hsub (k - m₀) (by omega) ⟨t, ht, rfl⟩
              rw [indicator_of_mem hmem]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubF
              fun _ _ _ => indicator_nonneg (fun _ _ => by positivity) _
    linarith
  have hint : interior (zM_rawHarmonic a k₀) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨x₀, -, rfl⟩ := AddCircle.eq_coe_Ico z
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hz
    obtain ⟨M₀, hM₀⟩ :=
      ((zM_prevErr_tendsto_zero ha).eventually (gt_mem_nhds (by linarith : 0 < δ / 3))).exists
    let m₀ : ℕ := max k₀ (M₀ + 1)
    have hlen : 3 * zM_prevErr a m₀ ≤ δ := by
      have hmle : zM_prevErr a m₀ ≤ zM_prevErr a M₀ := by
        cases M₀ with
        | zero =>
          change zM_prevErr a m₀ ≤ 1
          exact (zM_prevErr_le_one_sixteenth ha (by omega)).le.trans (by norm_num)
        | succ n =>
          have he : zM_prevErr a m₀ = convErr a (m₀ - 1) := by
            cases hm : m₀ with | zero => omega | succ j => rfl
          rw [he]; exact zM_convErr_anti ha (by omega)
      have hM₀' : zM_prevErr a M₀ < δ / 3 := hM₀
      linarith
    obtain ⟨u, r, hr, hxu, hur, hdisj⟩ := hbad_arc x₀ δ m₀ (le_max_left _ _) hlen
    let t : ℝ := u + r / 2
    have htB : (t : UnitAddCircle) ∈ Metric.ball (x₀ : UnitAddCircle) δ := by
      rw [Metric.mem_ball]
      refine lt_of_le_of_lt (zM_dist_coe_le t x₀) ?_
      have hnn : 0 ≤ t - x₀ := by dsimp [t]; linarith
      rw [abs_of_nonneg hnn]; dsimp [t]; linarith
    exact disjoint_left.mp hdisj ⟨t, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, rfl⟩
      (interior_subset (hball htB))
  have hv2 : (volume (zM_rawHarmonic a k₀)).toReal < 1 := by
    have h3 : 3 * zM_prevErr a k₀ ≤ 1 := by
      linarith [zM_prevErr_le_one_sixteenth ha hk₀]
    obtain ⟨u, r, hr, -, hur, hdisj⟩ := hbad_arc 0 1 k₀ le_rfl h3
    let W : Set UnitAddCircle := (fun t : ℝ => (t : UnitAddCircle)) '' Ioo u (u + min r (1 / 2))
    have hWsub : W ⊆ (zM_rawHarmonic a k₀)ᶜ := fun w hw hzR =>
      disjoint_left.mp hdisj
        (image_mono (Ioo_subset_Ioo_right (add_le_add_right (min_le_left _ _) u)) hw) hzR
    have hmr : 0 < min r (1 / 2) := lt_min hr (by norm_num)
    have hWvol : volume W = ENNReal.ofReal (min r (1 / 2)) := by
      have h1 : min r (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hv := zM_volume_coe_Ioo (c := u) (d := u + min r (1 / 2)) (by linarith) (by linarith)
      simpa [W] using hv
    have hWpos : 0 < (volume W).toReal := by rw [hWvol, ENNReal.toReal_ofReal hmr.le]; exact hmr
    have hunion : volume (zM_rawHarmonic a k₀) + volume (zM_rawHarmonic a k₀)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hcl.measurableSet.compl,
        union_compl_self, zM_volume_univ]
    have htr := congrArg ENNReal.toReal hunion
    rw [ENNReal.toReal_add (zM_volume_ne_top _) (zM_volume_ne_top _), ENNReal.toReal_one] at htr
    have hcle : (volume W).toReal ≤ (volume (zM_rawHarmonic a k₀)ᶜ).toReal :=
      ENNReal.toReal_mono (zM_volume_ne_top _) (measure_mono hWsub)
    linarith
  have hvpos : 0 < (volume (zM_rawHarmonic a k₀)).toReal := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k₀ := one_le_pow₀ (by norm_num)
    have h6 : 1 / (6 * (4 : ℝ) ^ k₀) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hposE : 0 < volume (zM_rawHarmonic a k₀) :=
    pos_iff_ne_zero.mpr fun h0 => by simp [h0] at hvpos
  have hveq : volume (harmonicCantor a k₀) = volume (zM_rawHarmonic a k₀) :=
    zM_volume_essCore hcl
  exact ⟨zM_fatCantor_essCore hcl hint hposE, hveq.symm ▸ hv1, hveq.symm ▸ hv2⟩

private theorem zM_borel_cantelli_finHit {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    volume ({z : UnitAddCircle | ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, z ∉ holeSet a k}ᶜ) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
  by_cases htop : ε = ⊤
  · simp [htop]
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have htend : Tendsto (fun n : ℕ => (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ n) atTop (nhds 0) := by
      have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)
      simpa using hg.const_mul (1 / 6 : ℝ)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hεr)).exists
    let K : ℕ := n + 1
    have hsub : {z : UnitAddCircle | ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, z ∉ holeSet a k}ᶜ ⊆
        ⋃ j : ℕ, holeSet a (K + j) := by
      intro z hz
      by_contra hnot
      refine hz ⟨K, by omega, fun k hk hzk => ?_⟩
      exact hnot (mem_iUnion.mpr ⟨k - K, by rwa [Nat.add_sub_cancel' hk]⟩)
    obtain ⟨hsumm, htsum⟩ := zM_holeSet_tsum_lt ha (by omega : 1 ≤ K)
    have hval : 1 / (6 * (4 : ℝ) ^ (K - 1)) = (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ n := by
      have he : K - 1 = n := by omega
      rw [he, one_div_pow]; field_simp
    have hlt_e : (∑' j : ℕ, (volume (holeSet a (K + j))).toReal) ≤ ε.toReal := by
      have hn' : (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ n < ε.toReal := hn
      linarith
    calc volume ({z : UnitAddCircle | ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, z ∉ holeSet a k}ᶜ)
        ≤ ∑' j : ℕ, ENNReal.ofReal (volume (holeSet a (K + j))).toReal := by
          refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum ?_))
          intro j; rw [ENNReal.ofReal_toReal (zM_volume_ne_top _)]
      _ = ENNReal.ofReal (∑' j : ℕ, (volume (holeSet a (K + j))).toReal) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsumm).symm
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hlt_e
      _ = 0 + ε := by rw [ENNReal.ofReal_toReal htop, zero_add]

private theorem zM_sum_union_le_nat (s t : Finset ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ s ∪ t, f i) ≤ (∑ i ∈ s, f i) + (∑ i ∈ t, f i) := by
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

private theorem zM_sum_union_le_real (s t : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i : ℕ, 0 ≤ f i) :
    (∑ i ∈ s ∪ t, f i) ≤ (∑ i ∈ s, f i) + (∑ i ∈ t, f i) := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ s ∩ t) => hf i]

private theorem zM_harmonic_pointwise {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) :
    let α : ℝ := rapidAngle a
    let C : Set UnitAddCircle := harmonicCantor a k₀
    (∀ x : UnitAddCircle,
      (∃ B : ℝ, ∀ N : ℕ,
        (∑ k ∈ Finset.Icc k₀ N,
          (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) x) ≤ B) →
      Tendsto (fun n : ℕ => birkhoffAvg α C (n + 1) x) atTop (nhds (volume C).toReal)) ∧
    (∀ x : UnitAddCircle,
      ¬ (∃ B : ℝ, ∀ N : ℕ,
        (∑ k ∈ Finset.Icc k₀ N,
          (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) x) ≤ B) →
      ∀ n : ℕ, birkhoffAvg α C (n + 1) x = 0) := by
  intro α C
  have hcl := zM_isClosed_rawHarmonic a k₀
  have hsubC : C ⊆ zM_rawHarmonic a k₀ := zM_essCore_subset hcl
  have hvolC : volume C = volume (zM_rawHarmonic a k₀) := zM_volume_essCore hcl
  refine ⟨?_, ?_⟩
  · intro x ⟨B, hB⟩
    have hlow_ev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (volume C).toReal - ε ≤ birkhoffAvg α C (n + 1) x := by
      intro ε hε
      let D : ℕ → Set UnitAddCircle := fun j =>
        {z | ∀ N : ℕ, (∑ k ∈ Finset.Icc k₀ N,
          (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤
          Real.sqrt 2 - 1 / ((j + 1 : ℕ) : ℝ)}
      have hDmono : Monotone D := fun i j hij z hz N =>
        (hz N).trans (sub_le_sub_left
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
          _)
      have hDsub : (⋃ j : ℕ, D j) ⊆ zM_rawHarmonic a k₀ := by
        rintro z ⟨_, ⟨j, rfl⟩, hzj⟩ N
        have hpos : (0 : ℝ) < 1 / ((j + 1 : ℕ) : ℝ) := by positivity
        linarith [hzj N]
      let FinH : Set UnitAddCircle := {z | ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, z ∉ holeSet a k}
      have hcov_ae : zM_rawHarmonic a k₀ ⊆ (⋃ j : ℕ, D j) ∪ FinHᶜ := by
        intro z hzR
        by_cases hzF : z ∈ FinH
        · left
          obtain ⟨K, -, hK⟩ := hzF
          let Sval : ℝ := ∑ k ∈ Finset.Icc k₀ K,
            (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z
          have hSall : ∀ N : ℕ, (∑ k ∈ Finset.Icc k₀ N,
              (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) ≤ Sval := fun N => by
            by_cases hNK : N ≤ K
            · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hNK)
                fun _ _ _ => indicator_nonneg (fun _ _ => by positivity) _
            · by_cases hdis : k₀ ≤ K
              · have hsplit : Finset.Icc k₀ N = Finset.Icc k₀ K ∪ Finset.Ioc K N := by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
                have h0 : (∑ k ∈ Finset.Ioc K N,
                    (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) = 0 :=
                  Finset.sum_eq_zero fun k hk =>
                    indicator_of_notMem (hK k (Finset.mem_Ioc.mp hk).1.le) _
                have hd : Disjoint (Finset.Icc k₀ K) (Finset.Ioc K N) :=
                  Finset.disjoint_left.mpr fun m h1 h2 => by
                    rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
                rw [hsplit, Finset.sum_union hd, h0, add_zero]
              · have h0 : (∑ k ∈ Finset.Icc k₀ N,
                    (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) z) = 0 :=
                  Finset.sum_eq_zero fun k hk => indicator_of_notMem
                    (hK k (by have h1 := (Finset.mem_Icc.mp hk).1; omega)) _
                rw [h0]
                exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => by positivity) _
          have hSrat : ∃ q : ℚ, (q : ℝ) = Sval := by
            let dH : DecidablePred (fun k : ℕ => z ∈ holeSet a k) := Classical.decPred _
            let A : Finset ℕ := @Finset.filter ℕ (fun k => z ∈ holeSet a k) dH (Finset.Icc k₀ K)
            refine ⟨∑ k ∈ A, (1 : ℚ) / (k : ℚ), ?_⟩
            push_cast
            dsimp [Sval]
            have hfeq : (∑ k ∈ A, (1 : ℝ) / (k : ℝ)) =
                ∑ k ∈ Finset.Icc k₀ K,
                  @ite ℝ (z ∈ holeSet a k) (dH k) ((1 : ℝ) / (k : ℝ)) 0 := by
              dsimp [A]; rw [Finset.sum_filter]
            rw [hfeq]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hzk : z ∈ holeSet a k <;> simp [hzk]
          obtain ⟨q, hq⟩ := hSrat
          have hSne : Sval ≠ Real.sqrt 2 := fun he => irrational_sqrt_two ⟨q, hq.trans he⟩
          have hSlt : Sval < Real.sqrt 2 := lt_of_le_of_ne (hzR K) hSne
          let j : ℕ := ⌈1 / (Real.sqrt 2 - Sval)⌉₊
          have hj_lt : 1 / ((j + 1 : ℕ) : ℝ) < Real.sqrt 2 - Sval := by
            have hd : 0 < Real.sqrt 2 - Sval := sub_pos.mpr hSlt
            have h1 : 1 / (Real.sqrt 2 - Sval) < ((j + 1 : ℕ) : ℝ) := by
              have hc : 1 / (Real.sqrt 2 - Sval) ≤ (j : ℝ) := Nat.le_ceil _
              push_cast; linarith
            have hm := (div_lt_iff₀ hd).mp h1
            exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
          exact mem_iUnion.mpr ⟨j, fun N => (hSall N).trans (by linarith)⟩
        · exact Or.inr hzF
      have hvolU : volume (⋃ j : ℕ, D j) = volume C := by
        rw [hvolC]
        refine le_antisymm (measure_mono hDsub) ?_
        calc volume (zM_rawHarmonic a k₀)
            ≤ volume (⋃ j : ℕ, D j) + volume FinHᶜ :=
              (measure_mono hcov_ae).trans (measure_union_le _ _)
          _ = volume (⋃ j : ℕ, D j) := by rw [zM_borel_cantelli_finHit ha, add_zero]
      have htendD : Tendsto (fun j : ℕ => (volume (D j)).toReal) atTop
          (nhds (volume C).toReal) := by
        rw [← hvolU]
        exact (ENNReal.tendsto_toReal (zM_volume_ne_top _)).comp
          (tendsto_measure_iUnion_atTop hDmono)
      obtain ⟨j₀, hj₀⟩ :=
        (htendD.eventually (Ioi_mem_nhds (show (volume C).toReal - ε / 2 < (volume C).toReal
          by linarith))).exists
      let η : ℝ := 1 / ((j₀ + 1 : ℕ) : ℝ)
      have hη : 0 < η := by positivity
      have hDj0 : (volume C).toReal - ε / 2 < (volume (D j₀)).toReal := hj₀
      let wx : ℕ → ℝ := fun k =>
        if k₀ ≤ k then (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) x else 0
      have hwx_nn : ∀ k : ℕ, 0 ≤ wx k := fun k => by
        dsimp [wx]; split_ifs
        · exact indicator_nonneg (fun _ _ => by positivity) _
        · exact le_rfl
      have hwx_sum : ∀ N : ℕ, (∑ k ∈ Finset.range N, wx k) ≤ max B 0 := fun N => by
        have hle : (∑ k ∈ Finset.range N, wx k) ≤
            ∑ k ∈ Finset.Icc k₀ N,
              (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) x := by
          calc (∑ k ∈ Finset.range N, wx k)
              = ∑ k ∈ (Finset.range N).filter (fun k => k₀ ≤ k),
                  (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) x := by
                rw [Finset.sum_filter]
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
                (fun k hk => by
                  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
                  rw [Finset.mem_range] at h1
                  exact Finset.mem_Icc.mpr ⟨h2, h1.le⟩)
                (fun _ _ _ => indicator_nonneg (fun _ _ => by positivity) _)
        exact hle.trans ((hB N).trans (le_max_left B 0))
      have hsumm_wx : Summable wx := summable_of_sum_range_le hwx_nn hwx_sum
      have htail_wx : Tendsto (fun K : ℕ => ∑' j : ℕ, wx (K + j)) atTop (nhds 0) := by
        have h1 : ∀ K : ℕ,
            (∑' j : ℕ, wx (K + j)) = (∑' k : ℕ, wx k) - ∑ k ∈ Finset.range K, wx k := fun K => by
          have hs := hsumm_wx.sum_add_tsum_nat_add K
          have hrc : (∑' j : ℕ, wx (j + K)) = ∑' j : ℕ, wx (K + j) :=
            tsum_congr fun j => by rw [add_comm]
          linarith
        simp only [h1]
        have hsub := tendsto_const_nhds (x := ∑' k : ℕ, wx k).sub hsumm_wx.hasSum.tendsto_sum_nat
        rwa [sub_self] at hsub
      obtain ⟨Kt, hKt⟩ := (htail_wx.eventually (gt_mem_nhds (by positivity : 0 < η / 8))).exists
      let K₁ : ℕ := max (max (k₀ + 1) Kt) (max (⌈8 / η⌉₊ + 1) (⌈64 / ε⌉₊ + 1))
      have hK₁_tail : (∑' j : ℕ, wx (K₁ + j)) < η / 8 := by
        have hKt' : (∑' j : ℕ, wx (Kt + j)) < η / 8 := hKt
        have hleK : Kt ≤ K₁ := (le_max_right _ _).trans (le_max_left _ _)
        have hsmKt : Summable (fun j : ℕ => wx (Kt + j)) :=
          hsumm_wx.comp_injective (add_right_injective Kt)
        have hsplit := hsmKt.sum_add_tsum_nat_add (K₁ - Kt)
        have hnn : 0 ≤ ∑ i ∈ Finset.range (K₁ - Kt), wx (Kt + i) :=
          Finset.sum_nonneg fun i _ => hwx_nn _
        have hrew : (∑' j : ℕ, wx (Kt + (j + (K₁ - Kt)))) = ∑' j : ℕ, wx (K₁ + j) :=
          tsum_congr fun j => by congr 1; omega
        rw [hrew] at hsplit
        linarith
      refine eventually_atTop.mpr ⟨4 ^ (K₁ + 1) * convDen a K₁, fun n hn => ?_⟩
      let M : ℕ := n + 1
      obtain ⟨k, hkK, hMlo, hMhi⟩ :=
        zM_scaleSelect ha (show 4 ^ (K₁ + 1) * convDen a K₁ ≤ M by omega)
      have hkk0 : k₀ < k := lt_of_lt_of_le (Nat.lt_succ_self k₀)
        (((le_max_left _ _).trans (le_max_left _ _)).trans hkK)
      have hk1 : 1 ≤ k := by omega
      let Φ' : (ℕ → Prop) → Prop := fun p =>
        (∑ m ∈ Finset.Ico k₀ k,
          @ite ℝ (p m) (Classical.propDecidable (p m)) ((1 : ℝ) / (m : ℝ)) 0) ≤ Real.sqrt 2 - η
      have hΦcongr : ∀ p₁ p₂ : ℕ → Prop,
          (∀ m ∈ Finset.Ico 1 k, p₁ m ↔ p₂ m) → (Φ' p₁ ↔ Φ' p₂) := by
        intro p₁ p₂ hp
        have hseq : (∑ m ∈ Finset.Ico k₀ k,
              @ite ℝ (p₁ m) (Classical.propDecidable (p₁ m)) ((1 : ℝ) / (m : ℝ)) 0) =
            ∑ m ∈ Finset.Ico k₀ k,
              @ite ℝ (p₂ m) (Classical.propDecidable (p₂ m)) ((1 : ℝ) / (m : ℝ)) 0 :=
          Finset.sum_congr rfl fun m hm => by
            have hm1 : m ∈ Finset.Ico 1 k :=
              Finset.mem_Ico.mpr ⟨le_trans hk₀ (Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2⟩
            have hiff := hp m hm1
            by_cases h1 : p₁ m
            · have h2 : p₂ m := hiff.mp h1; simp [h1, h2]
            · have h2 : ¬ p₂ m := fun h => h1 (hiff.mpr h); simp [h1, h2]
        dsimp [Φ']; rw [hseq]
      obtain ⟨U, -, hUE, -, -, hUcnt, -⟩ := zM_prefix_bool_equidist ha hk1 Φ' hΦcongr
      let E : Set UnitAddCircle := {z | Φ' (fun m => z ∈ holeSet a m)}
      have hDE : D j₀ ⊆ E := fun z hz => by
        change (∑ m ∈ Finset.Ico k₀ k,
          @ite ℝ (z ∈ holeSet a m) (Classical.propDecidable (z ∈ holeSet a m))
            ((1 : ℝ) / (m : ℝ)) 0) ≤ Real.sqrt 2 - η
        have heq : (∑ m ∈ Finset.Ico k₀ k,
            @ite ℝ (z ∈ holeSet a m) (Classical.propDecidable (z ∈ holeSet a m))
              ((1 : ℝ) / (m : ℝ)) 0) =
            ∑ m ∈ Finset.Icc k₀ (k - 1),
              (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) z := by
          have hf : Finset.Ico k₀ k = Finset.Icc k₀ (k - 1) := by
            ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          rw [hf]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases h : z ∈ holeSet a m <;> simp [h]
        rw [heq]; exact hz (k - 1)
      have hEvol : (volume C).toReal - ε / 2 ≤ (volume E).toReal :=
        hDj0.le.trans (ENNReal.toReal_mono (zM_volume_ne_top E) (measure_mono hDE))
      have hhit_in_C : ∀ i < M, x + i • (α : UnitAddCircle) ∈ U →
          x + i • (α : UnitAddCircle) ∈ C := by
        intro i hiM hxiU
        set y : UnitAddCircle := x + i • (α : UnitAddCircle)
        refine zM_mem_harmonicCantor_of_strict ha hk₀
          (B := Real.sqrt 2 - η / 2) (by linarith) fun N => ?_
        have hpre : (∑ m ∈ Finset.Ico k₀ k,
            (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y) ≤ Real.sqrt 2 - η := by
          have h1 : (∑ m ∈ Finset.Ico k₀ k,
              @ite ℝ (y ∈ holeSet a m) (Classical.propDecidable (y ∈ holeSet a m))
                ((1 : ℝ) / (m : ℝ)) 0) ≤ Real.sqrt 2 - η := hUE hxiU
          have heq : (∑ m ∈ Finset.Ico k₀ k,
              (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y) =
              ∑ m ∈ Finset.Ico k₀ k,
                @ite ℝ (y ∈ holeSet a m) (Classical.propDecidable (y ∈ holeSet a m))
                  ((1 : ℝ) / (m : ℝ)) 0 :=
            Finset.sum_congr rfl fun m _ => by
              by_cases h : y ∈ holeSet a m <;> simp [h]
          rwa [heq]
        have htail : (∑ m ∈ Finset.Icc k N,
            (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y) ≤ η / 2 := by
          have hsplit1 : (∑ m ∈ Finset.Icc k N,
              (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y) ≤
              (1 : ℝ) / (k : ℝ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) +
                ∑ m ∈ Finset.Icc (k + 2) N, (wx m + wx (m - 1)) := by
            have hsubF : Finset.Icc k N ⊆ {k, k + 1} ∪ Finset.Icc (k + 2) N := fun m hm => by
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_Icc]; omega
            calc (∑ m ∈ Finset.Icc k N,
                    (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y)
                ≤ (∑ m ∈ ({k, k + 1} : Finset ℕ),
                    (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y) +
                  ∑ m ∈ Finset.Icc (k + 2) N,
                    (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y :=
                  (Finset.sum_le_sum_of_subset_of_nonneg hsubF
                    fun _ _ _ => indicator_nonneg (fun _ _ => by positivity) _).trans
                    (zM_sum_union_le_real {k, k + 1} (Finset.Icc (k + 2) N)
                      (fun m => (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y)
                      fun _ => indicator_nonneg (fun _ _ => by positivity) _)
              _ ≤ ((1 : ℝ) / (k : ℝ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) +
                  ∑ m ∈ Finset.Icc (k + 2) N, (wx m + wx (m - 1)) := by
                  refine add_le_add ?_ (Finset.sum_le_sum fun m hm => ?_)
                  · rw [Finset.sum_pair (by omega : k ≠ k + 1)]
                    refine add_le_add ?_ ?_
                    · by_cases h : y ∈ holeSet a k
                      · simp [h]
                      · rw [indicator_of_notMem h]; positivity
                    · by_cases h : y ∈ holeSet a (k + 1)
                      · simp [h]
                      · rw [indicator_of_notMem h]; positivity
                  · have hm2 : k + 2 ≤ m := (Finset.mem_Icc.mp hm).1
                    by_cases hy : y ∈ holeSet a m
                    · rw [indicator_of_mem hy]
                      have hi_le : i ≤ 4 ^ m * convDen a (m - 1) := by
                        have h4 : 4 ^ (k + 2) ≤ 4 ^ m :=
                          Nat.pow_le_pow_right (by norm_num : 0 < 4) hm2
                        have hq : convDen a (k + 1) ≤ convDen a (m - 1) :=
                          zM_convDen_mono ha (by omega)
                        exact (lt_trans hiM hMhi).le.trans (Nat.mul_le_mul h4 hq)
                      rcases zM_forward_predecessor ha (by omega) hi_le hy with hx1 | hx2
                      · have he : wx m = (1 : ℝ) / (m : ℝ) := by
                          dsimp [wx]; rw [if_pos (by omega), indicator_of_mem hx1]
                        linarith [hwx_nn (m - 1)]
                      · have he : wx (m - 1) = (1 : ℝ) / ((m - 1 : ℕ) : ℝ) := by
                          dsimp [wx]; rw [if_pos (by omega), indicator_of_mem hx2]
                        have hle_m : (1 : ℝ) / (m : ℝ) ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) :=
                          one_div_le_one_div_of_le
                            (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : m - 1 ≤ m))
                        linarith [hwx_nn m]
                    · rw [indicator_of_notMem hy]
                      exact add_nonneg (hwx_nn m) (hwx_nn (m - 1))
          have hsum_wx1 : (∑ m ∈ Finset.Icc (k + 2) N, wx m) ≤ ∑' j : ℕ, wx (K₁ + j) := by
            have hsm : Summable (fun j : ℕ => wx (K₁ + j)) :=
              hsumm_wx.comp_injective (add_right_injective K₁)
            let F : Finset ℕ := (Finset.Icc (k + 2) N).image (fun m => m - K₁)
            have heqF : (∑ j ∈ F, wx (K₁ + j)) = ∑ m ∈ Finset.Icc (k + 2) N, wx m := by
              rw [Finset.sum_image (f := fun j => wx (K₁ + j)) (g := fun m => m - K₁)
                (fun m₁ h1 m₂ h2 he => by
                  have a1 := (Finset.mem_Icc.mp h1).1
                  have a2 := (Finset.mem_Icc.mp h2).1
                  have he' : m₁ - K₁ = m₂ - K₁ := he; omega)]
              refine Finset.sum_congr rfl fun m hm => ?_
              have a1 := (Finset.mem_Icc.mp hm).1; congr 1; omega
            rw [← heqF]
            exact hsm.sum_le_tsum F (fun j _ => hwx_nn _)
          have hsum_wx2 : (∑ m ∈ Finset.Icc (k + 2) N, wx (m - 1)) ≤ ∑' j : ℕ, wx (K₁ + j) := by
            have hsm : Summable (fun j : ℕ => wx (K₁ + j)) :=
              hsumm_wx.comp_injective (add_right_injective K₁)
            let F : Finset ℕ := (Finset.Icc (k + 2) N).image (fun m => m - 1 - K₁)
            have heqF : (∑ j ∈ F, wx (K₁ + j)) = ∑ m ∈ Finset.Icc (k + 2) N, wx (m - 1) := by
              rw [Finset.sum_image (f := fun j => wx (K₁ + j)) (g := fun m => m - 1 - K₁)
                (fun m₁ h1 m₂ h2 he => by
                  have a1 := (Finset.mem_Icc.mp h1).1
                  have a2 := (Finset.mem_Icc.mp h2).1
                  have he' : m₁ - 1 - K₁ = m₂ - 1 - K₁ := he; omega)]
              refine Finset.sum_congr rfl fun m hm => ?_
              have a1 := (Finset.mem_Icc.mp hm).1; congr 1; omega
            rw [← heqF]
            exact hsm.sum_le_tsum F (fun j _ => hwx_nn _)
          have hk_inv : (1 : ℝ) / (k : ℝ) < η / 8 := by
            have hgt : 8 / η < (k : ℝ) := by
              have hc : 8 / η ≤ (⌈8 / η⌉₊ : ℝ) := Nat.le_ceil _
              have hkn : ⌈8 / η⌉₊ + 1 ≤ k :=
                ((le_max_left _ _).trans (le_max_right _ _)).trans hkK
              have hkr : ((⌈8 / η⌉₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
              push_cast at hkr; linarith
            have hm := (div_lt_iff₀ hη).mp hgt
            rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
            linarith
          have hk1_inv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (k : ℝ) :=
            one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
              (by exact_mod_cast Nat.le_succ k)
          rw [Finset.sum_add_distrib] at hsplit1
          linarith
        have htot_sub : Finset.Icc k₀ N ⊆ Finset.Ico k₀ k ∪ Finset.Icc k N := fun m hm => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
          simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
        calc (∑ m ∈ Finset.Icc k₀ N, (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y)
            ≤ (∑ m ∈ Finset.Ico k₀ k, (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y) +
              (∑ m ∈ Finset.Icc k N, (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y) :=
              (Finset.sum_le_sum_of_subset_of_nonneg htot_sub
                fun _ _ _ => indicator_nonneg (fun _ _ => by positivity) _).trans
                (zM_sum_union_le_real (Finset.Ico k₀ k) (Finset.Icc k N)
                  (fun m => (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y)
                  fun _ => indicator_nonneg (fun _ _ => by positivity) _)
          _ ≤ (Real.sqrt 2 - η) + η / 2 := add_le_add hpre htail
          _ = Real.sqrt 2 - η / 2 := by ring
      have havg_ge : birkhoffAvg α U M x ≤ birkhoffAvg α C M x := by
        rw [zM_birkhoffAvg_eq, zM_birkhoffAvg_eq]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
        by_cases hu : x + i • (α : UnitAddCircle) ∈ U
        · rw [indicator_of_mem hu, indicator_of_mem (hhit_in_C i (Finset.mem_range.mp hi) hu)]
        · rw [indicator_of_notMem hu]; exact indicator_nonneg (fun _ _ => zero_le_one) _
      have hμE1 : (volume E).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (zM_volume_le_one E)
      have hblk := (abs_le.mp (zM_block_to_prefix_avg (zM_convDen_pos ha k)
        ENNReal.toReal_nonneg hμE1 hUcnt x (Nat.succ_pos n))).1
      have herr1 : 30 * (convDen a (k - 1) : ℝ) / (convDen a k : ℝ) ≤ ε / 4 := by
        have hst : (a (k - 1) : ℝ) * (convDen a (k - 1) : ℝ) ≤ (convDen a k : ℝ) := by
          have h1 := zM_convDen_step_ge a (k - 1)
          have he : k - 1 + 1 = k := by omega
          rw [he] at h1; exact_mod_cast h1
        have hqk_p : (0 : ℝ) < (convDen a k : ℝ) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha k))
        have hqk1_p : (0 : ℝ) < (convDen a (k - 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha (k - 1)))
        have hak_ge : 120 / ε ≤ (a (k - 1) : ℝ) := by
          have hkn : ⌈64 / ε⌉₊ + 1 ≤ k :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans hkK
          have hpow : 2 * k ≤ 16 ^ k := by
            clear * -
            induction k with
            | zero => norm_num
            | succ m ih =>
              have h1 : 1 ≤ 16 ^ m := Nat.one_le_pow m 16 (by norm_num)
              rw [pow_succ]; nlinarith
          have ha_k : (2 * (k : ℝ)) ≤ (a (k - 1) : ℝ) := by
            have h1 := ha (k - 1)
            have he : k - 1 + 1 = k := by omega
            rw [he] at h1; exact_mod_cast hpow.trans h1
          have hc : 64 / ε ≤ (⌈64 / ε⌉₊ : ℝ) := Nat.le_ceil _
          have hkr : ((⌈64 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
          push_cast at hkr
          have h64 : 120 / ε ≤ 128 / ε :=
            div_le_div_of_nonneg_right (by norm_num) hε.le
          have h128 : 128 / ε = 2 * (64 / ε) := by ring
          linarith
        have hmul_e : 120 ≤ (a (k - 1) : ℝ) * ε := (div_le_iff₀ hε).mp hak_ge
        rw [div_le_div_iff₀ hqk_p (by norm_num)]
        nlinarith
      have herr2 : (convDen a k : ℝ) / (M : ℝ) ≤ ε / 4 := by
        have hMp : (0 : ℝ) < (M : ℝ) := by positivity
        have hMr : (4 : ℝ) ^ (k + 1) * (convDen a k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMlo
        have h4ge : 4 / ε ≤ (4 : ℝ) ^ (k + 1) := by
          have hkn : ⌈64 / ε⌉₊ + 1 ≤ k :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans hkK
          have hpow : k ≤ 4 ^ (k + 1) :=
            Nat.le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
              ((Nat.pow_le_pow_left (by norm_num) k).trans
                (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
          have hc : 64 / ε ≤ (⌈64 / ε⌉₊ : ℝ) := Nat.le_ceil _
          have hkr : (⌈64 / ε⌉₊ : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
            have h1 : ⌈64 / ε⌉₊ ≤ 4 ^ (k + 1) := (by omega : ⌈64 / ε⌉₊ ≤ k).trans hpow
            exact_mod_cast h1
          have h4_64 : 4 / ε ≤ 64 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
          linarith
        have hmul_e : 4 ≤ (4 : ℝ) ^ (k + 1) * ε := (div_le_iff₀ hε).mp h4ge
        have hqk_p : (0 : ℝ) < (convDen a k : ℝ) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha k))
        rw [div_le_div_iff₀ hMp (by norm_num)]
        nlinarith
      linarith
    have hhigh_ev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        birkhoffAvg α C (n + 1) x ≤ (volume C).toReal + ε := by
      intro ε hε
      by_contra hnot
      have hfreq : ∃ᶠ n : ℕ in atTop, (volume C).toReal + ε < birkhoffAvg α C (n + 1) x :=
        (Filter.not_eventually.mp hnot).mono fun _ h => not_le.mp h
      obtain ⟨φ, hφ, hφgt⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hbdd : ∀ j : ℕ, birkhoffAvg α C (φ j + 1) x ∈ Icc (0 : ℝ) 1 := fun j =>
        zM_birkhoffAvg_bounds α C (Nat.succ_pos _) x
      obtain ⟨y, -, ψ, hψ, hyt⟩ := isCompact_Icc.tendsto_subseq hbdd
      have hyle : y ≤ (volume C).toReal :=
        (zM_spectrum_subset_Icc_of_isClosed (zM_rapidAngle_irrational ha)
          (zM_isClosed_essCore _) ⟨x, φ ∘ ψ, hφ.comp hψ, hyt⟩).2
      have hyge : (volume C).toReal + ε ≤ y :=
        ge_of_tendsto hyt (Eventually.of_forall fun j => (hφgt (ψ j)).le)
      linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine ((hlow_ev (ε / 2) (half_pos hε)).and (hhigh_ev (ε / 2) (half_pos hε))).mono ?_
    intro n ⟨h1, h2⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · intro x hunb n
    rw [zM_birkhoffAvg_eq]
    suffices h0 : ∀ i : ℕ, x + i • (α : UnitAddCircle) ∉ C by
      have hs : (∑ i ∈ Finset.range (n + 1),
          C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))) = 0 :=
        Finset.sum_eq_zero fun i _ => indicator_of_notMem (h0 i) _
      rw [hs, mul_zero]
    intro i hxiC
    have hyR : x + i • (α : UnitAddCircle) ∈ zM_rawHarmonic a k₀ := hsubC hxiC
    set y : UnitAddCircle := x + i • (α : UnitAddCircle)
    let K : ℕ := max (k₀ + 1) (i + 1)
    have hi_lt : i < convDen a K := by
      have hpow : i < 16 ^ K :=
        lt_of_lt_of_le Nat.lt_two_pow_self
          ((Nat.pow_le_pow_left (by norm_num) i).trans
            (Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ K)))
      exact lt_of_lt_of_le hpow (zM_convDen_ge_pow ha K)
    refine hunb ⟨(K : ℝ) + 2 * Real.sqrt 2, fun N => ?_⟩
    have hsubF : Finset.Icc k₀ N ⊆ Finset.Icc k₀ K ∪ Finset.Icc (K + 1) N := fun m hm => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hpre : (∑ m ∈ Finset.Icc k₀ K,
        (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) x) ≤ (K : ℝ) := by
      calc (∑ m ∈ Finset.Icc k₀ K,
              (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) x)
          ≤ ∑ _m ∈ Finset.Icc k₀ K, (1 : ℝ) := Finset.sum_le_sum fun m hm => by
              have hm1 : 1 ≤ m := le_trans hk₀ (Finset.mem_Icc.mp hm).1
              have h1 : (1 : ℝ) / (m : ℝ) ≤ 1 :=
                div_le_one_of_le₀ (by exact_mod_cast hm1) (by positivity)
              by_cases h : x ∈ holeSet a m
              · rw [indicator_of_mem h]; exact h1
              · rw [indicator_of_notMem h]; exact zero_le_one
        _ = ((Finset.Icc k₀ K).card : ℝ) := by simp
        _ ≤ (K : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : K + 1 - k₀ ≤ K)
    have htail : (∑ m ∈ Finset.Icc (K + 1) N,
        (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) x) ≤ 2 * Real.sqrt 2 := by
      have hpt : (∑ m ∈ Finset.Icc (K + 1) N,
          (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) x) ≤
          (∑ m ∈ Finset.Icc (K + 1) N,
            (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y) +
          (∑ m ∈ Finset.Icc (K + 1) N,
            (holeSet a (m - 1)).indicator (fun _ => (1 : ℝ) / ((m - 1 : ℕ) : ℝ)) y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m hm => ?_
        have hmK : K + 1 ≤ m := (Finset.mem_Icc.mp hm).1
        by_cases hxm : x ∈ holeSet a m
        · rw [indicator_of_mem hxm]
          have hxy : y - i • (α : UnitAddCircle) = x := add_sub_cancel_right x _
          have hi_m : i < convDen a (m - 1) :=
            lt_of_lt_of_le hi_lt (zM_convDen_mono ha (by omega))
          rcases zM_backward_predecessor ha (by omega) hi_m (hxy.symm ▸ hxm) with h1 | h2
          · rw [indicator_of_mem h1]
            linarith [indicator_nonneg (s := holeSet a (m - 1))
              (fun _ _ => show (0 : ℝ) ≤ 1 / ((m - 1 : ℕ) : ℝ) by positivity) y]
          · rw [indicator_of_mem h2]
            have hle_m : (1 : ℝ) / (m : ℝ) ≤ 1 / ((m - 1 : ℕ) : ℝ) :=
              one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
                (by exact_mod_cast (by omega : m - 1 ≤ m))
            linarith [indicator_nonneg (s := holeSet a m)
              (fun _ _ => show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity) y]
        · rw [indicator_of_notMem hxm]
          exact add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
            (indicator_nonneg (fun _ _ => by positivity) _)
      have hs1 : (∑ m ∈ Finset.Icc (K + 1) N,
          (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) y) ≤ Real.sqrt 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_left (by omega : k₀ ≤ K + 1))
          fun _ _ _ => indicator_nonneg (fun _ _ => by positivity) _).trans (hyR N)
      have hs2 : (∑ m ∈ Finset.Icc (K + 1) N,
          (holeSet a (m - 1)).indicator (fun _ => (1 : ℝ) / ((m - 1 : ℕ) : ℝ)) y) ≤
          Real.sqrt 2 := by
        let F : Finset ℕ := (Finset.Icc (K + 1) N).image (fun m => m - 1)
        have hFeq : (∑ j ∈ F, (holeSet a j).indicator (fun _ => (1 : ℝ) / (j : ℝ)) y) =
            ∑ m ∈ Finset.Icc (K + 1) N,
              (holeSet a (m - 1)).indicator (fun _ => (1 : ℝ) / ((m - 1 : ℕ) : ℝ)) y :=
          Finset.sum_image (f := fun j => (holeSet a j).indicator (fun _ => (1 : ℝ) / (j : ℝ)) y)
            (g := fun m => m - 1) fun m₁ h1 m₂ h2 he => by
              have a1 := (Finset.mem_Icc.mp h1).1
              have a2 := (Finset.mem_Icc.mp h2).1
              have he' : m₁ - 1 = m₂ - 1 := he; omega
        have hFsub : F ⊆ Finset.Icc k₀ N := fun j hj => by
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← hFeq]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hFsub
          fun _ _ _ => indicator_nonneg (fun _ _ => by positivity) _).trans (hyR N)
      linarith
    calc (∑ m ∈ Finset.Icc k₀ N,
            (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) x)
        ≤ (∑ m ∈ Finset.Icc k₀ K,
            (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) x) +
          (∑ m ∈ Finset.Icc (K + 1) N,
            (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) x) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsubF
            fun _ _ _ => indicator_nonneg (fun _ _ => by positivity) _).trans
            (zM_sum_union_le_real _ _
              (fun m => (holeSet a m).indicator (fun _ => (1 : ℝ) / (m : ℝ)) x)
              fun _ => indicator_nonneg (fun _ _ => by positivity) _)
      _ ≤ (K : ℝ) + 2 * Real.sqrt 2 := add_le_add hpre htail

private theorem zM_harmonic_zero_set_dense {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) :
    Dense {x : UnitAddCircle | Tendsto
      (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
      atTop (nhds 0)} := by
  have hzero_unb : ¬ ∃ B : ℝ, ∀ N : ℕ,
      (∑ k ∈ Finset.Icc k₀ N,
        (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) (0 : UnitAddCircle)) ≤ B := by
    rintro ⟨B, hB⟩
    obtain ⟨s, hs⟩ := zM_harmonic_tail_unbounded k₀ hk₀ B
    have heq : (∑ k ∈ Finset.Icc k₀ (k₀ + s),
        (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) (0 : UnitAddCircle)) =
        ∑ k ∈ Finset.Icc k₀ (k₀ + s), (1 : ℝ) / (k : ℝ) :=
      Finset.sum_congr rfl fun k hk =>
        indicator_of_mem (zM_zero_mem_holeSet ha (le_trans hk₀ (Finset.mem_Icc.mp hk).1)) _
    linarith [hB (k₀ + s)]
  have hzero_all := (zM_harmonic_pointwise ha hk₀).2 0 hzero_unb
  have horb : ∀ r : ℕ, Tendsto
      (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1)
        (r • (rapidAngle a : UnitAddCircle))) atTop (nhds 0) := by
    intro r
    have hall0 : ∀ n : ℕ, birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1)
        (r • (rapidAngle a : UnitAddCircle)) = 0 := fun n => by
      have h0 := hzero_all (r + n)
      rw [zM_birkhoffAvg_eq] at h0 ⊢
      have hpos : (0 : ℝ) < (((r + n + 1 : ℕ) : ℝ))⁻¹ := by positivity
      have hsum0 : (∑ i ∈ Finset.range (r + n + 1),
          (harmonicCantor a k₀).indicator (fun _ => (1 : ℝ))
            (0 + i • (rapidAngle a : UnitAddCircle))) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hpos.ne'
      have hterm0 : ∀ i ∈ Finset.range (n + 1),
          (harmonicCantor a k₀).indicator (fun _ => (1 : ℝ))
            (r • (rapidAngle a : UnitAddCircle) + i • (rapidAngle a : UnitAddCircle)) = 0 := by
        intro i hi
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _)).mp hsum0 (r + i)
          (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        simpa [add_nsmul] using h1
      rw [Finset.sum_eq_zero hterm0, mul_zero]
    simp only [hall0]
    exact tendsto_const_nhds
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x₀, -, rfl⟩ := AddCircle.eq_coe_Ico z
  let Q : ℕ := ⌈2 / ε⌉₊ + 2
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨q, hq1, _, p, hcop, herr⟩ := zM_dirichlet_approx (rapidAngle a) Q hQ1
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hex_r : ∃ r : ℕ,
      (r • (rapidAngle a : UnitAddCircle)) ∈
        (fun t : ℝ => (t : UnitAddCircle)) '' Ico (x₀ - δ) (x₀ + δ) := by
    obtain ⟨q', hqQ, p', hcop', herr'⟩ : ∃ q' : ℕ, ⌈4 / δ⌉₊ + 1 ≤ q' ∧
        ∃ p' : ℤ, Nat.Coprime p'.natAbs q' ∧
          |(q' : ℝ) * rapidAngle a - (p' : ℝ)| < 1 / (q' : ℝ) := by
      let Mq : ℕ := ⌈4 / δ⌉₊ + 1
      let bad : Finset ℕ := Finset.Ico 1 Mq
      have hα := zM_rapidAngle_irrational ha
      have hpos_r : ∀ r : ℕ, 1 ≤ r →
          0 < min (Int.fract ((r : ℝ) * rapidAngle a))
            (1 - Int.fract ((r : ℝ) * rapidAngle a)) := fun r hr => by
        have hne0 : Int.fract ((r : ℝ) * rapidAngle a) ≠ 0 := fun h0 => by
          have he : (r : ℝ) * rapidAngle a = (⌊(r : ℝ) * rapidAngle a⌋ : ℝ) := by
            linarith [Int.floor_add_fract ((r : ℝ) * rapidAngle a)]
          have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact hα ⟨(⌊(r : ℝ) * rapidAngle a⌋ : ℚ) / (r : ℚ), by
            rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_iff hr0]; linarith⟩
        exact lt_min (lt_of_le_of_ne (Int.fract_nonneg _) hne0.symm)
          (sub_pos.mpr (Int.fract_lt_one _))
      have hmin : ∃ η > 0, ∀ r ∈ bad, ∀ pz : ℤ, η ≤ |(r : ℝ) * rapidAngle a - (pz : ℝ)| := by
        by_cases hne : bad.Nonempty
        · let g : ℕ → ℝ := fun r =>
            min (Int.fract ((r : ℝ) * rapidAngle a)) (1 - Int.fract ((r : ℝ) * rapidAngle a))
          obtain ⟨r₀, hr₀, hmr⟩ := bad.exists_min_image g hne
          refine ⟨g r₀, hpos_r r₀ (Finset.mem_Ico.mp hr₀).1, fun r hr pz => (hmr r hr).trans ?_⟩
          set fr : ℝ := Int.fract ((r : ℝ) * rapidAngle a)
          set kz : ℤ := ⌊(r : ℝ) * rapidAngle a⌋ - pz
          have he : (r : ℝ) * rapidAngle a - (pz : ℝ) = (kz : ℝ) + fr := by
            have hfl := Int.floor_add_fract ((r : ℝ) * rapidAngle a)
            have hkz : (kz : ℝ) = (⌊(r : ℝ) * rapidAngle a⌋ : ℝ) - (pz : ℝ) := Int.cast_sub _ _
            rw [hkz]; dsimp [fr]; linarith
          rw [he]
          have hf0 := Int.fract_nonneg ((r : ℝ) * rapidAngle a)
          have hf1 := Int.fract_lt_one ((r : ℝ) * rapidAngle a)
          by_cases hk0 : 0 ≤ kz
          · have hkr : (0 : ℝ) ≤ (kz : ℝ) := by exact_mod_cast hk0
            rw [abs_of_nonneg (by linarith)]; exact (min_le_left _ _).trans (by linarith)
          · have hkr : (kz : ℝ) ≤ -1 := by exact_mod_cast (by omega : kz ≤ -1)
            rw [abs_of_neg (by linarith)]; exact (min_le_right _ _).trans (by linarith)
        · exact ⟨1, one_pos, fun r hr => False.elim (hne ⟨r, hr⟩)⟩
      obtain ⟨η, hη, hηb⟩ := hmin
      let Q₁ : ℕ := max Mq (⌈1 / η⌉₊ + 1)
      obtain ⟨q', hq'1, hq'le, p', hcop', herr'⟩ :=
        zM_dirichlet_approx (rapidAngle a) Q₁ (by omega)
      have hq'ge : Mq ≤ q' := by
        by_contra hlt
        have hge := hηb q' (Finset.mem_Ico.mpr ⟨hq'1, not_le.mp hlt⟩) p'
        have hgt : 1 / η < (Q₁ : ℝ) := lt_of_lt_of_le
          (by linarith [Nat.le_ceil (1 / η)] : 1 / η < (⌈1 / η⌉₊ : ℝ) + 1)
          (by exact_mod_cast le_max_right Mq (⌈1 / η⌉₊ + 1))
        have hlt' : 1 / (Q₁ : ℝ) < η := (div_lt_iff₀ (by positivity)).mpr
          (by have hm := (div_lt_iff₀ hη).mp hgt; linarith)
        linarith
      exact ⟨q', hq'ge, p', hcop', herr'.trans_le (one_div_le_one_div_of_le
        (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hq'le))⟩
    have hcnt := (abs_le.mp (zM_coprime_block_Ico_count (by omega : 1 ≤ q') hcop' herr' 0
      (c := x₀ - δ) (d := x₀ + δ) (by linarith)
      (by have h1 : δ ≤ 1 / 4 := min_le_right _ _; linarith))).1
    have hprod : 4 < (q' : ℝ) * ((x₀ + δ) - (x₀ - δ)) := by
      have hqr : 4 / δ < (q' : ℝ) := by
        have hc : 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := Nat.le_ceil _
        have h1 : ((⌈4 / δ⌉₊ + 1 : ℕ) : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hqQ
        push_cast at h1; linarith
      have hm := (div_lt_iff₀ hδ).mp hqr
      nlinarith
    have hpos_sum : 0 < ∑ i ∈ Finset.range q',
        ((fun t : ℝ => (t : UnitAddCircle)) '' Ico (x₀ - δ) (x₀ + δ)).indicator (fun _ => (1 : ℝ))
          (0 + i • (rapidAngle a : UnitAddCircle)) := by linarith
    by_contra hnone
    have h0 : (∑ i ∈ Finset.range q',
        ((fun t : ℝ => (t : UnitAddCircle)) '' Ico (x₀ - δ) (x₀ + δ)).indicator (fun _ => (1 : ℝ))
          (0 + i • (rapidAngle a : UnitAddCircle))) = 0 :=
      Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hnone ⟨i, by simpa using h⟩) _
    linarith
  obtain ⟨r, t, ⟨ht1, ht2⟩, hteq⟩ := hex_r
  refine ⟨r • (rapidAngle a : UnitAddCircle), horb r, ?_⟩
  rw [← hteq, dist_comm]
  refine lt_of_le_of_lt (zM_dist_coe_le t x₀) ?_
  have hd1 : δ ≤ ε / 2 := min_le_left _ _
  rw [abs_lt]; constructor <;> linarith

private noncomputable def zM_mixWindow (a : ℕ → ℕ) (k : ℕ) : ℝ × ℝ :=
  (-(convErr a k - 4 * convErr a (k + 1)),
   -(convErr a (k + 2) + ((4 ^ (k + 2) + 4 : ℕ) : ℝ) * convErr a (k + 1)))

private theorem zM_mixWindow_spec {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ}
    (_hk : 1 ≤ k) (hodd : k % 2 = 1) :
    -convErr a k < (zM_mixWindow a k).1 ∧
      (zM_mixWindow a k).1 < (zM_mixWindow a k).2 ∧
      (zM_mixWindow a k).2 < 0 ∧
      4 * convErr a (k + 1) < (zM_mixWindow a k).2 - (zM_mixWindow a k).1 ∧
      ∀ u ∈ Icc (zM_mixWindow a k).1 (zM_mixWindow a k).2,
        u ∈ zM_trimBase a (k + 1) ∧
          (u - convErr a (k + 1)) ∈ zM_trimBase a (k + 1) := by
  set p : ℝ × ℝ := zM_mixWindow a k
  have hβk := zM_convErr_pos ha k
  have hβk1 := zM_convErr_pos ha (k + 1)
  have hβk2 := zM_convErr_pos ha (k + 2)
  have hst := zM_convErr_step a (k + 1)
  change convErr a k = _ at hst
  have ha12 : (4 : ℝ) ^ (k + 2) + 13 < (a (k + 1) : ℝ) := by
    have h4 : 16 ≤ 4 ^ (k + 2) := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h16 : 16 ^ (k + 2) = 4 ^ (k + 2) * 4 ^ (k + 2) := by rw [← Nat.mul_pow]
    have hlt : 4 ^ (k + 2) + 13 < a (k + 1) :=
      lt_of_lt_of_le (by rw [h16]; nlinarith) (ha (k + 1))
    exact_mod_cast hlt
  have hmul := mul_lt_mul_of_pos_right ha12 hβk1
  have hdiff : 4 * convErr a (k + 1) < p.2 - p.1 := by
    dsimp [p, zM_mixWindow]; push_cast; linarith
  have hevk1 : ¬ ((k + 1) % 2 = 1) := by omega
  refine ⟨by dsimp [p, zM_mixWindow]; linarith, by linarith,
    by
      have hpos_r : 0 < convErr a (k + 2) + ((4 : ℝ) ^ (k + 2) + 4) * convErr a (k + 1) := by
        positivity
      dsimp [p, zM_mixWindow]; push_cast; linarith,
    hdiff, fun u ⟨hu1, hu2⟩ => ?_⟩
  dsimp [zM_trimBase, zM_lo, zM_hi, zM_prevErr]
  simp only [if_neg hevk1, mem_Icc]
  dsimp [p, zM_mixWindow] at hu1 hu2
  push_cast at hu1 hu2 ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem zM_grid_hit_near {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k : ℕ} (hk : 1 ≤ k)
    (s : ℝ) :
    ∃ r < convDen a k, ∃ m : ℤ,
      s < (r : ℝ) * rapidAngle a - (m : ℝ) ∧
        (r : ℝ) * rapidAngle a - (m : ℝ) < s + zM_prevErr a k + 3 * convErr a k := by
  have hβk := zM_convErr_pos ha k
  have hqk_pos : (0 : ℝ) < (convDen a k : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha k))
  let A : ℤ := ⌈(convDen a k : ℝ) * (s + convErr a k)⌉
  have hA1 : (convDen a k : ℝ) * (s + convErr a k) ≤ (A : ℝ) := Int.le_ceil _
  have hA2 : (A : ℝ) < (convDen a k : ℝ) * (s + convErr a k) + 1 := Int.ceil_lt_add_one _
  have hcop : Nat.Coprime (convNum a k) (convDen a k) := zM_conv_coprime a k
  have hqZ : (0 : ℤ) < (convDen a k : ℤ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha k)
  let f : ℕ → ℕ := fun r => (((r : ℤ) * (convNum a k : ℤ)) % (convDen a k : ℤ)).toNat
  have hfinj : Set.InjOn f (Finset.range (convDen a k)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have e1 := Int.toNat_of_nonneg (Int.emod_nonneg ((r₁ : ℤ) * (convNum a k : ℤ)) hqZ.ne')
    have e2 := Int.toNat_of_nonneg (Int.emod_nonneg ((r₂ : ℤ) * (convNum a k : ℤ)) hqZ.ne')
    have hmod : ((r₁ : ℤ) * (convNum a k : ℤ)) % (convDen a k : ℤ) =
        ((r₂ : ℤ) * (convNum a k : ℤ)) % (convDen a k : ℤ) :=
      e1.symm.trans ((show ((f r₁ : ℕ) : ℤ) = ((f r₂ : ℕ) : ℤ) by exact_mod_cast heq).trans e2)
    have hdvd : (convDen a k : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * (convNum a k : ℤ) := by
      rw [sub_mul]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    have hd1 : convDen a k ∣ (((r₁ : ℤ) - (r₂ : ℤ)).natAbs * convNum a k) := by
      have h1 : convDen a k ∣ (((r₁ : ℤ) - (r₂ : ℤ)) * (convNum a k : ℤ)).natAbs :=
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    rw [mul_comm] at hd1
    have h0 : ((r₁ : ℤ) - (r₂ : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd1) (by omega)
    omega
  have hfmem : ∀ r ∈ Finset.range (convDen a k), f r ∈ Finset.range (convDen a k) := fun r _ => by
    rw [Finset.mem_range]
    have e1 := Int.toNat_of_nonneg (Int.emod_nonneg ((r : ℤ) * (convNum a k : ℤ)) hqZ.ne')
    exact_mod_cast e1.trans_lt (Int.emod_lt_of_pos ((r : ℤ) * (convNum a k : ℤ)) hqZ)
  have hfbij : Finset.image f (Finset.range (convDen a k)) = Finset.range (convDen a k) :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hfmem)
      (by rw [Finset.card_image_of_injOn hfinj])
  let tgt : ℕ := (A % (convDen a k : ℤ)).toNat
  have htgt : tgt ∈ Finset.range (convDen a k) := by
    rw [Finset.mem_range]
    exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg A hqZ.ne')).trans_lt
      (Int.emod_lt_of_pos A hqZ)
  obtain ⟨r, hrR, hfr⟩ := Finset.mem_image.mp (hfbij.symm ▸ htgt)
  have hrlt : r < convDen a k := Finset.mem_range.mp hrR
  have hmodA : ((r : ℤ) * (convNum a k : ℤ) - A) % (convDen a k : ℤ) = 0 := by
    have e1 := Int.toNat_of_nonneg (Int.emod_nonneg ((r : ℤ) * (convNum a k : ℤ)) hqZ.ne')
    have e2 := Int.toNat_of_nonneg (Int.emod_nonneg A hqZ.ne')
    have heq : ((r : ℤ) * (convNum a k : ℤ)) % (convDen a k : ℤ) = A % (convDen a k : ℤ) :=
      e1.symm.trans ((show ((f r : ℕ) : ℤ) = ((tgt : ℕ) : ℤ) by exact_mod_cast hfr).trans e2)
    rw [Int.sub_emod, heq, sub_self, Int.zero_emod]
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hmodA
  have hrp : (r : ℝ) * (convNum a k : ℝ) / (convDen a k : ℝ) - (m : ℝ) =
      (A : ℝ) / (convDen a k : ℝ) := by
    have hmr : (r : ℝ) * (convNum a k : ℝ) - (A : ℝ) = (convDen a k : ℝ) * (m : ℝ) := by
      exact_mod_cast hm
    field_simp; linarith
  have hpert : |(r : ℝ) * rapidAngle a - (r : ℝ) * (convNum a k : ℝ) / (convDen a k : ℝ)| <
      convErr a k := by
    have hid : (r : ℝ) * rapidAngle a - (r : ℝ) * (convNum a k : ℝ) / (convDen a k : ℝ) =
        ((r : ℝ) / (convDen a k : ℝ)) *
          ((convDen a k : ℝ) * rapidAngle a - (convNum a k : ℝ)) := by field_simp
    rw [hid, abs_mul, zM_convErr_abs ha k, abs_of_nonneg (by positivity)]
    have hlt1 : (r : ℝ) / (convDen a k : ℝ) < 1 :=
      (div_lt_one hqk_pos).mpr (by exact_mod_cast hrlt)
    nlinarith
  have hinv_qk : 1 / (convDen a k : ℝ) ≤ zM_prevErr a k + convErr a k := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
    have hcons := zM_convErr_conservation a n
    have hqle : (convDen a n : ℝ) ≤ (convDen a (n + 1) : ℝ) := by
      exact_mod_cast zM_convDen_mono ha (Nat.le_succ n)
    rw [div_le_iff₀ hqk_pos]
    change 1 ≤ (convErr a n + convErr a (n + 1)) * (convDen a (n + 1) : ℝ)
    nlinarith
  have hAd1 : s + convErr a k ≤ (A : ℝ) / (convDen a k : ℝ) :=
    (le_div_iff₀ hqk_pos).mpr (by linarith)
  have hAd2 : (A : ℝ) / (convDen a k : ℝ) < s + convErr a k + 1 / (convDen a k : ℝ) := by
    rw [div_lt_iff₀ hqk_pos]
    have hexp : (s + convErr a k + 1 / (convDen a k : ℝ)) * (convDen a k : ℝ) =
        (convDen a k : ℝ) * (s + convErr a k) + 1 := by field_simp
    linarith
  have hpb := abs_lt.mp hpert
  exact ⟨r, hrlt, m, by linarith, by linarith⟩

private theorem zM_mix_nested_point {a : ℕ → ℕ} (ha : IsRapidQuotients a) {kstart : ℕ}
    (hk0_odd : kstart % 2 = 1) (hk0_ge3 : 3 ≤ kstart) :
    ∃ (x : UnitAddCircle) (i0 : ℕ → ℕ),
      ∀ j : ℕ,
        let k : ℕ := kstart + 2 * j
        (4 ^ (k + 1) + 4) * convDen a k < i0 j ∧
          i0 j ≤ (4 ^ (k + 1) + 5) * convDen a k ∧
          i0 j < convDen a (k + 1) ∧
          ∃ u ∈ Icc (zM_mixWindow a k).1 (zM_mixWindow a k).2,
            x = (((u - (i0 j : ℝ) * rapidAngle a : ℝ) : UnitAddCircle)) := by
  let kseq : ℕ → ℕ := fun j => kstart + 2 * j
  have hk_odd : ∀ j : ℕ, kseq j % 2 = 1 := fun j => by dsimp [kseq]; omega
  have hk_ge3 : ∀ j : ℕ, 3 ≤ kseq j := fun j => by dsimp [kseq]; omega
  have hmw : ∀ j : ℕ,
      -convErr a (kseq j) < (zM_mixWindow a (kseq j)).1 ∧
        (zM_mixWindow a (kseq j)).1 < (zM_mixWindow a (kseq j)).2 ∧
        (zM_mixWindow a (kseq j)).2 < 0 ∧
        4 * convErr a (kseq j + 1) <
          (zM_mixWindow a (kseq j)).2 - (zM_mixWindow a (kseq j)).1 ∧
        ∀ u ∈ Icc (zM_mixWindow a (kseq j)).1 (zM_mixWindow a (kseq j)).2,
          u ∈ zM_trimBase a (kseq j + 1) ∧
            (u - convErr a (kseq j + 1)) ∈ zM_trimBase a (kseq j + 1) :=
    fun j => zM_mixWindow_spec ha (le_trans (by norm_num : 1 ≤ 3) (hk_ge3 j)) (hk_odd j)
  let ibase : ℕ → ℕ := fun k => (4 ^ (k + 1) + 5) * convDen a k
  have hnest_step : ∀ (j : ℕ) (p : ℝ × ℝ),
      p.2 - p.1 = (zM_mixWindow a (kseq j)).2 - (zM_mixWindow a (kseq j)).1 →
      ∃ st : (ℝ × ℝ) × ℕ,
        st.2 < convDen a (kseq (j + 1)) ∧
        p.1 ≤ st.1.1 ∧ st.1.2 ≤ p.2 ∧
        st.1.2 - st.1.1 =
          (zM_mixWindow a (kseq (j + 1))).2 - (zM_mixWindow a (kseq (j + 1))).1 ∧
        ∀ t ∈ Icc st.1.1 st.1.2,
          ∃ u ∈ Icc (zM_mixWindow a (kseq (j + 1))).1 (zM_mixWindow a (kseq (j + 1))).2,
            (t : UnitAddCircle) =
              (((u - ((ibase (kseq (j + 1)) - st.2 : ℕ) : ℝ) * rapidAngle a : ℝ) :
                UnitAddCircle)) := by
    intro j p hplen
    set k : ℕ := kseq j
    set k' : ℕ := kseq (j + 1)
    have hk'eq : k' = k + 2 := by dsimp [k, k', kseq]; omega
    have hwj := hmw j
    have hwj' := hmw (j + 1)
    set v₁ : ℝ := (zM_mixWindow a k').1
    set v₂ : ℝ := (zM_mixWindow a k').2
    obtain ⟨r₀, hr₀, mz, htr1, htr2⟩ := zM_grid_hit_near ha
      (le_trans (by norm_num : 1 ≤ 3) (hk_ge3 (j + 1)))
      (p.1 + (ibase k' : ℝ) * rapidAngle a - v₁)
    have hib_ge : r₀ ≤ ibase k' := hr₀.le.trans (by
      dsimp [ibase]; exact Nat.le_mul_of_pos_left _ (by positivity))
    let i0' : ℕ := ibase k' - r₀
    let c' : ℝ := v₁ - (i0' : ℝ) * rapidAngle a - (mz : ℝ)
    let d' : ℝ := v₂ - (i0' : ℝ) * rapidAngle a - (mz : ℝ)
    have hc'_eq : c' = v₁ - (ibase k' : ℝ) * rapidAngle a +
        ((r₀ : ℝ) * rapidAngle a - (mz : ℝ)) := by
      dsimp [c', i0']; rw [Nat.cast_sub hib_ge]; ring
    have hprev_k' : zM_prevErr a k' = convErr a (k + 1) := by rw [hk'eq]; rfl
    have hβ_small : 4 * convErr a k' < convErr a (k + 1) := by
      have h1 := (zM_convErr_ratio ha k').1
      have ha16 : (16 : ℝ) ≤ (a k' : ℝ) := by exact_mod_cast zM_a_ge_16 ha k'
      rw [hprev_k'] at h1; nlinarith [zM_convErr_pos ha k']
    have hvlen : v₂ - v₁ < convErr a k' := by linarith [hwj'.1, hwj'.2.2.1]
    refine ⟨((c', d'), r₀), hr₀, by linarith, ?_, by dsimp [c', d']; ring, ?_⟩
    · have hd' : d' = c' + (v₂ - v₁) := by dsimp [c', d']; ring
      rw [hprev_k'] at htr2; linarith [hwj.2.2.2.1]
    · intro t ⟨ht1, ht2⟩
      refine ⟨t + (i0' : ℝ) * rapidAngle a + (mz : ℝ),
        ⟨by dsimp [c'] at ht1; linarith, by dsimp [d'] at ht2; linarith⟩, ?_⟩
      refine (zM_coe_eq_iff _ _).mpr ⟨-mz, ?_⟩
      push_cast; ring
  let chooseStep : ℕ → ℝ × ℝ → (ℝ × ℝ) × ℕ := fun j p =>
    @dite ((ℝ × ℝ) × ℕ)
      (p.2 - p.1 = (zM_mixWindow a (kseq j)).2 - (zM_mixWindow a (kseq j)).1)
      (Classical.propDecidable _)
      (fun h => Classical.choose (hnest_step j p h))
      (fun _ => ((0, 0), 0))
  let initJ : ℝ × ℝ :=
    ((zM_mixWindow a (kseq 0)).1 - (ibase (kseq 0) : ℝ) * rapidAngle a,
     (zM_mixWindow a (kseq 0)).2 - (ibase (kseq 0) : ℝ) * rapidAngle a)
  let state : ℕ → (ℝ × ℝ) × ℕ := fun j =>
    Nat.rec (initJ, 0) (fun m prev => chooseStep m prev.1) j
  have hstate_spec : ∀ j : ℕ,
      (state j).2 < convDen a (kseq j) ∧
      (state j).1.2 - (state j).1.1 =
        (zM_mixWindow a (kseq j)).2 - (zM_mixWindow a (kseq j)).1 ∧
      (∀ t ∈ Icc (state j).1.1 (state j).1.2,
        ∃ u ∈ Icc (zM_mixWindow a (kseq j)).1 (zM_mixWindow a (kseq j)).2,
          (t : UnitAddCircle) =
            (((u - ((ibase (kseq j) - (state j).2 : ℕ) : ℝ) * rapidAngle a : ℝ) :
              UnitAddCircle))) ∧
      Icc (state (j + 1)).1.1 (state (j + 1)).1.2 ⊆ Icc (state j).1.1 (state j).1.2 := by
    intro j
    have hmain : (state j).2 < convDen a (kseq j) ∧
        (state j).1.2 - (state j).1.1 =
          (zM_mixWindow a (kseq j)).2 - (zM_mixWindow a (kseq j)).1 ∧
        (∀ t ∈ Icc (state j).1.1 (state j).1.2,
          ∃ u ∈ Icc (zM_mixWindow a (kseq j)).1 (zM_mixWindow a (kseq j)).2,
            (t : UnitAddCircle) =
              (((u - ((ibase (kseq j) - (state j).2 : ℕ) : ℝ) * rapidAngle a : ℝ) :
                UnitAddCircle))) := by
      induction j with
      | zero =>
        refine ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha _),
          by dsimp [state, initJ]; ring, fun t ⟨ht1, ht2⟩ => ?_⟩
        refine ⟨t + (ibase (kseq 0) : ℝ) * rapidAngle a,
          ⟨by dsimp [state, initJ] at ht1; linarith, by dsimp [state, initJ] at ht2; linarith⟩, ?_⟩
        simp [state]
      | succ m ih =>
        have hstep : state (m + 1) = Classical.choose (hnest_step m (state m).1 ih.2.1) := by
          change chooseStep m (state m).1 = _
          dsimp [chooseStep]
          rw [@dif_pos _ (Classical.propDecidable _) ih.2.1]
        have hsp := Classical.choose_spec (hnest_step m (state m).1 ih.2.1)
        rw [← hstep] at hsp
        exact ⟨hsp.1, hsp.2.2.2.1, hsp.2.2.2.2⟩
    have hstep1 : state (j + 1) = Classical.choose (hnest_step j (state j).1 hmain.2.1) := by
      change chooseStep j (state j).1 = _
      dsimp [chooseStep]
      rw [@dif_pos _ (Classical.propDecidable _) hmain.2.1]
    have hsp1 := Classical.choose_spec (hnest_step j (state j).1 hmain.2.1)
    rw [← hstep1] at hsp1
    exact ⟨hmain.1, hmain.2.1, hmain.2.2,
      fun t ⟨h1, h2⟩ => ⟨hsp1.2.1.trans h1, h2.trans hsp1.2.2.1⟩⟩
  have hanti_J : Antitone (fun j : ℕ => Icc (state j).1.1 (state j).1.2) :=
    antitone_nat_of_succ_le fun j => (hstate_spec j).2.2.2
  have hlo_mono : Monotone (fun j : ℕ => (state j).1.1) := fun i j hij => by
    have hne : (state j).1.1 ≤ (state j).1.2 := by
      have hlen := (hstate_spec j).2.1
      have hw := (hmw j).2.1
      linarith
    exact (hanti_J hij ⟨le_rfl, hne⟩).1
  have hlo_bdd : BddAbove (range fun j : ℕ => (state j).1.1) := ⟨(state 0).1.2, by
    rintro _ ⟨j, rfl⟩
    have hne : (state j).1.1 ≤ (state j).1.2 := by
      have hlen := (hstate_spec j).2.1
      have hw := (hmw j).2.1
      linarith
    exact (hanti_J (Nat.zero_le j) ⟨le_rfl, hne⟩).2⟩
  let x₀ : ℝ := ⨆ j : ℕ, (state j).1.1
  have hx₀_mem : ∀ j : ℕ, x₀ ∈ Icc (state j).1.1 (state j).1.2 := fun j =>
    isClosed_Icc.mem_of_tendsto (tendsto_atTop_ciSup hlo_mono hlo_bdd)
      (eventually_atTop.mpr ⟨j, fun m hjm => by
        have hne : (state m).1.1 ≤ (state m).1.2 := by
          have hlen := (hstate_spec m).2.1
          have hw := (hmw m).2.1
          linarith
        exact hanti_J hjm ⟨le_rfl, hne⟩⟩)
  let x : UnitAddCircle := (x₀ : UnitAddCircle)
  let i0 : ℕ → ℕ := fun j => ibase (kseq j) - (state j).2
  have hi0_bounds : ∀ j : ℕ,
      (4 ^ (kseq j + 1) + 4) * convDen a (kseq j) < i0 j ∧
        i0 j ≤ (4 ^ (kseq j + 1) + 5) * convDen a (kseq j) ∧
        i0 j < convDen a (kseq j + 1) := fun j => by
    have hr := (hstate_spec j).1
    have h4 : 4 ^ (kseq j + 1) + 5 < a (kseq j) := by
      have hk := hk_ge3 j
      have h1 : 16 ≤ 4 ^ (kseq j + 1) := by
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ 4 ^ (kseq j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h16 : 16 ^ (kseq j + 1) = 4 ^ (kseq j + 1) * 4 ^ (kseq j + 1) := by
        rw [← Nat.mul_pow]
      exact lt_of_lt_of_le (by rw [h16]; nlinarith) (ha (kseq j))
    have hlt_q1 : (4 ^ (kseq j + 1) + 5) * convDen a (kseq j) < convDen a (kseq j + 1) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h4 (by linarith [zM_convDen_pos ha (kseq j)]))
        (zM_convDen_step_ge a (kseq j))
    have hadd : (4 ^ (kseq j + 1) + 5) * convDen a (kseq j) =
        (4 ^ (kseq j + 1) + 4) * convDen a (kseq j) + convDen a (kseq j) := by ring
    dsimp [i0, ibase]; exact ⟨by omega, by omega, by omega⟩
  exact ⟨x, i0, fun j => ⟨(hi0_bounds j).1, (hi0_bounds j).2.1, (hi0_bounds j).2.2,
    (hstate_spec j).2.2.1 x₀ (hx₀_mem j)⟩⟩

private theorem zM_mix_orbit_phases {a : ℕ → ℕ} (ha : IsRapidQuotients a) {kstart : ℕ}
    (hk0_odd : kstart % 2 = 1) (hk0_ge3 : 3 ≤ kstart) {x : UnitAddCircle} {i0 : ℕ → ℕ}
    (hpt : ∀ j : ℕ,
      let k : ℕ := kstart + 2 * j
      (4 ^ (k + 1) + 4) * convDen a k < i0 j ∧
        i0 j ≤ (4 ^ (k + 1) + 5) * convDen a k ∧
        i0 j < convDen a (k + 1) ∧
        ∃ u ∈ Icc (zM_mixWindow a k).1 (zM_mixWindow a k).2,
          x = (((u - (i0 j : ℝ) * rapidAngle a : ℝ) : UnitAddCircle))) :
    ∀ j : ℕ,
      let k : ℕ := kstart + 2 * j
      let S : ℕ := (4 ^ (k + 1) + 1) * convDen a k
      (∀ i ∈ Finset.Ico (i0 j - S) (i0 j),
        x + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a k ∧
          ∀ m ≥ k + 1, x + i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a m) ∧
      (∀ i ∈ Finset.Ico (i0 j + 3 * convDen a k) ((a k - 1) * convDen a k),
        ∀ m ≥ k, x + i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a m) := by
  let kseq : ℕ → ℕ := fun j => kstart + 2 * j
  have hk_odd : ∀ j : ℕ, kseq j % 2 = 1 := fun j => by dsimp [kseq]; omega
  have hk_ge3 : ∀ j : ℕ, 3 ≤ kseq j := fun j => by dsimp [kseq]; omega
  have hmw : ∀ j : ℕ,
      -convErr a (kseq j) < (zM_mixWindow a (kseq j)).1 ∧
        (zM_mixWindow a (kseq j)).1 < (zM_mixWindow a (kseq j)).2 ∧
        (zM_mixWindow a (kseq j)).2 < 0 ∧
        4 * convErr a (kseq j + 1) <
          (zM_mixWindow a (kseq j)).2 - (zM_mixWindow a (kseq j)).1 ∧
        ∀ u ∈ Icc (zM_mixWindow a (kseq j)).1 (zM_mixWindow a (kseq j)).2,
          u ∈ zM_trimBase a (kseq j + 1) ∧
            (u - convErr a (kseq j + 1)) ∈ zM_trimBase a (kseq j + 1) :=
    fun j => zM_mixWindow_spec ha (le_trans (by norm_num : 1 ≤ 3) (hk_ge3 j)) (hk_odd j)
  have hlevel_k1 : ∀ (j i : ℕ), i < convDen a (kseq j + 1) →
      x + i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a (kseq j + 1) := by
    intro j i hi
    obtain ⟨-, -, hi0_lt, u, huW, hxu⟩ := hpt j
    obtain ⟨huT, huTsub⟩ := (hmw j).2.2.2.2 u huW
    rw [hxu, zM_coe_add_nsmul]
    by_cases hge : i0 j ≤ i
    · refine mem_iUnion₂.mpr ⟨i - i0 j, Finset.mem_range.mpr (by omega),
        u + ((i - i0 j : ℕ) : ℝ) * rapidAngle a, ⟨u, huT, rfl⟩, ?_⟩
      congr 1; rw [Nat.cast_sub hge]; ring
    · let r' : ℕ := convDen a (kseq j + 1) + i - i0 j
      have hr' : r' < convDen a (kseq j + 1) := by
        change i0 j < convDen a (kseq j + 1) at hi0_lt; dsimp [r']; omega
      have hsk1 := zM_signed_convErr a (kseq j + 1)
      have hevk1 : ¬ ((kseq j + 1) % 2 = 1) := by have := hk_odd j; omega
      rw [if_neg hevk1] at hsk1
      refine mem_iUnion₂.mpr ⟨r', Finset.mem_range.mpr hr',
        (u - convErr a (kseq j + 1)) + (r' : ℝ) * rapidAngle a,
        ⟨u - convErr a (kseq j + 1), huTsub, rfl⟩,
        (zM_coe_eq_iff _ _).mpr ⟨(convNum a (kseq j + 1) : ℤ), ?_⟩⟩
      have hr'r : (r' : ℝ) = (convDen a (kseq j + 1) : ℝ) + (i : ℝ) - (i0 j : ℝ) := by
        change i0 j < convDen a (kseq j + 1) at hi0_lt
        dsimp [r']; rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [hr'r]; push_cast; linarith
  have hlevel_k_small : ∀ (j i : ℕ), i < convDen a (kseq j) →
      x + i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a (kseq j) := by
    intro j i hi
    let k : ℕ := kseq j
    have hi' : i < convDen a k := hi
    obtain ⟨hi0_lo, hi0_hi, -, u, huW, hxu⟩ :
        (4 ^ (k + 1) + 4) * convDen a k < i0 j ∧ i0 j ≤ (4 ^ (k + 1) + 5) * convDen a k ∧
          i0 j < convDen a (k + 1) ∧ ∃ u ∈ Icc (zM_mixWindow a k).1 (zM_mixWindow a k).2,
            x = (((u - (i0 j : ℝ) * rapidAngle a : ℝ) : UnitAddCircle)) := hpt j
    have hws := hmw j
    have hu1 : -convErr a k < u := lt_of_lt_of_le hws.1 huW.1
    have hu2 : u < 0 := lt_of_le_of_lt huW.2 hws.2.2.1
    have hqk1 : 1 ≤ convDen a k := zM_convDen_pos ha k
    let s : ℕ := i0 j - i
    have hs_lo : (4 ^ (k + 1) + 3) * convDen a k < s := by
      have h1 : (4 ^ (k + 1) + 4) * convDen a k =
          (4 ^ (k + 1) + 3) * convDen a k + convDen a k := by ring
      dsimp [s]; omega
    have hs_hi : s ≤ (4 ^ (k + 1) + 5) * convDen a k := by dsimp [s]; omega
    let d : ℕ := (s - 1) / convDen a k + 1
    let rem : ℕ := (s - 1) % convDen a k
    have hrem_lt : rem < convDen a k := Nat.mod_lt _ (by omega)
    let r : ℕ := convDen a k - 1 - rem
    have hr_lt : r < convDen a k := by omega
    have hsr : d * convDen a k = s + r := by
      have hdiv : ((s - 1) / convDen a k) * convDen a k + rem = s - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (s - 1) (convDen a k)
      dsimp [d, r]; rw [Nat.add_mul, one_mul]; omega
    have hd_lo : 4 ^ (k + 1) + 4 ≤ d := by
      by_contra hlt
      have h1 : d * convDen a k ≤ (4 ^ (k + 1) + 3) * convDen a k :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hd_hi : d ≤ 4 ^ (k + 1) + 5 := by
      by_contra hgt
      have h1 : (4 ^ (k + 1) + 6) * convDen a k ≤ d * convDen a k :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (4 ^ (k + 1) + 6) * convDen a k =
          (4 ^ (k + 1) + 5) * convDen a k + convDen a k := by ring
      omega
    have hsk := zM_signed_convErr a k
    rw [if_pos (hk_odd j)] at hsk
    rw [hxu, zM_coe_add_nsmul]
    refine mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr_lt,
      (u + (d : ℝ) * convErr a k) + (r : ℝ) * rapidAngle a,
      ⟨u + (d : ℝ) * convErr a k, ?_, rfl⟩,
      (zM_coe_eq_iff _ _).mpr ⟨(d : ℤ) * (convNum a k : ℤ), ?_⟩⟩
    · dsimp [zM_trimBase, zM_lo, zM_hi]
      rw [if_pos (hk_odd j)]
      have hβk := zM_convErr_pos ha k
      have hβk1_lt : convErr a (k + 1) < convErr a k := by
        have h1 := (zM_convErr_ratio ha (k + 1)).1
        have ha16 : (16 : ℝ) ≤ (a (k + 1) : ℝ) := by exact_mod_cast zM_a_ge_16 ha (k + 1)
        change _ < convErr a k at h1; nlinarith [zM_convErr_pos ha (k + 1)]
      have hdr1 : ((4 : ℝ) ^ (k + 1) + 4) * convErr a k ≤ (d : ℝ) * convErr a k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd_lo) hβk.le
      have hdr2 : (d : ℝ) * convErr a k ≤ ((4 : ℝ) ^ (k + 1) + 5) * convErr a k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd_hi) hβk.le
      have ha8 : ((4 : ℝ) ^ (k + 1) + 7) * convErr a k < zM_prevErr a k := by
        have h4 : 16 ≤ 4 ^ (k + 1) := by
          calc 16 = 4 ^ 2 := by norm_num
            _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by have := hk_ge3 j; omega)
        have h16 : 16 ^ (k + 1) = 4 ^ (k + 1) * 4 ^ (k + 1) := by rw [← Nat.mul_pow]
        have halt : (4 : ℝ) ^ (k + 1) + 7 < (a k : ℝ) := by
          exact_mod_cast lt_of_lt_of_le (by rw [h16]; nlinarith) (ha k)
        exact (mul_lt_mul_of_pos_right halt hβk).trans (zM_convErr_ratio ha k).1
      push_cast; exact ⟨by linarith, by linarith⟩
    · have hs_cast : (s : ℝ) = (i0 j : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
      have hsr_cast : (d : ℝ) * (convDen a k : ℝ) = (s : ℝ) + (r : ℝ) := by exact_mod_cast hsr
      have hmul : (d : ℝ) * ((convDen a k : ℝ) * rapidAngle a - (convNum a k : ℝ)) =
          -(d : ℝ) * convErr a k := by rw [hsk]; ring
      have hmul2 : ((d : ℝ) * (convDen a k : ℝ)) * rapidAngle a =
          ((i0 j : ℝ) - (i : ℝ) + (r : ℝ)) * rapidAngle a := by rw [hsr_cast, hs_cast]
      push_cast; linarith
  have hi0_tail : ∀ (j m : ℕ), kseq j + 1 ≤ m →
      x + i0 j • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a m := by
    intro j m hm
    rcases eq_or_lt_of_le hm with hmeq | hgt
    · rw [← hmeq]; exact hlevel_k1 j (i0 j) (hpt j).2.2.1
    · let l : ℕ := j + 1 + (m - (kseq j + 2)) / 2
      have hkl : m = kseq l ∨ m = kseq l + 1 := by
        have hq : 2 * ((m - (kseq j + 2)) / 2) + (m - (kseq j + 2)) % 2 = m - (kseq j + 2) :=
          Nat.div_add_mod _ 2
        have hlj : kseq l = kseq j + 2 + 2 * ((m - (kseq j + 2)) / 2) := by
          dsimp [kseq, l]; ring
        omega
      have hjl : kseq j + 1 ≤ kseq l := by
        have hlj : kseq l = kseq j + 2 + 2 * ((m - (kseq j + 2)) / 2) := by
          dsimp [kseq, l]; ring
        omega
      have hi0_kl : i0 j < convDen a (kseq l) :=
        lt_of_lt_of_le (hpt j).2.2.1 (zM_convDen_mono ha hjl)
      rcases hkl with hmeq | hmeq
      · rw [hmeq]; exact hlevel_k_small l (i0 j) hi0_kl
      · rw [hmeq]; exact hlevel_k1 l (i0 j)
          (lt_of_lt_of_le hi0_kl (zM_convDen_mono ha (Nat.le_succ _)))
  have htrim_sub : ∀ m : ℕ, zM_trimThick a m ⊆ thickSet a m := by
    intro m z hz
    obtain ⟨r, hrR, _, ⟨u, huT, rfl⟩, rfl⟩ := mem_iUnion₂.mp hz
    have hβ := zM_convErr_pos ha m
    refine mem_iUnion₂.mpr ⟨r, hrR, u + (r : ℝ) * rapidAngle a, ⟨u, ?_, rfl⟩, rfl⟩
    rw [zM_baseThick_eq]; dsimp [zM_trimBase] at huT
    by_cases hodd : m % 2 = 1 <;> simp only [hodd, ↓reduceIte, mem_Icc] at huT ⊢ <;>
      exact ⟨by linarith, by linarith⟩
  have hall_tail : ∀ (j i m : ℕ), i < convDen a (kseq j + 1) → kseq j + 1 ≤ m →
      x + i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a m := by
    intro j i m hi hm
    rcases eq_or_lt_of_le hm with hmeq | hgt
    · rw [← hmeq]; exact hlevel_k1 j i hi
    · set y : UnitAddCircle := x + i0 j • (rapidAngle a : UnitAddCircle)
      have hym : y ∈ zM_trimThick a m := hi0_tail j m hm
      have hym1 : y ∈ thickSet a (m - 1) := htrim_sub _ (hi0_tail j (m - 1) (by omega))
      by_cases hge : i0 j ≤ i
      · have hstep_le : i - i0 j ≤ 4 ^ m * convDen a (m - 1) := by
          have h1 : i - i0 j < convDen a (kseq j + 1) := by omega
          have h2 : convDen a (kseq j + 1) ≤ convDen a (m - 1) :=
            zM_convDen_mono ha (by omega)
          have h3 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
          exact h1.le.trans (h2.trans (by simpa using Nat.mul_le_mul_right (convDen a (m - 1)) h3))
        have hres := (zM_forward_thick_step ha (by omega) hstep_le hym1).2 hym
        have heq : y + (i - i0 j) • (rapidAngle a : UnitAddCircle) =
            x + i • (rapidAngle a : UnitAddCircle) := by
          dsimp [y]; rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' hge]
        rwa [heq] at hres
      · have hi0q : i0 j < convDen a (kseq j + 1) := (hpt j).2.2.1
        have hstep_lt : i0 j - i < convDen a (m - 1) :=
          lt_of_lt_of_le (by omega)
            (zM_convDen_mono ha (show kseq j + 1 ≤ m - 1 by omega))
        have hres := (zM_backward_thick_step ha (by omega) hstep_lt hym1).2 hym
        have heq : y - (i0 j - i) • (rapidAngle a : UnitAddCircle) =
            x + i • (rapidAngle a : UnitAddCircle) := by
          have h1 : i0 j = i + (i0 j - i) := by omega
          calc y - (i0 j - i) • (rapidAngle a : UnitAddCircle)
              = x + (i + (i0 j - i)) • (rapidAngle a : UnitAddCircle) -
                  (i0 j - i) • (rapidAngle a : UnitAddCircle) := by
                change x + i0 j • _ - _ = _; rw [← h1]
            _ = x + i • (rapidAngle a : UnitAddCircle) := by
                rw [add_nsmul, ← add_assoc, add_sub_cancel_right]
        rwa [heq] at hres
  intro j
  let k : ℕ := kseq j
  let S : ℕ := (4 ^ (k + 1) + 1) * convDen a k
  obtain ⟨hi0_lo, hi0_hi, hi0_q1, u, huW, hxu⟩ :
      (4 ^ (k + 1) + 4) * convDen a k < i0 j ∧ i0 j ≤ (4 ^ (k + 1) + 5) * convDen a k ∧
        i0 j < convDen a (k + 1) ∧ ∃ u ∈ Icc (zM_mixWindow a k).1 (zM_mixWindow a k).2,
          x = (((u - (i0 j : ℝ) * rapidAngle a : ℝ) : UnitAddCircle)) := hpt j
  have hws := hmw j
  have hu1 : -convErr a k < u := lt_of_lt_of_le hws.1 huW.1
  have hu2 : u < 0 := lt_of_le_of_lt huW.2 hws.2.2.1
  have hqk1 : 1 ≤ convDen a k := zM_convDen_pos ha k
  refine ⟨fun i hiI => ?_, fun i hiI m hm => ?_⟩
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hiI
    have hi1' : i0 j - S ≤ i := hi1
    have hi_lt_qk1 : i < convDen a (k + 1) := lt_trans hi2 hi0_q1
    refine ⟨?_, fun m hm => hall_tail j i m hi_lt_qk1 hm⟩
    let s : ℕ := i0 j - i
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hs2 : s ≤ S := by dsimp [s]; omega
    let d : ℕ := (s - 1) / convDen a k + 1
    let rem : ℕ := (s - 1) % convDen a k
    have hrem_lt : rem < convDen a k := Nat.mod_lt _ (by omega)
    let r : ℕ := convDen a k - 1 - rem
    have hr_lt : r < convDen a k := by dsimp [r]; omega
    have hsr : d * convDen a k = s + r := by
      have hdiv : ((s - 1) / convDen a k) * convDen a k + rem = s - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (s - 1) (convDen a k)
      have hrd : rem + r = convDen a k - 1 := by dsimp [r]; omega
      change ((s - 1) / convDen a k + 1) * convDen a k = s + r
      rw [Nat.add_mul, one_mul]; omega
    have hd1 : 1 ≤ d := Nat.succ_pos _
    have hd2 : d ≤ 4 ^ (k + 1) + 1 := by
      by_contra hgt
      have h1 : (4 ^ (k + 1) + 2) * convDen a k ≤ d * convDen a k :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (4 ^ (k + 1) + 2) * convDen a k = S + convDen a k := by dsimp [S]; ring
      omega
    have hsk := zM_signed_convErr a k
    rw [if_pos (hk_odd j)] at hsk
    have hxeq : x + i • (rapidAngle a : UnitAddCircle) =
        ((((u + (d : ℝ) * convErr a k) + (r : ℝ) * rapidAngle a : ℝ) : UnitAddCircle)) := by
      rw [hxu, zM_coe_add_nsmul]
      refine (zM_coe_eq_iff _ _).mpr ⟨-(d : ℤ) * (convNum a k : ℤ), ?_⟩
      have hsc : (s : ℝ) = (i0 j : ℝ) - (i : ℝ) := Nat.cast_sub hi2.le
      have hsrc : (d : ℝ) * (convDen a k : ℝ) = (s : ℝ) + (r : ℝ) := by exact_mod_cast hsr
      have hm : (d : ℝ) * ((convDen a k : ℝ) * rapidAngle a - (convNum a k : ℝ)) =
          -(d : ℝ) * convErr a k := by rw [hsk]; ring
      have hm2 : ((d : ℝ) * (convDen a k : ℝ)) * rapidAngle a =
          ((i0 j : ℝ) - (i : ℝ) + (r : ℝ)) * rapidAngle a := by rw [hsrc, hsc]
      push_cast; linarith
    rw [hxeq]
    refine zM_not_thickSet_of_small_gap ha (by have := hk_ge3 j; omega) hr_lt ?_
    rw [if_pos (hk_odd j)]
    have hβk := zM_convErr_pos ha k
    have hβk1 := zM_convErr_pos ha (k + 1)
    have hdr1 : convErr a k ≤ (d : ℝ) * convErr a k :=
      le_mul_of_one_le_left hβk.le (by exact_mod_cast hd1)
    have hdr2 : (d : ℝ) * convErr a k ≤ ((4 : ℝ) ^ (k + 1) + 1) * convErr a k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hd2) hβk.le
    dsimp [zM_lo]; push_cast
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hiI
    have hi1' : i0 j + 3 * convDen a k ≤ i := hi1
    have hi2' : i < (a k - 1) * convDen a k := hi2
    have hi_lt_qk1 : i < convDen a (k + 1) := by
      have hak16 := zM_a_ge_16 ha k
      have h1 : (a k - 1) * convDen a k < a k * convDen a k :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      exact lt_of_lt_of_le (lt_trans hi2 h1) (zM_convDen_step_ge a k)
    rcases eq_or_lt_of_le hm with hmeq | hgt
    · rw [← hmeq]
      have hi0_le : i0 j ≤ i := le_trans (Nat.le_add_right _ _) hi1
      let s : ℕ := i - i0 j
      have hs_lo : 3 * convDen a k ≤ s := by dsimp [s]; omega
      have ha6 : 4 ^ (k + 1) + 5 ≤ a k - 1 := by
        have h16 : 16 ≤ 4 ^ (k + 1) := by
          calc 16 = 4 ^ 2 := by norm_num
            _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by have := hk_ge3 j; omega)
        have he : 16 ^ (k + 1) = 4 ^ (k + 1) * 4 ^ (k + 1) := by rw [← Nat.mul_pow]
        have hak := ha k; rw [he] at hak
        have hpos : 4 ^ (k + 1) + 6 ≤ 4 ^ (k + 1) * 4 ^ (k + 1) := by nlinarith
        omega
      have hs_hi : s < (a k - (4 ^ (k + 1) + 5)) * convDen a k := by
        have hsub : (a k - (4 ^ (k + 1) + 5)) * convDen a k + (4 ^ (k + 1) + 4) * convDen a k =
            (a k - 1) * convDen a k := by
          have hadd : a k - (4 ^ (k + 1) + 5) + (4 ^ (k + 1) + 4) = a k - 1 := by
            have h4nn : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
            omega
          rw [← Nat.add_mul, hadd]
        dsimp [s]; omega
      let d : ℕ := s / convDen a k
      let r : ℕ := s % convDen a k
      have hsdiv : s = d * convDen a k + r := by
        rw [mul_comm]; exact (Nat.div_add_mod s (convDen a k)).symm
      have hr_lt : r < convDen a k := Nat.mod_lt s (by omega)
      have hd_lo : 3 ≤ d := by
        by_contra hlt
        have h1 : d * convDen a k ≤ 2 * convDen a k := Nat.mul_le_mul_right _ (by omega)
        omega
      have hd_hi : d ≤ a k - (4 ^ (k + 1) + 6) := by
        by_contra hgt
        have h1 : (a k - (4 ^ (k + 1) + 5)) * convDen a k ≤ d * convDen a k :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hqk0_lt : convDen a (k - 1) < convDen a k :=
        zM_convDen_strictMono ha (by have := hk_ge3 j; omega)
      let r' : ℕ := if convDen a (k - 1) ≤ r then
        r - convDen a (k - 1) else r + convDen a k - convDen a (k - 1)
      let e : ℕ := if convDen a (k - 1) ≤ r then d else d - 1
      have hr'_lt : r' < convDen a k := by dsimp [r']; split_ifs <;> omega
      have he_b : 2 ≤ e ∧ e ≤ a k - (4 ^ (k + 1) + 5) := by
        dsimp [e]; split_ifs <;> exact ⟨by omega, by omega⟩
      have hsk := zM_signed_convErr a k
      rw [if_pos (hk_odd j)] at hsk
      have hsk0 := zM_signed_convErr a (k - 1)
      have hevk0 : ¬ ((k - 1) % 2 = 1) := by have := hk_odd j; have := hk_ge3 j; omega
      rw [if_neg hevk0] at hsk0
      let w : ℝ := convErr a (k - 1) + u - (e : ℝ) * convErr a k
      have hprev_k : zM_prevErr a k = convErr a (k - 1) := by
        cases hk : k with | zero => linarith [hk_ge3 j] | succ n => rfl
      rw [hxu, zM_coe_add_nsmul]
      refine mem_iUnion₂.mpr ⟨r', Finset.mem_range.mpr hr'_lt,
        w + (r' : ℝ) * rapidAngle a, ⟨w, ?_, rfl⟩, ?_⟩
      · dsimp [zM_trimBase, zM_lo, zM_hi]
        rw [if_pos (hk_odd j), hprev_k]
        have hst := zM_convErr_step a k
        rw [hprev_k] at hst
        have hβk := zM_convErr_pos ha k
        have her1 : 2 * convErr a k ≤ (e : ℝ) * convErr a k :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast he_b.1) hβk.le
        have ha5 : 4 ^ (k + 1) + 5 ≤ a k := by omega
        have her2 : (e : ℝ) * convErr a k ≤
            ((a k : ℝ) - (4 : ℝ) ^ (k + 1) - 5) * convErr a k := by
          refine mul_le_mul_of_nonneg_right ?_ hβk.le
          have h1 : ((a k - (4 ^ (k + 1) + 5) : ℕ) : ℝ) =
              (a k : ℝ) - (4 : ℝ) ^ (k + 1) - 5 := by
            rw [Nat.cast_sub ha5]; push_cast; ring
          rw [← h1]; exact_mod_cast he_b.2
        dsimp [w]; push_cast; exact ⟨by linarith, by linarith⟩
      · have hsc : (i : ℝ) - (i0 j : ℝ) = (d : ℝ) * (convDen a k : ℝ) + (r : ℝ) := by
          have h1 : (s : ℝ) = (i : ℝ) - (i0 j : ℝ) := Nat.cast_sub hi0_le
          rw [← h1, hsdiv]; push_cast; rfl
        have hmk : (d : ℝ) * ((convDen a k : ℝ) * rapidAngle a - (convNum a k : ℝ)) =
            -(d : ℝ) * convErr a k := by rw [hsk]; ring
        have hmuld : (d : ℝ) * (convDen a k : ℝ) * rapidAngle a =
            ((i : ℝ) - (i0 j : ℝ) - (r : ℝ)) * rapidAngle a := by
          have h2 : (d : ℝ) * (convDen a k : ℝ) = (i : ℝ) - (i0 j : ℝ) - (r : ℝ) := by linarith
          rw [h2]
        dsimp [r', e, w]
        split_ifs with hcond
        · refine (zM_coe_eq_iff _ _).mpr
            ⟨-(convNum a (k - 1) : ℤ) - (d : ℤ) * (convNum a k : ℤ), ?_⟩
          rw [Nat.cast_sub hcond]; push_cast; linarith
        · refine (zM_coe_eq_iff _ _).mpr
            ⟨-(convNum a (k - 1) : ℤ) - ((d : ℤ) - 1) * (convNum a k : ℤ), ?_⟩
          have hr'c : ((r + convDen a k - convDen a (k - 1) : ℕ) : ℝ) =
              (r : ℝ) + (convDen a k : ℝ) - (convDen a (k - 1) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add]
          rw [hr'c, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; push_cast; linarith
    · exact hall_tail j i m hi_lt_qk1 hgt

private theorem zM_exists_mixing_orbit {a : ℕ → ℕ} (ha : IsRapidQuotients a) (K₀ : ℕ)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ (x : UnitAddCircle) (kseq Mseq t1seq Sseq t2seq : ℕ → ℕ),
      StrictMono kseq ∧ StrictMono Mseq ∧
      (∀ j : ℕ, K₀ < kseq j ∧ 1 ≤ Mseq j ∧
        t1seq j + Sseq j ≤ t2seq j ∧ t2seq j ≤ Mseq j ∧
        (∀ i ∈ Finset.Ico (t1seq j) (t1seq j + Sseq j),
          x + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a (kseq j) ∧
            ∀ m ≥ kseq j + 1,
              x + i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a m) ∧
        (∀ i ∈ Finset.Ico (t2seq j) (Mseq j),
          ∀ m ≥ kseq j,
            x + i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a m)) ∧
      Tendsto (fun j : ℕ => (t1seq j : ℝ) / (Mseq j : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun j : ℕ => (Sseq j : ℝ) / (Mseq j : ℝ)) atTop (nhds (1 - lam)) ∧
      Tendsto (fun j : ℕ => ((t2seq j - (t1seq j + Sseq j) : ℕ) : ℝ) / (Mseq j : ℝ))
        atTop (nhds 0) ∧
      Tendsto (fun j : ℕ => ((Mseq j - t2seq j : ℕ) : ℝ) / (Mseq j : ℝ)) atTop (nhds lam) ∧
      Tendsto (fun j : ℕ => (convDen a (kseq j) : ℝ) / (Mseq j : ℝ)) atTop (nhds 0) := by
  let Bneed : ℕ := if lam = 1 then 3 else ⌈max (9 / lam) (4 / (1 - lam) + 4)⌉₊ + 3
  let kstart : ℕ := 2 * (max K₀ Bneed) + 3
  let kseq : ℕ → ℕ := fun j => kstart + 2 * j
  have hk0_odd : kstart % 2 = 1 := by dsimp [kstart]; omega
  have hk0_ge3 : 3 ≤ kstart := by dsimp [kstart]; omega
  have hk_ge3 : ∀ j : ℕ, 3 ≤ kseq j := fun j => by dsimp [kseq, kstart]; omega
  have hk_gtK : ∀ j : ℕ, K₀ < kseq j := fun j => by
    have h1 : K₀ ≤ max K₀ Bneed := le_max_left _ _; dsimp [kseq, kstart]; omega
  have hk_gtB : ∀ j : ℕ, Bneed < kseq j := fun j => by
    have h1 : Bneed ≤ max K₀ Bneed := le_max_right _ _; dsimp [kseq, kstart]; omega
  have hk_mono : StrictMono kseq := strictMono_nat_of_lt_succ fun j => by dsimp [kseq]; omega
  obtain ⟨x, i0, hpt⟩ := zM_mix_nested_point ha hk0_odd hk0_ge3
  have hphases := zM_mix_orbit_phases ha hk0_odd hk0_ge3 hpt
  have hi0_bounds : ∀ j : ℕ,
      (4 ^ (kseq j + 1) + 4) * convDen a (kseq j) < i0 j ∧
        i0 j ≤ (4 ^ (kseq j + 1) + 5) * convDen a (kseq j) ∧
        i0 j < convDen a (kseq j + 1) :=
    fun j => ⟨(hpt j).1, (hpt j).2.1, (hpt j).2.2.1⟩
  let Sseq : ℕ → ℕ := fun j => (4 ^ (kseq j + 1) + 1) * convDen a (kseq j)
  let t1seq : ℕ → ℕ := fun j => i0 j - Sseq j
  let t2seq : ℕ → ℕ := fun j => i0 j + 3 * convDen a (kseq j)
  let Mseq : ℕ → ℕ := fun j =>
    if lam = 1 then 8 ^ (kseq j + 1) * convDen a (kseq j)
    else ⌈(Sseq j : ℝ) / (1 - lam)⌉₊
  have hM_bounds : ∀ j : ℕ,
      1 ≤ Mseq j ∧ t1seq j + Sseq j = i0 j ∧ t1seq j ≤ 4 * convDen a (kseq j) ∧
        t2seq j ≤ Mseq j ∧ Mseq j ≤ (a (kseq j) - 1) * convDen a (kseq j) := by
    intro j
    let k : ℕ := kseq j
    have hqk1 : 1 ≤ convDen a k := zM_convDen_pos ha k
    have hqkp : (0 : ℝ) < (convDen a k : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hi0_lo, hi0_hi, -⟩ :
        (4 ^ (k + 1) + 4) * convDen a k < i0 j ∧ i0 j ≤ (4 ^ (k + 1) + 5) * convDen a k ∧
          i0 j < convDen a (k + 1) := hi0_bounds j
    have hSdef : Sseq j = (4 ^ (k + 1) + 1) * convDen a k := rfl
    have ht1def : t1seq j = i0 j - Sseq j := rfl
    have ht2def : t2seq j = i0 j + 3 * convDen a k := rfl
    have hS_le : Sseq j ≤ i0 j := by
      have h1 : (4 ^ (k + 1) + 1) * convDen a k ≤ (4 ^ (k + 1) + 4) * convDen a k :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have ht1_sum : t1seq j + Sseq j = i0 j := Nat.sub_add_cancel hS_le
    have ht1_le : t1seq j ≤ 4 * convDen a k := by
      have h1 : (4 ^ (k + 1) + 5) * convDen a k =
          (4 ^ (k + 1) + 1) * convDen a k + 4 * convDen a k := by ring
      omega
    have ht2_ub : t2seq j ≤ (4 ^ (k + 1) + 8) * convDen a k := by
      have h1 : (4 ^ (k + 1) + 8) * convDen a k =
          (4 ^ (k + 1) + 5) * convDen a k + 3 * convDen a k := by ring
      omega
    have hk3 : 3 ≤ k := hk_ge3 j
    by_cases h1 : lam = 1
    · have hM_eq : Mseq j = 8 ^ (k + 1) * convDen a k := if_pos h1
      rw [hM_eq]
      have h4_8 : 4 ^ (k + 1) + 8 ≤ 8 ^ (k + 1) := by
        have ha1 : 2 * 4 ^ (k + 1) ≤ 8 ^ (k + 1) := by
          have h2 : 2 ≤ 2 ^ (k + 1) := le_self_pow₀ (by norm_num) (by omega)
          have h8 : 8 ^ (k + 1) = 2 ^ (k + 1) * 4 ^ (k + 1) := by rw [← Nat.mul_pow]
          rw [h8]; exact Nat.mul_le_mul_right _ h2
        have ha2 : 16 ≤ 4 ^ (k + 1) := by
          calc 16 = 4 ^ 2 := by norm_num
            _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h8_16 : 8 ^ (k + 1) ≤ a k - 1 := by
        have ha1 : 2 * 8 ^ (k + 1) ≤ 16 ^ (k + 1) := by
          have h2 : 2 ≤ 2 ^ (k + 1) := le_self_pow₀ (by norm_num) (by omega)
          have h16 : 16 ^ (k + 1) = 2 ^ (k + 1) * 8 ^ (k + 1) := by rw [← Nat.mul_pow]
          rw [h16]; exact Nat.mul_le_mul_right _ h2
        have h8p : 1 ≤ 8 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
        have hak := ha k; omega
      exact ⟨Nat.mul_pos (by positivity) (by omega), ht1_sum, ht1_le,
        ht2_ub.trans (Nat.mul_le_mul_right _ h4_8), Nat.mul_le_mul_right _ h8_16⟩
    · have hlt1 : lam < 1 := lt_of_le_of_ne hlam1 h1
      have hd1 : 0 < 1 - lam := sub_pos.mpr hlt1
      have hM_eq : Mseq j = ⌈(Sseq j : ℝ) / (1 - lam)⌉₊ := if_neg h1
      have hkB : Bneed < k := hk_gtB j
      have h4_gt : max (9 / lam) (4 / (1 - lam) + 4) < (4 : ℝ) ^ (k + 1) := by
        have hpow : k ≤ 4 ^ (k + 1) :=
          Nat.le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
            ((Nat.pow_le_pow_left (by norm_num) k).trans
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
        have hBn : ⌈max (9 / lam) (4 / (1 - lam) + 4)⌉₊ < k := by
          dsimp [Bneed] at hkB; rw [if_neg h1] at hkB; omega
        exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast lt_of_lt_of_le hBn hpow)
      have h9lam : 9 < lam * (4 : ℝ) ^ (k + 1) := by
        rw [mul_comm]; exact (div_lt_iff₀ hlam0).mp (lt_of_le_of_lt (le_max_left _ _) h4_gt)
      have h4om : 4 / (1 - lam) + 4 < (4 : ℝ) ^ (k + 1) :=
        lt_of_le_of_lt (le_max_right _ _) h4_gt
      have ht2_M : t2seq j ≤ Mseq j := by
        rw [hM_eq]
        have hle_r : (((4 ^ (k + 1) + 8) * convDen a k : ℕ) : ℝ) ≤ (Sseq j : ℝ) / (1 - lam) := by
          rw [le_div_iff₀ hd1, hSdef]; push_cast
          have hcoef : ((4 : ℝ) ^ (k + 1) + 8) * (1 - lam) ≤ (4 : ℝ) ^ (k + 1) + 1 := by
            nlinarith
          calc ((4 : ℝ) ^ (k + 1) + 8) * (convDen a k : ℝ) * (1 - lam)
              = (((4 : ℝ) ^ (k + 1) + 8) * (1 - lam)) * (convDen a k : ℝ) := by ring
            _ ≤ ((4 : ℝ) ^ (k + 1) + 1) * (convDen a k : ℝ) :=
                mul_le_mul_of_nonneg_right hcoef hqkp.le
        have hceil := Nat.le_ceil ((Sseq j : ℝ) / (1 - lam))
        have hn : (4 ^ (k + 1) + 8) * convDen a k ≤ ⌈(Sseq j : ℝ) / (1 - lam)⌉₊ := by
          exact_mod_cast hle_r.trans hceil
        exact ht2_ub.trans hn
      have hM_ak : Mseq j ≤ (a k - 1) * convDen a k := by
        rw [hM_eq]
        have hinv : 1 / (1 - lam) < ((4 : ℝ) ^ (k + 1) - 4) / 4 := by
          have h2 : 4 * (1 / (1 - lam)) < (4 : ℝ) ^ (k + 1) - 4 := by
            rw [mul_one_div]; linarith
          linarith
        have hSr : (Sseq j : ℝ) / (1 - lam) + 1 < (((a k - 1) * convDen a k : ℕ) : ℝ) := by
          have h1 : (Sseq j : ℝ) / (1 - lam) =
              (((4 : ℝ) ^ (k + 1) + 1) * (1 / (1 - lam))) * (convDen a k : ℝ) := by
            rw [hSdef]; push_cast; ring
          have h4k : (64 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
            calc (64 : ℝ) = (4 : ℝ) ^ 3 := by norm_num
              _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h16 : (16 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := by
            calc (16 : ℝ) ^ (k + 1) = ((4 : ℝ) * 4) ^ (k + 1) := by norm_num
              _ = _ := mul_pow 4 4 (k + 1)
          have hakr : (16 : ℝ) ^ (k + 1) - 1 ≤ ((a k - 1 : ℕ) : ℝ) := by
            have hak1 : 1 ≤ a k := le_trans (by norm_num) (zM_a_ge_16 ha k)
            rw [Nat.cast_sub hak1, Nat.cast_one]
            have hak := (by exact_mod_cast ha k : (16 : ℝ) ^ (k + 1) ≤ (a k : ℝ))
            linarith
          have hcoef : ((4 : ℝ) ^ (k + 1) + 1) * (1 / (1 - lam)) + 1 < (16 : ℝ) ^ (k + 1) - 1 := by
            have hpos4 : (0 : ℝ) < (4 : ℝ) ^ (k + 1) + 1 := by linarith
            have hm := mul_lt_mul_of_pos_left hinv hpos4
            rw [h16]; nlinarith
          have hq1r : (1 : ℝ) ≤ (convDen a k : ℝ) := by exact_mod_cast hqk1
          rw [h1, Nat.cast_mul]
          nlinarith
        have hcl : (⌈(Sseq j : ℝ) / (1 - lam)⌉₊ : ℝ) < (Sseq j : ℝ) / (1 - lam) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        exact_mod_cast (hcl.trans hSr).le
      have ht2_pos : 1 ≤ t2seq j := by omega
      exact ⟨ht2_pos.trans ht2_M, ht1_sum, ht1_le, ht2_M, hM_ak⟩
  have hM_mono : StrictMono Mseq := strictMono_nat_of_lt_succ fun j => by
    obtain ⟨-, -, -, -, hMak_0⟩ := hM_bounds j
    have h1 : Mseq j < convDen a (kseq j + 1) := by
      have hst := zM_convDen_step_ge a (kseq j)
      have hqk1 := zM_convDen_pos ha (kseq j)
      have hak1 := zM_a_ge_16 ha (kseq j)
      have hsub : (a (kseq j) - 1) * convDen a (kseq j) < a (kseq j) * convDen a (kseq j) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    have h2 : convDen a (kseq j + 1) ≤ convDen a (kseq (j + 1)) :=
      zM_convDen_mono ha (by dsimp [kseq]; omega)
    have h3 : convDen a (kseq (j + 1)) ≤ t2seq (j + 1) := by dsimp [t2seq]; omega
    exact lt_of_lt_of_le h1 (h2.trans (h3.trans (hM_bounds (j + 1)).2.2.2.1))
  have hphase_hole : ∀ (j : ℕ), ∀ i ∈ Finset.Ico (t1seq j) (t1seq j + Sseq j),
      x + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a (kseq j) ∧
        ∀ m ≥ kseq j + 1, x + i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a m :=
    fun j i hi => (hphases j).1 i (by rwa [(hM_bounds j).2.1] at hi)
  have hphase_thick : ∀ (j : ℕ), ∀ i ∈ Finset.Ico (t2seq j) (Mseq j),
      ∀ m ≥ kseq j, x + i • (rapidAngle a : UnitAddCircle) ∈ zM_trimThick a m :=
    fun j i hi => (hphases j).2 i (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hi).1, lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (hM_bounds j).2.2.2.2⟩)
  have hqkM_zero : Tendsto (fun j : ℕ => (convDen a (kseq j) : ℝ) / (Mseq j : ℝ))
      atTop (nhds 0) := by
    refine squeeze_zero (fun _ => by positivity)
      (fun j => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).comp
        hk_mono.tendsto_atTop)
    have hMge : (4 : ℝ) ^ (kseq j) * (convDen a (kseq j) : ℝ) ≤ (Mseq j : ℝ) := by
      have h1 : 4 ^ (kseq j) * convDen a (kseq j) ≤ t2seq j := by
        have h4 : 4 ^ (kseq j) ≤ 4 ^ (kseq j + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
        have hi0l := (hi0_bounds j).1
        have hmul : 4 ^ (kseq j) * convDen a (kseq j) ≤
            (4 ^ (kseq j + 1) + 4) * convDen a (kseq j) :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp [t2seq]; omega
      exact_mod_cast h1.trans (hM_bounds j).2.2.2.1
    have hMp : (0 : ℝ) < (Mseq j : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hM_bounds j).1)
    change (convDen a (kseq j) : ℝ) / (Mseq j : ℝ) ≤ (1 / 4 : ℝ) ^ (kseq j)
    rw [one_div_pow, div_le_div_iff₀ hMp (by positivity), one_mul, mul_comm]
    exact hMge
  have ht1M_zero : Tendsto (fun j : ℕ => (t1seq j : ℝ) / (Mseq j : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero (fun _ => by positivity)
      (fun j => show (t1seq j : ℝ) / (Mseq j : ℝ) ≤
        4 * ((convDen a (kseq j) : ℝ) / (Mseq j : ℝ)) from by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (hM_bounds j).2.2.1) (by positivity))
      (by simpa using hqkM_zero.const_mul 4)
  have hmidM_zero : Tendsto (fun j : ℕ =>
      ((t2seq j - (t1seq j + Sseq j) : ℕ) : ℝ) / (Mseq j : ℝ)) atTop (nhds 0) := by
    have heq : (fun j : ℕ => ((t2seq j - (t1seq j + Sseq j) : ℕ) : ℝ) / (Mseq j : ℝ)) =
        fun j : ℕ => 3 * ((convDen a (kseq j) : ℝ) / (Mseq j : ℝ)) := by
      funext j
      rw [(hM_bounds j).2.1]
      have hd : t2seq j - i0 j = 3 * convDen a (kseq j) := Nat.add_sub_cancel_left _ _
      rw [hd, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    rw [heq]; simpa using hqkM_zero.const_mul 3
  have hSM : Tendsto (fun j : ℕ => (Sseq j : ℝ) / (Mseq j : ℝ)) atTop (nhds (1 - lam)) := by
    by_cases h1 : lam = 1
    · rw [h1, sub_self]
      refine squeeze_zero (fun _ => by positivity) (fun j => ?_)
        (show Tendsto (fun j : ℕ => 2 * (1 / 2 : ℝ) ^ (kseq j + 1)) atTop (nhds 0) from by
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp
            ((tendsto_add_atTop_nat 1).comp hk_mono.tendsto_atTop)).const_mul 2)
      have hMeq : Mseq j = 8 ^ (kseq j + 1) * convDen a (kseq j) := if_pos h1
      rw [hMeq]; dsimp [Sseq]
      have hqkp : (0 : ℝ) < (convDen a (kseq j) : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha _))
      push_cast
      rw [mul_div_mul_right _ _ hqkp.ne', one_div_pow, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : (8 : ℝ) ^ (kseq j + 1) = (4 : ℝ) ^ (kseq j + 1) * (2 : ℝ) ^ (kseq j + 1) := by
        calc (8 : ℝ) ^ (kseq j + 1) = ((4 : ℝ) * 2) ^ (kseq j + 1) := by norm_num
          _ = _ := mul_pow 4 2 _
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (kseq j + 1) := one_le_pow₀ (by norm_num)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (kseq j + 1) := by positivity
      rw [h8]; nlinarith
    · have hd1 : 0 < 1 - lam := sub_pos.mpr (lt_of_le_of_ne hlam1 h1)
      have hle_top : ∀ j : ℕ, (Sseq j : ℝ) / (Mseq j : ℝ) ≤ 1 - lam := fun j => by
        have hMeq : Mseq j = ⌈(Sseq j : ℝ) / (1 - lam)⌉₊ := if_neg h1
        have hMp : (0 : ℝ) < (Mseq j : ℝ) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hM_bounds j).1)
        have hc : (Sseq j : ℝ) / (1 - lam) ≤ (Mseq j : ℝ) := by rw [hMeq]; exact Nat.le_ceil _
        rw [div_le_iff₀ hMp]
        have hm := (div_le_iff₀ hd1).mp hc; linarith
      have hge_bot : ∀ j : ℕ,
          (1 - lam) - (convDen a (kseq j) : ℝ) / (Mseq j : ℝ) ≤
            (Sseq j : ℝ) / (Mseq j : ℝ) := fun j => by
        have hMeq : Mseq j = ⌈(Sseq j : ℝ) / (1 - lam)⌉₊ := if_neg h1
        have hMp : (0 : ℝ) < (Mseq j : ℝ) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hM_bounds j).1)
        have hc : (Mseq j : ℝ) < (Sseq j : ℝ) / (1 - lam) + 1 := by
          rw [hMeq]; exact Nat.ceil_lt_add_one (by positivity)
        have hm : (1 - lam) * (Mseq j : ℝ) - (1 - lam) < (Sseq j : ℝ) := by
          have h2 : (Mseq j : ℝ) - 1 < (Sseq j : ℝ) / (1 - lam) := by linarith
          have h3 := (lt_div_iff₀ hd1).mp h2; nlinarith
        have hqk1 : (1 - lam) ≤ (convDen a (kseq j) : ℝ) := by
          have h2 : (1 : ℝ) ≤ (convDen a (kseq j) : ℝ) := by
            exact_mod_cast zM_convDen_pos ha (kseq j)
          linarith
        have hdiv : ((1 - lam) * (Mseq j : ℝ) - (convDen a (kseq j) : ℝ)) / (Mseq j : ℝ) =
            (1 - lam) - (convDen a (kseq j) : ℝ) / (Mseq j : ℝ) := by field_simp
        rw [← hdiv]
        exact div_le_div_of_nonneg_right (by linarith) hMp.le
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hqkM_zero) tendsto_const_nhds hge_bot hle_top
  have hremM : Tendsto (fun j : ℕ => ((Mseq j - t2seq j : ℕ) : ℝ) / (Mseq j : ℝ))
      atTop (nhds lam) := by
    have heq : (fun j : ℕ => ((Mseq j - t2seq j : ℕ) : ℝ) / (Mseq j : ℝ)) =
        fun j : ℕ => 1 - (t1seq j : ℝ) / (Mseq j : ℝ) - (Sseq j : ℝ) / (Mseq j : ℝ) -
          ((t2seq j - (t1seq j + Sseq j) : ℕ) : ℝ) / (Mseq j : ℝ) := by
      funext j
      obtain ⟨hM1, ht1s, -, ht2M, -⟩ := hM_bounds j
      have hMp : (0 : ℝ) < (Mseq j : ℝ) := Nat.cast_pos.mpr (by omega)
      have ht2ge : t1seq j + Sseq j ≤ t2seq j := by rw [ht1s]; exact Nat.le_add_right _ _
      have hs1 : ((Mseq j - t2seq j : ℕ) : ℝ) = (Mseq j : ℝ) - (t2seq j : ℝ) := Nat.cast_sub ht2M
      have hs2 : ((t2seq j - (t1seq j + Sseq j) : ℕ) : ℝ) =
          (t2seq j : ℝ) - ((t1seq j : ℝ) + (Sseq j : ℝ)) := by
        rw [Nat.cast_sub ht2ge, Nat.cast_add (t1seq j) (Sseq j)]
      rw [hs1, hs2]; field_simp; ring
    rw [heq]
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ)).sub ht1M_zero).sub hSM).sub hmidM_zero
    have hval : (1 : ℝ) - 0 - (1 - lam) - 0 = lam := by ring
    rwa [hval] at hlim
  refine ⟨x, kseq, Mseq, t1seq, Sseq, t2seq, hk_mono, hM_mono, fun j => ?_,
    ht1M_zero, hSM, hmidM_zero, hremM, hqkM_zero⟩
  obtain ⟨hM1, ht1s, -, ht2M, -⟩ := hM_bounds j
  exact ⟨hk_gtK j, hM1, by rw [ht1s]; exact Nat.le_add_right _ _, ht2M,
    hphase_hole j, hphase_thick j⟩

private theorem zM_interval_sum_approx {α : ℝ} {C U E : Set UnitAddCircle}
    {q : ℕ} (hq : 1 ≤ q) {μ B : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hUcnt : ∀ w : UnitAddCircle,
      |(∑ i ∈ Finset.range q, U.indicator (fun _ => (1 : ℝ)) (w + i • (α : UnitAddCircle))) -
        (q : ℝ) * μ| ≤ B)
    (hEcnt : ∀ w : UnitAddCircle,
      |(∑ i ∈ Finset.range q, E.indicator (fun _ => (1 : ℝ)) (w + i • (α : UnitAddCircle))) -
        (q : ℝ) * μ| ≤ B)
    (x : UnitAddCircle) {a₀ b₀ : ℕ} (hab : a₀ ≤ b₀)
    (hlo : ∀ i ∈ Finset.Ico a₀ b₀, x + i • (α : UnitAddCircle) ∈ U →
      x + i • (α : UnitAddCircle) ∈ C)
    (hhi : ∀ i ∈ Finset.Ico a₀ b₀, x + i • (α : UnitAddCircle) ∈ C →
      x + i • (α : UnitAddCircle) ∈ E) :
    |(∑ i ∈ Finset.Ico a₀ b₀, C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))) -
      ((b₀ - a₀ : ℕ) : ℝ) * μ| ≤ ((b₀ - a₀ : ℕ) : ℝ) * (B / (q : ℝ)) + (q : ℝ) := by
  let n : ℕ := b₀ - a₀
  let y : UnitAddCircle := x + a₀ • (α : UnitAddCircle)
  have hshift : ∀ S : Set UnitAddCircle,
      (∑ i ∈ Finset.Ico a₀ b₀, S.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))) =
        ∑ j ∈ Finset.range n, S.indicator (fun _ => (1 : ℝ)) (y + j • (α : UnitAddCircle)) := by
    intro S
    have hbij : Finset.Ico a₀ b₀ = (Finset.range n).image (fun j => a₀ + j) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨i - a₀, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
    rw [hbij, Finset.sum_image (fun j₁ _ j₂ _ h => by omega)]
    exact Finset.sum_congr rfl fun j _ => by dsimp [y]; rw [add_nsmul, add_assoc]
  rcases eq_or_ne n 0 with hn0 | hnne
  · have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hns : ((b₀ - a₀ : ℕ) : ℝ) = 0 := by exact_mod_cast hn0
    rw [hshift C, hns]; simp [hn0, hq0]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hnne
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hUavg := (abs_le.mp (zM_block_to_prefix_avg hq hμ0 hμ1 hUcnt y hn1)).1
    have hEavg := (abs_le.mp (zM_block_to_prefix_avg hq hμ0 hμ1 hEcnt y hn1)).2
    have hle1 : (∑ i ∈ Finset.Ico a₀ b₀,
        U.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))) ≤
        ∑ i ∈ Finset.Ico a₀ b₀,
          C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle)) :=
      Finset.sum_le_sum fun i hi => by
        by_cases hu : x + i • (α : UnitAddCircle) ∈ U
        · rw [indicator_of_mem hu, indicator_of_mem (hlo i hi hu)]
        · rw [indicator_of_notMem hu]; exact indicator_nonneg (fun _ _ => zero_le_one) _
    have hle2 : (∑ i ∈ Finset.Ico a₀ b₀,
        C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))) ≤
        ∑ i ∈ Finset.Ico a₀ b₀,
          E.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle)) :=
      Finset.sum_le_sum fun i hi => by
        by_cases hc : x + i • (α : UnitAddCircle) ∈ C
        · rw [indicator_of_mem hc, indicator_of_mem (hhi i hi hc)]
        · rw [indicator_of_notMem hc]; exact indicator_nonneg (fun _ _ => zero_le_one) _
    rw [zM_birkhoffAvg_eq, ← hshift U] at hUavg
    rw [zM_birkhoffAvg_eq, ← hshift E] at hEavg
    set sC : ℝ := ∑ i ∈ Finset.Ico a₀ b₀,
      C.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))
    set sU : ℝ := ∑ i ∈ Finset.Ico a₀ b₀,
      U.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))
    set sE : ℝ := ∑ i ∈ Finset.Ico a₀ b₀,
      E.indicator (fun _ => (1 : ℝ)) (x + i • (α : UnitAddCircle))
    have hmU : (n : ℝ) * (μ - (B / (q : ℝ) + (q : ℝ) / (n : ℝ))) ≤ sU := by
      have h1 := mul_le_mul_of_nonneg_left hUavg hnp.le
      have h2 : (n : ℝ) * ((n : ℝ)⁻¹ * sU) = sU := by field_simp
      linarith
    have hmE : sE ≤ (n : ℝ) * (μ + (B / (q : ℝ) + (q : ℝ) / (n : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_left hEavg hnp.le
      have h2 : (n : ℝ) * ((n : ℝ)⁻¹ * sE) = sE := by field_simp
      linarith
    have hexp : (n : ℝ) * (q : ℝ) / (n : ℝ) = (q : ℝ) := mul_div_cancel_left₀ _ hnp.ne'
    have hmul_d : (n : ℝ) * (B / (q : ℝ) + (q : ℝ) / (n : ℝ)) =
        (n : ℝ) * (B / (q : ℝ)) + (q : ℝ) := by
      rw [mul_add, mul_div_cancel₀ _ hnp.ne']
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem zM_mix_birkhoff_tendsto {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    (C : Set UnitAddCircle) {x : UnitAddCircle}
    {kseq Mseq t1seq Sseq t2seq : ℕ → ℕ} (hk_mono : StrictMono kseq)
    (hb : ∀ j : ℕ, 1 ≤ kseq j ∧ 1 ≤ Mseq j ∧ t1seq j + Sseq j ≤ t2seq j ∧ t2seq j ≤ Mseq j)
    {lam μ₁ μ₂ : ℝ}
    (ht1 : Tendsto (fun j : ℕ => (t1seq j : ℝ) / (Mseq j : ℝ)) atTop (nhds 0))
    (hS : Tendsto (fun j : ℕ => (Sseq j : ℝ) / (Mseq j : ℝ)) atTop (nhds (1 - lam)))
    (hmid : Tendsto (fun j : ℕ => ((t2seq j - (t1seq j + Sseq j) : ℕ) : ℝ) / (Mseq j : ℝ))
      atTop (nhds 0))
    (hrem : Tendsto (fun j : ℕ => ((Mseq j - t2seq j : ℕ) : ℝ) / (Mseq j : ℝ)) atTop (nhds lam))
    (hqk : Tendsto (fun j : ℕ => (convDen a (kseq j) : ℝ) / (Mseq j : ℝ)) atTop (nhds 0))
    (U₁ E₁ U₂ E₂ : ℕ → Set UnitAddCircle)
    (hvol1 : Tendsto (fun j : ℕ => (volume (E₁ j)).toReal) atTop (nhds μ₁))
    (hvol2 : Tendsto (fun j : ℕ => (volume (E₂ j)).toReal) atTop (nhds μ₂))
    (hcnt1 : ∀ j w,
      |(∑ i ∈ Finset.range (convDen a (kseq j)),
          (U₁ j).indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))) -
        (convDen a (kseq j) : ℝ) * (volume (E₁ j)).toReal| ≤
        36 * (convDen a (kseq j - 1) : ℝ) ∧
      |(∑ i ∈ Finset.range (convDen a (kseq j)),
          (E₁ j).indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))) -
        (convDen a (kseq j) : ℝ) * (volume (E₁ j)).toReal| ≤
        36 * (convDen a (kseq j - 1) : ℝ))
    (hcnt2 : ∀ j w,
      |(∑ i ∈ Finset.range (convDen a (kseq j)),
          (U₂ j).indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))) -
        (convDen a (kseq j) : ℝ) * (volume (E₂ j)).toReal| ≤
        36 * (convDen a (kseq j - 1) : ℝ) ∧
      |(∑ i ∈ Finset.range (convDen a (kseq j)),
          (E₂ j).indicator (fun _ => (1 : ℝ)) (w + i • (rapidAngle a : UnitAddCircle))) -
        (convDen a (kseq j) : ℝ) * (volume (E₂ j)).toReal| ≤
        36 * (convDen a (kseq j - 1) : ℝ))
    (hph1 : ∀ j, ∀ i ∈ Finset.Ico (t1seq j) (t1seq j + Sseq j),
      (x + i • (rapidAngle a : UnitAddCircle) ∈ U₁ j →
        x + i • (rapidAngle a : UnitAddCircle) ∈ C) ∧
      (x + i • (rapidAngle a : UnitAddCircle) ∈ C →
        x + i • (rapidAngle a : UnitAddCircle) ∈ E₁ j))
    (hph2 : ∀ j, ∀ i ∈ Finset.Ico (t2seq j) (Mseq j),
      (x + i • (rapidAngle a : UnitAddCircle) ∈ U₂ j →
        x + i • (rapidAngle a : UnitAddCircle) ∈ C) ∧
      (x + i • (rapidAngle a : UnitAddCircle) ∈ C →
        x + i • (rapidAngle a : UnitAddCircle) ∈ E₂ j)) :
    Tendsto (fun j : ℕ => birkhoffAvg (rapidAngle a) C (Mseq j) x) atTop
      (nhds ((1 - lam) * μ₁ + lam * μ₂)) := by
  let f : ℕ → ℝ := fun j =>
    ((Sseq j : ℝ) / (Mseq j : ℝ)) * (volume (E₁ j)).toReal +
      (((Mseq j - t2seq j : ℕ) : ℝ) / (Mseq j : ℝ)) * (volume (E₂ j)).toReal
  have hf_tend : Tendsto f atTop (nhds ((1 - lam) * μ₁ + lam * μ₂)) :=
    (hS.mul hvol1).add (hrem.mul hvol2)
  let err : ℕ → ℝ := fun j =>
    (t1seq j : ℝ) / (Mseq j : ℝ) +
      ((t2seq j - (t1seq j + Sseq j) : ℕ) : ℝ) / (Mseq j : ℝ) +
      2 * (36 * (1 / 16 : ℝ) ^ (kseq j)) +
      2 * ((convDen a (kseq j) : ℝ) / (Mseq j : ℝ))
  have herr_tend : Tendsto err atTop (nhds 0) := by
    have hp16 : Tendsto (fun j : ℕ => 2 * (36 * (1 / 16 : ℝ) ^ (kseq j))) atTop (nhds 0) := by
      have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 16 : ℝ))
        (by norm_num) (by norm_num)).comp hk_mono.tendsto_atTop
      simpa using (hg.const_mul 36).const_mul 2
    have hq2 : Tendsto (fun j : ℕ => 2 * ((convDen a (kseq j) : ℝ) / (Mseq j : ℝ)))
        atTop (nhds 0) := by simpa using hqk.const_mul 2
    have h0eq : (0 : ℝ) + 0 + 0 + 0 = 0 := by ring
    rw [← h0eq]
    exact ((ht1.add hmid).add hp16).add hq2
  have hdiff : ∀ j : ℕ, |birkhoffAvg (rapidAngle a) C (Mseq j) x - f j| ≤ err j := by
    intro j
    obtain ⟨hk1, hM1, ht12, ht2M⟩ := hb j
    have hMp : (0 : ℝ) < (Mseq j : ℝ) := Nat.cast_pos.mpr (by omega)
    let g : ℕ → ℝ := fun i => C.indicator (fun _ => (1 : ℝ))
      (x + i • (rapidAngle a : UnitAddCircle))
    have hsplit : (∑ i ∈ Finset.range (Mseq j), g i) =
        (∑ i ∈ Finset.Ico 0 (t1seq j), g i) +
        (∑ i ∈ Finset.Ico (t1seq j) (t1seq j + Sseq j), g i) +
        (∑ i ∈ Finset.Ico (t1seq j + Sseq j) (t2seq j), g i) +
        (∑ i ∈ Finset.Ico (t2seq j) (Mseq j), g i) := by
      have h1 := Finset.sum_Ico_consecutive g (Nat.zero_le (t1seq j))
        (Nat.le_add_right (t1seq j) (Sseq j))
      have h2 := Finset.sum_Ico_consecutive g (Nat.zero_le (t1seq j + Sseq j)) ht12
      have h3 := Finset.sum_Ico_consecutive g (Nat.zero_le (t2seq j)) ht2M
      rw [← Nat.Ico_zero_eq_range, ← h3, ← h2, ← h1]
    have htriv : ∀ u v : ℕ, |∑ i ∈ Finset.Ico u v, g i| ≤ ((v - u : ℕ) : ℝ) := fun u v => by
      have h0 : 0 ≤ ∑ i ∈ Finset.Ico u v, g i :=
        Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
      have h1 : (∑ i ∈ Finset.Ico u v, g i) ≤ ((v - u : ℕ) : ℝ) := by
        calc (∑ i ∈ Finset.Ico u v, g i)
            ≤ ∑ _i ∈ Finset.Ico u v, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                dsimp [g]; by_cases h : x + i • (rapidAngle a : UnitAddCircle) ∈ C <;> simp [h]
          _ = ((v - u : ℕ) : ℝ) := by simp [Nat.card_Ico]
      rw [abs_of_nonneg h0]; exact h1
    have hμ1_1 : (volume (E₁ j)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (zM_volume_le_one _)
    have hμ2_1 : (volume (E₂ j)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (zM_volume_le_one _)
    have ha1 := zM_interval_sum_approx (zM_convDen_pos ha (kseq j))
      ENNReal.toReal_nonneg hμ1_1 (fun w => (hcnt1 j w).1) (fun w => (hcnt1 j w).2) x
      (Nat.le_add_right (t1seq j) (Sseq j))
      (fun i hi => (hph1 j i hi).1) (fun i hi => (hph1 j i hi).2)
    rw [Nat.add_sub_cancel_left] at ha1
    have ha2 := zM_interval_sum_approx (zM_convDen_pos ha (kseq j))
      ENNReal.toReal_nonneg hμ2_1 (fun w => (hcnt2 j w).1) (fun w => (hcnt2 j w).2) x
      ht2M (fun i hi => (hph2 j i hi).1) (fun i hi => (hph2 j i hi).2)
    have hratio : 36 * (convDen a (kseq j - 1) : ℝ) / (convDen a (kseq j) : ℝ) ≤
        36 * (1 / 16 : ℝ) ^ (kseq j) := by
      have hst : (16 : ℝ) ^ (kseq j) * (convDen a (kseq j - 1) : ℝ) ≤
          (convDen a (kseq j) : ℝ) := by
        have h1 := (Nat.mul_le_mul_right (convDen a (kseq j - 1)) (ha (kseq j - 1))).trans
          (zM_convDen_step_ge a (kseq j - 1))
        have he : kseq j - 1 + 1 = kseq j := by omega
        rw [he] at h1; exact_mod_cast h1
      have hqkp : (0 : ℝ) < (convDen a (kseq j) : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha _))
      rw [one_div_pow, mul_one_div, div_le_div_iff₀ hqkp (by positivity)]
      nlinarith
    have hS_le : (Sseq j : ℝ) ≤ (Mseq j : ℝ) := by exact_mod_cast (by omega : Sseq j ≤ Mseq j)
    have hR_le : ((Mseq j - t2seq j : ℕ) : ℝ) ≤ (Mseq j : ℝ) := by
      exact_mod_cast Nat.sub_le (Mseq j) (t2seq j)
    have ha1' : |(∑ i ∈ Finset.Ico (t1seq j) (t1seq j + Sseq j), g i) -
        (Sseq j : ℝ) * (volume (E₁ j)).toReal| ≤
        (Mseq j : ℝ) * (36 * (1 / 16 : ℝ) ^ (kseq j)) + (convDen a (kseq j) : ℝ) :=
      ha1.trans (add_le_add (mul_le_mul hS_le hratio (by positivity) hMp.le) le_rfl)
    have ha2' : |(∑ i ∈ Finset.Ico (t2seq j) (Mseq j), g i) -
        ((Mseq j - t2seq j : ℕ) : ℝ) * (volume (E₂ j)).toReal| ≤
        (Mseq j : ℝ) * (36 * (1 / 16 : ℝ) ^ (kseq j)) + (convDen a (kseq j) : ℝ) :=
      ha2.trans (add_le_add (mul_le_mul hR_le hratio (by positivity) hMp.le) le_rfl)
    have hb1 := htriv 0 (t1seq j)
    rw [Nat.sub_zero] at hb1
    have hb2 := htriv (t1seq j + Sseq j) (t2seq j)
    have htot : |(∑ i ∈ Finset.range (Mseq j), g i) - (Mseq j : ℝ) * f j| ≤
        (Mseq j : ℝ) * err j := by
      have hMf : (Mseq j : ℝ) * f j = (Sseq j : ℝ) * (volume (E₁ j)).toReal +
          ((Mseq j - t2seq j : ℕ) : ℝ) * (volume (E₂ j)).toReal := by
        dsimp [f]; field_simp
      have hMerr : (Mseq j : ℝ) * err j = (t1seq j : ℝ) +
          ((t2seq j - (t1seq j + Sseq j) : ℕ) : ℝ) +
          2 * ((Mseq j : ℝ) * (36 * (1 / 16 : ℝ) ^ (kseq j))) +
          2 * (convDen a (kseq j) : ℝ) := by
        dsimp [err]; field_simp
      rw [hsplit, hMf, hMerr]
      have hid : ((∑ i ∈ Finset.Ico 0 (t1seq j), g i) +
            (∑ i ∈ Finset.Ico (t1seq j) (t1seq j + Sseq j), g i) +
            (∑ i ∈ Finset.Ico (t1seq j + Sseq j) (t2seq j), g i) +
            (∑ i ∈ Finset.Ico (t2seq j) (Mseq j), g i)) -
          ((Sseq j : ℝ) * (volume (E₁ j)).toReal +
            ((Mseq j - t2seq j : ℕ) : ℝ) * (volume (E₂ j)).toReal) =
          ((∑ i ∈ Finset.Ico 0 (t1seq j), g i) +
            (∑ i ∈ Finset.Ico (t1seq j + Sseq j) (t2seq j), g i)) +
          (((∑ i ∈ Finset.Ico (t1seq j) (t1seq j + Sseq j), g i) -
              (Sseq j : ℝ) * (volume (E₁ j)).toReal) +
            ((∑ i ∈ Finset.Ico (t2seq j) (Mseq j), g i) -
              ((Mseq j - t2seq j : ℕ) : ℝ) * (volume (E₂ j)).toReal)) := by ring
      rw [hid]
      have htA := (abs_add_le _ _).trans (add_le_add hb1 hb2)
      have htB := (abs_add_le _ _).trans (add_le_add ha1' ha2')
      have htC := (abs_add_le _ _).trans (add_le_add htA htB)
      linarith
    rw [zM_birkhoffAvg_eq]
    change |(Mseq j : ℝ)⁻¹ * (∑ i ∈ Finset.range (Mseq j), g i) - f j| ≤ err j
    have hd : (Mseq j : ℝ)⁻¹ * (∑ i ∈ Finset.range (Mseq j), g i) - f j =
        ((∑ i ∈ Finset.range (Mseq j), g i) - (Mseq j : ℝ) * f j) / (Mseq j : ℝ) := by
      field_simp
    rw [hd, abs_div, abs_of_pos hMp, div_le_iff₀ hMp, mul_comm (err j)]
    exact htot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hf_tend.sub herr_tend)
    (by simpa using hf_tend.add herr_tend)
    (fun j => by linarith [(abs_le.mp (hdiff j)).1])
    (fun j => by linarith [(abs_le.mp (hdiff j)).2])

private theorem zM_intervalCantor_spectrum {a : ℕ → ℕ} (ha : IsRapidQuotients a) {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) :
    spectrum (rapidAngle a) (intervalCantor a k₀) =
      Icc 0 (volume (intervalCantor a k₀)).toReal := by
  let α : ℝ := rapidAngle a
  let C : Set UnitAddCircle := intervalCantor a k₀
  obtain ⟨hFC, hv1, -⟩ := zM_rawInterval_fatCantor ha hk₀
  obtain ⟨hcl, hint, hμpos, -⟩ := zM_fatCantor_isClosed_and_empty_interior hFC
  refine Subset.antisymm (zM_spectrum_subset_Icc_of_isClosed (zM_rapidAngle_irrational ha) hcl) ?_
  intro y ⟨hy0, hyμ⟩
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · exact zM_zero_mem_spectrum_of_nowhereDense α hcl hint
  · let lam : ℝ := y / (volume C).toReal
    have hlam0 : 0 < lam := div_pos hypos hμpos
    have hlam1 : lam ≤ 1 := (div_le_one hμpos).mpr hyμ
    obtain ⟨x, kseq, Mseq, t1seq, Sseq, t2seq, hk_mono, hM_mono, hprops,
      ht1, hS, hmid, hrem, hqk⟩ := zM_exists_mixing_orbit ha k₀ hlam0 hlam1
    let Φ : ℕ → (ℕ → Prop) → Prop := fun k p => ∀ m ∈ Finset.Ico k₀ k, ¬ p m
    have hΦc : ∀ j : ℕ, ∀ p₁ p₂ : ℕ → Prop,
        (∀ m ∈ Finset.Ico 1 (kseq j), p₁ m ↔ p₂ m) → (Φ (kseq j) p₁ ↔ Φ (kseq j) p₂) :=
      fun j p₁ p₂ hp => forall₂_congr fun m hm => not_congr
        (hp m (Finset.mem_Ico.mpr ⟨le_trans hk₀ (Finset.mem_Ico.mp hm).1,
          (Finset.mem_Ico.mp hm).2⟩))
    have hexU : ∀ j : ℕ, _ := fun j =>
      zM_prefix_bool_equidist ha (by linarith [(hprops j).1] : 1 ≤ kseq j) (Φ (kseq j)) (hΦc j)
    let E₂ : ℕ → Set UnitAddCircle := fun j => {z | Φ (kseq j) (fun m => z ∈ holeSet a m)}
    let U₂ : ℕ → Set UnitAddCircle := fun j => Classical.choose (hexU j)
    have hU₂ : ∀ j : ℕ, _ := fun j => Classical.choose_spec (hexU j)
    have hvol2 : Tendsto (fun j : ℕ => (volume (E₂ j)).toReal) atTop (nhds (volume C).toReal) := by
      have hanti : Antitone E₂ := fun i j hij z hz m hm =>
        hz m (Finset.Ico_subset_Ico_right (hk_mono.monotone hij) hm)
      have hinter : (⋂ j : ℕ, E₂ j) = zM_rawInterval a k₀ := by
        ext z; simp only [mem_iInter, E₂, Φ, Finset.mem_Ico, zM_rawInterval, holeSet,
          mem_compl_iff, not_not]
        constructor
        · intro hall m hm
          obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp hk_mono.tendsto_atTop (m + 1)).exists
          exact hall j m ⟨hm, by omega⟩
        · exact fun hall j m ⟨hm, _⟩ => hall m hm
      have hvolC : volume C = volume (⋂ j : ℕ, E₂ j) := by
        rw [hinter]; exact zM_volume_essCore (zM_isClosed_rawInterval a k₀)
      rw [hvolC]
      exact (ENNReal.tendsto_toReal (zM_volume_ne_top _)).comp
        (tendsto_measure_iInter_atTop (fun j => (hU₂ j).2.2.1.nullMeasurableSet) hanti
          ⟨0, zM_volume_ne_top _⟩)
    have hsubC : C ⊆ zM_rawInterval a k₀ := zM_essCore_subset (zM_isClosed_rawInterval a k₀)
    have htend := zM_mix_birkhoff_tendsto ha C hk_mono
      (fun j => ⟨by linarith [(hprops j).1], (hprops j).2.1, (hprops j).2.2.1,
        (hprops j).2.2.2.1⟩)
      ht1 hS hmid hrem hqk (fun _ => ∅) (fun _ => ∅) U₂ E₂
      (by simp only [measure_empty, ENNReal.toReal_zero]; exact tendsto_const_nhds) hvol2
      (fun j w => by simp)
      (fun j w => ⟨((hU₂ j).2.2.2.2.1 w).trans (by
        have hq0 : (0 : ℝ) ≤ (convDen a (kseq j - 1) : ℝ) := Nat.cast_nonneg _; linarith),
        (hU₂ j).2.2.2.2.2 w⟩)
      (fun j i hi => ⟨fun h => False.elim h, fun hc =>
        ((hprops j).2.2.2.2.1 i hi).1 (hsubC hc (kseq j) (hprops j).1.le)⟩)
      (fun j i hi => ⟨fun hu =>
        zM_essCore_of_trimmed_tail ha (hU₂ j).1 hu (by linarith [(hprops j).1])
          ((hprops j).2.2.2.2.2 i hi)
          (fun z hzU htail m hm => by
            by_cases hmk : m < kseq j
            · exact not_not.mp ((hU₂ j).2.1 hzU m (Finset.mem_Ico.mpr ⟨hm, hmk⟩))
            · exact htail m (by omega)),
        fun hc m hm => fun hH => hH (hsubC hc m (Finset.mem_Ico.mp hm).1)⟩)
    have hval : (1 - lam) * 0 + lam * (volume C).toReal = y := by
      dsimp [lam]; rw [mul_zero, zero_add, div_mul_cancel₀ _ hμpos.ne']
    rw [hval] at htend
    let times : ℕ → ℕ := fun j => Mseq j - 1
    have ht_mono : StrictMono times := fun i j hij => by
      have h1 := (hprops i).2.1
      have h2 := (hprops j).2.1
      have hlt := hM_mono hij
      dsimp [times]; omega
    have ht_eq : ∀ j : ℕ, times j + 1 = Mseq j := fun j => Nat.sub_add_cancel (hprops j).2.1
    refine ⟨x, times, ht_mono, ?_⟩
    change Tendsto (fun j : ℕ => birkhoffAvg α C (times j + 1) x) atTop (nhds y)
    simp only [ht_eq]; exact htend

private theorem zM_countingCantor_fatCantor_and_mono {a : ℕ → ℕ} (ha : IsRapidQuotients a) :
    (∀ r : ℕ, FatCantor (countingCantor a r) ∧
      5 / 6 < (volume (countingCantor a r)).toReal ∧
      (volume (countingCantor a r)).toReal < 1) ∧
    StrictMono (fun r : ℕ => (volume (countingCantor a r)).toReal) := by
  have hcl : ∀ r : ℕ, IsClosed (zM_rawCounting a r) := zM_isClosed_rawCounting a
  have hveq : ∀ r : ℕ, volume (countingCantor a r) = volume (zM_rawCounting a r) :=
    fun r => zM_volume_essCore (hcl r)
  have hgt56 : ∀ r : ℕ, 5 / 6 < (volume (zM_rawCounting a r)).toReal := fun r => by
    have hinc : zM_rawInterval a 1 ⊆ zM_rawCounting a r := fun z hz N => by
      have h0 : (∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z) = 0 :=
        Finset.sum_eq_zero fun k hk =>
          indicator_of_notMem (fun h : z ∈ holeSet a k => h (hz k (Finset.mem_Icc.mp hk).1)) _
      rw [h0]; exact Nat.zero_le r
    have hb := (zM_rawInterval_volume_bounds ha le_rfl).1
    have h56 : (1 : ℝ) - 1 / (6 * (4 : ℝ) ^ (1 - 1)) = 5 / 6 := by norm_num
    rw [h56] at hb
    exact lt_of_lt_of_le hb (ENNReal.toReal_mono (zM_volume_ne_top _) (measure_mono hinc))
  have hbad : ∀ (r m₀ : ℕ) (c len : ℝ), 1 ≤ m₀ → 3 * zM_prevErr a m₀ ≤ len →
      ∃ u : ℝ, c ≤ u ∧ u + 3 * convErr a (m₀ + r) ≤ c + len ∧
        Disjoint ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo u (u + 3 * convErr a (m₀ + r)))
          (zM_rawCounting a r) := by
    intro r m₀ c len hm₀ hlen
    obtain ⟨u, hcu, hul, hsub⟩ := zM_iterated_holeSet_in_interval ha hm₀ hlen r
    refine ⟨u, hcu, hul, disjoint_left.mpr ?_⟩
    rintro _ ⟨t, ht, rfl⟩ hzR
    have hN := hzR (m₀ + r)
    have hge : r + 1 ≤ ∑ k ∈ Finset.Icc 1 (m₀ + r),
        (holeSet a k).indicator (fun _ => (1 : ℕ)) (t : UnitAddCircle) := by
      calc r + 1 = ∑ _k ∈ Finset.Icc m₀ (m₀ + r), 1 := by simp [Nat.card_Icc]; omega
        _ = ∑ k ∈ Finset.Icc m₀ (m₀ + r),
              (holeSet a k).indicator (fun _ => (1 : ℕ)) (t : UnitAddCircle) :=
            Finset.sum_congr rfl fun k hk => by
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
              have hm : (t : UnitAddCircle) ∈ holeSet a k := by
                have he : k = m₀ + (k - m₀) := by omega
                rw [he]; exact hsub (k - m₀) (by omega) ⟨t, ht, rfl⟩
              rw [indicator_of_mem hm]
        _ ≤ ∑ k ∈ Finset.Icc 1 (m₀ + r),
              (holeSet a k).indicator (fun _ => (1 : ℕ)) (t : UnitAddCircle) :=
            Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hm₀)
    have hzN' : (∑ k ∈ Finset.Icc 1 (m₀ + r),
        (holeSet a k).indicator (fun _ => (1 : ℕ)) (t : UnitAddCircle)) ≤ r := hN
    omega
  refine ⟨fun r => ?_, strictMono_nat_of_lt_succ fun r => ?_⟩
  · have hint : interior (zM_rawCounting a r) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      obtain ⟨x₀, -, rfl⟩ := AddCircle.eq_coe_Ico z
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hz
      obtain ⟨M₀, hM₀⟩ :=
      ((zM_prevErr_tendsto_zero ha).eventually (gt_mem_nhds (by linarith : 0 < δ / 3))).exists
      let m₀ : ℕ := M₀ + 1
      have hlen : 3 * zM_prevErr a m₀ ≤ δ := by
        have hmle : zM_prevErr a m₀ ≤ zM_prevErr a M₀ := by
          cases M₀ with
          | zero =>
            change zM_prevErr a m₀ ≤ 1
            exact (zM_prevErr_le_one_sixteenth ha (by omega)).le.trans (by norm_num)
          | succ n => exact zM_convErr_anti ha (Nat.le_succ n)
        have hM₀' : zM_prevErr a M₀ < δ / 3 := hM₀; linarith
      obtain ⟨u, hxu, hur, hdisj⟩ := hbad r m₀ x₀ δ (by omega) hlen
      have hβ := zM_convErr_pos ha (m₀ + r)
      let t : ℝ := u + convErr a (m₀ + r)
      have htB : (t : UnitAddCircle) ∈ Metric.ball (x₀ : UnitAddCircle) δ := by
        rw [Metric.mem_ball]
        refine lt_of_le_of_lt (zM_dist_coe_le t x₀) ?_
        have hnn : 0 ≤ t - x₀ := by dsimp [t]; linarith
        rw [abs_of_nonneg hnn]; dsimp [t]; linarith
      exact disjoint_left.mp hdisj ⟨t, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, rfl⟩
        (interior_subset (hball htB))
    have hlt1 : (volume (zM_rawCounting a r)).toReal < 1 := by
      have h3 : 3 * zM_prevErr a 1 ≤ 1 := by linarith [zM_prevErr_le_one_sixteenth ha le_rfl]
      obtain ⟨u, -, -, hdisj⟩ := hbad r 1 0 1 le_rfl h3
      have hβ := zM_convErr_pos ha (1 + r)
      have hβ16 : 3 * convErr a (1 + r) < 1 / 2 := by
        have h1 : convErr a (1 + r) = zM_prevErr a (1 + r + 1) := rfl
        rw [h1]; linarith [zM_prevErr_le_one_sixteenth ha (by omega : 1 ≤ 1 + r + 1)]
      let W : Set UnitAddCircle :=
        (fun t : ℝ => (t : UnitAddCircle)) '' Ioo u (u + 3 * convErr a (1 + r))
      have hWpos : 0 < (volume W).toReal := by
        rw [zM_volume_coe_Ioo (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)]
        linarith
      have hWc : (volume W).toReal ≤ (volume (zM_rawCounting a r)ᶜ).toReal :=
        ENNReal.toReal_mono (zM_volume_ne_top _)
          (measure_mono fun w hw hzR => disjoint_left.mp hdisj hw hzR)
      have hu1 : volume (zM_rawCounting a r) + volume (zM_rawCounting a r)ᶜ = 1 := by
        rw [← measure_union disjoint_compl_right (hcl r).measurableSet.compl,
          union_compl_self, zM_volume_univ]
      have htr := congrArg ENNReal.toReal hu1
      rw [ENNReal.toReal_add (zM_volume_ne_top _) (zM_volume_ne_top _), ENNReal.toReal_one] at htr
      linarith
    have hv56 := hgt56 r
    have hposE : 0 < volume (zM_rawCounting a r) :=
      pos_iff_ne_zero.mpr fun h0 => by rw [h0, ENNReal.toReal_zero] at hv56; linarith
    exact ⟨zM_fatCantor_essCore (hcl r) hint hposE, (hveq r).symm ▸ hv56, (hveq r).symm ▸ hlt1⟩
  · rw [hveq r, hveq (r + 1)]
    have hsub : zM_rawCounting a r ⊆ zM_rawCounting a (r + 1) :=
      fun z hz N => (hz N).trans (Nat.le_succ r)
    have h3 : 3 * zM_prevErr a 1 ≤ 1 := by linarith [zM_prevErr_le_one_sixteenth ha le_rfl]
    obtain ⟨u, -, -, hdisj⟩ := hbad r 1 0 1 le_rfl h3
    obtain ⟨u', -, -, hsubH⟩ := zM_iterated_holeSet_in_interval ha (m₀ := 1) le_rfl (c := 0)
      (len := 1) h3 r
    let S : Set UnitAddCircle :=
      ((fun t : ℝ => (t : UnitAddCircle)) '' Ioo u' (u' + 3 * convErr a (1 + r))) \
        ⋃ j : ℕ, holeSet a (1 + r + 1 + j)
    have hβ := zM_convErr_pos ha (1 + r)
    have hlow : (1 / 2 : ℝ) * zM_prevErr a (1 + r + 1) ≤
        (u' + 3 * convErr a (1 + r)) - u' := by
      change (1 / 2 : ℝ) * convErr a (1 + r) ≤ _; linarith
    have hhigh : (u' + 3 * convErr a (1 + r)) - u' ≤ 1 / 2 := by
      have h1 : convErr a (1 + r) = zM_prevErr a (1 + r + 1) := rfl
      linarith [zM_prevErr_le_one_sixteenth ha (by omega : 1 ≤ 1 + r + 1)]
    have hSpos : 0 < volume S := zM_arc_diff_tail_pos ha (by omega) hlow hhigh
    have hS_in : S ⊆ zM_rawCounting a (r + 1) := by
      rintro z ⟨-, hnot⟩ N
      calc (∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z)
          = ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k ≤ r + 1),
              (holeSet a k).indicator (fun _ => (1 : ℕ)) z := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k ≤ r + 1
            · rw [if_pos hk]
            · rw [if_neg hk]
              exact indicator_of_notMem
                (fun h => hnot (mem_iUnion.mpr ⟨k - (1 + r + 1), by
                  have he : 1 + r + 1 + (k - (1 + r + 1)) = k := by omega
                  rwa [he]⟩)) _
        _ ≤ ∑ _k ∈ Finset.Icc 1 (r + 1), 1 :=
            (Finset.sum_le_sum_of_subset fun k hk => by
              obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩).trans
              (Finset.sum_le_sum fun k _ => by by_cases h : z ∈ holeSet a k <;> simp [h])
        _ = r + 1 := by simp [Nat.card_Icc]
    have hS_dis : Disjoint (zM_rawCounting a r) S := by
      refine disjoint_left.mpr ?_
      rintro _ hzR ⟨⟨t, ht, rfl⟩, -⟩
      have hN := hzR (1 + r)
      have hge : r + 1 ≤ ∑ k ∈ Finset.Icc 1 (1 + r),
          (holeSet a k).indicator (fun _ => (1 : ℕ)) (t : UnitAddCircle) := by
        have hsum_eq : (∑ k ∈ Finset.Icc 1 (1 + r),
            (holeSet a k).indicator (fun _ => (1 : ℕ)) (t : UnitAddCircle)) =
            ∑ _k ∈ Finset.Icc 1 (1 + r), (1 : ℕ) :=
          Finset.sum_congr rfl fun k hk => by
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
            have hm : (t : UnitAddCircle) ∈ holeSet a k := by
              have he : k = 1 + (k - 1) := by omega
              rw [he]; exact hsubH (k - 1) (by omega) ⟨t, ht, rfl⟩
            exact indicator_of_mem hm _
        rw [hsum_eq, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
      have hN' : (∑ k ∈ Finset.Icc 1 (1 + r),
          (holeSet a k).indicator (fun _ => (1 : ℕ)) (t : UnitAddCircle)) ≤ r := hN
      omega
    have hltE : volume (zM_rawCounting a r) < volume (zM_rawCounting a (r + 1)) := by
      have hle_sum : volume (zM_rawCounting a r) + volume S ≤
          volume (zM_rawCounting a (r + 1)) := by
        have hS_sub_diff : S ⊆ zM_rawCounting a (r + 1) \ zM_rawCounting a r :=
          fun z hz => ⟨hS_in hz, fun hzR => disjoint_left.mp hS_dis hzR hz⟩
        calc volume (zM_rawCounting a r) + volume S
            ≤ volume (zM_rawCounting a r) +
                volume (zM_rawCounting a (r + 1) \ zM_rawCounting a r) :=
              add_le_add le_rfl (measure_mono hS_sub_diff)
          _ = volume (zM_rawCounting a r ∪ (zM_rawCounting a (r + 1) \ zM_rawCounting a r)) :=
              (measure_union disjoint_sdiff_self_right
                ((hcl (r + 1)).measurableSet.diff (hcl r).measurableSet)).symm
          _ = volume (zM_rawCounting a (r + 1)) := by rw [union_sdiff_cancel hsub]
      have hpos_tr : 0 < (volume S).toReal := ENNReal.toReal_pos hSpos.ne' (zM_volume_ne_top S)
      have htr := ENNReal.toReal_mono (zM_volume_ne_top _) hle_sum
      rw [ENNReal.toReal_add (zM_volume_ne_top _) (zM_volume_ne_top _)] at htr
      exact lt_of_le_of_ne (measure_mono hsub) fun he => by rw [he] at htr; linarith
    exact (ENNReal.toReal_lt_toReal (zM_volume_ne_top _) (zM_volume_ne_top _)).mpr hltE

private theorem zM_countingCantor_spectrum {a : ℕ → ℕ} (ha : IsRapidQuotients a) {r : ℕ}
    (hr : 3 ≤ r) :
    let α : ℝ := rapidAngle a
    let Cr : Set UnitAddCircle := countingCantor a r
    let Cr1 : Set UnitAddCircle := countingCantor a (r - 1)
    let Cr3 : Set UnitAddCircle := countingCantor a (r - 3)
    ({(0 : ℝ)} ∪ Icc (volume Cr1).toReal (volume Cr).toReal) ⊆ spectrum α Cr ∧
      spectrum α Cr ⊆ ({(0 : ℝ)} ∪ Icc (volume Cr3).toReal (volume Cr).toReal) := by
  intro α Cr Cr1 Cr3
  obtain ⟨hFC_all, hmono_all⟩ := zM_countingCantor_fatCantor_and_mono ha
  obtain ⟨hcl, hint, -, -⟩ := zM_fatCantor_isClosed_and_empty_interior (hFC_all r).1
  have hsubR : ∀ s : ℕ, countingCantor a s ⊆ zM_rawCounting a s :=
    fun s => zM_essCore_subset (zM_isClosed_rawCounting a s)
  let GΦ : ℕ → ℕ → (ℕ → Prop) → Prop := fun s k p =>
    (∑ m ∈ Finset.Ico 1 k, @ite ℕ (p m) (Classical.propDecidable (p m)) 1 0) ≤ s
  have hGcongr : ∀ (s k : ℕ) (p₁ p₂ : ℕ → Prop),
      (∀ m ∈ Finset.Ico 1 k, p₁ m ↔ p₂ m) → (GΦ s k p₁ ↔ GΦ s k p₂) := by
    intro s k p₁ p₂ hp
    have heq : (∑ m ∈ Finset.Ico 1 k, @ite ℕ (p₁ m) (Classical.propDecidable _) 1 0) =
        ∑ m ∈ Finset.Ico 1 k, @ite ℕ (p₂ m) (Classical.propDecidable _) 1 0 :=
      Finset.sum_congr rfl fun m hm => by
        by_cases h1 : p₁ m
        · have h2 := (hp m hm).mp h1; simp [h1, h2]
        · have h2 : ¬ p₂ m := fun h => h1 ((hp m hm).mpr h); simp [h1, h2]
    dsimp [GΦ]; rw [heq]
  have hGvol_tend : ∀ (s : ℕ) (ks : ℕ → ℕ), StrictMono ks →
      Tendsto (fun j : ℕ =>
        (volume {z : UnitAddCircle | GΦ s (ks j) (fun m => z ∈ holeSet a m)}).toReal)
        atTop (nhds (volume (countingCantor a s)).toReal) := by
    intro s ks hks
    let Es : ℕ → Set UnitAddCircle := fun j => {z | GΦ s (ks j) (fun m => z ∈ holeSet a m)}
    have hanti : Antitone Es := fun i j hij z hz => by
      have h1 : (∑ m ∈ Finset.Ico 1 (ks i),
          @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0) ≤
          ∑ m ∈ Finset.Ico 1 (ks j),
            @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0 :=
        Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (hks.monotone hij))
      exact h1.trans hz
    have hinter : (⋂ j : ℕ, Es j) = zM_rawCounting a s := by
      ext z; simp only [mem_iInter, Es, GΦ, zM_rawCounting]
      have hsum_term : ∀ F : Finset ℕ,
          (∑ m ∈ F, @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0) =
            ∑ m ∈ F, (holeSet a m).indicator (fun _ => (1 : ℕ)) z := fun F =>
        Finset.sum_congr rfl fun m _ => by by_cases h : z ∈ holeSet a m <;> simp [h]
      change (∀ j : ℕ, (∑ m ∈ Finset.Ico 1 (ks j),
            @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0) ≤ s) ↔
        ∀ N : ℕ, (∑ k ∈ Finset.Icc 1 N, (holeSet a k).indicator (fun _ => (1 : ℕ)) z) ≤ s
      rw [show (∀ j : ℕ, (∑ m ∈ Finset.Ico 1 (ks j),
            @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0) ≤ s) ↔
          ∀ j : ℕ, (∑ m ∈ Finset.Ico 1 (ks j),
            (holeSet a m).indicator (fun _ => (1 : ℕ)) z) ≤ s from
        forall_congr' fun j => by rw [hsum_term]]
      constructor
      · intro hall N
        obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp hks.tendsto_atTop (N + 1)).exists
        exact (Finset.sum_le_sum_of_subset (fun m hm => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
          exact Finset.mem_Ico.mpr ⟨h1, by omega⟩)).trans (hall j)
      · intro hall j
        exact (Finset.sum_le_sum_of_subset (fun m hm => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
          exact Finset.mem_Icc.mpr ⟨h1, by omega⟩)).trans (hall (ks j))
    have hmeas : ∀ j : ℕ, NullMeasurableSet (Es j) := fun j => by
      by_cases hk1 : 1 ≤ ks j
      · exact (Classical.choose_spec
          (zM_prefix_bool_equidist ha hk1 (GΦ s (ks j)) (hGcongr s (ks j)))).2.2.1.nullMeasurableSet
      · have h0 : ks j = 0 := by omega
        have huniv : Es j = univ := by ext z; simp [Es, GΦ, h0]
        rw [huniv]; exact MeasurableSet.univ.nullMeasurableSet
    have hvol : volume (countingCantor a s) = volume (⋂ j : ℕ, Es j) := by
      rw [hinter]; exact zM_volume_essCore (zM_isClosed_rawCounting a s)
    rw [hvol]
    exact (ENNReal.tendsto_toReal (zM_volume_ne_top _)).comp
      (tendsto_measure_iInter_atTop hmeas hanti ⟨0, zM_volume_ne_top _⟩)
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases hy with hy0 | ⟨hylo, hyhi⟩
    · rw [mem_singleton_iff.mp hy0]
      exact zM_zero_mem_spectrum_of_nowhereDense α hcl hint
    · have hgap : 0 < (volume Cr).toReal - (volume Cr1).toReal :=
        sub_pos.mpr (hmono_all (by omega : r - 1 < r))
      rcases eq_or_lt_of_le hylo with rfl | hgt
      · obtain ⟨xm, ksm, Msm, t1m, Ssm, t2m, hkm, hMm, hpm,
          ht1m, hSm, -, -, hqkm⟩ :=
          zM_exists_mixing_orbit ha 2 (lam := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        let M0 : ℕ → ℕ := fun j => t1m j + Ssm j
        have hSM_pos : ∀ᶠ j : ℕ in atTop, (1 / 4 : ℝ) < (Ssm j : ℝ) / (Msm j : ℝ) :=
          hSm.eventually (Ioi_mem_nhds (by norm_num))
        obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hSM_pos
        let sh : ℕ → ℕ := fun j => j + J₀
        have hsh : StrictMono sh := strictMono_nat_of_lt_succ fun j => by dsimp [sh]; omega
        have hM0_ratio : ∀ j : ℕ, (1 / 4 : ℝ) < (M0 (sh j) : ℝ) / (Msm (sh j) : ℝ) := fun j => by
          have h1 : (1 / 4 : ℝ) < (Ssm (sh j) : ℝ) / (Msm (sh j) : ℝ) :=
            hJ₀ (sh j) (by dsimp [sh]; omega)
          have hle : (Ssm (sh j) : ℝ) ≤ (M0 (sh j) : ℝ) := by
            dsimp [M0]; exact_mod_cast Nat.le_add_left _ _
          exact lt_of_lt_of_le h1 (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _))
        have hM0_pos : ∀ j : ℕ, 1 ≤ M0 (sh j) := fun j => by
          by_contra h0; have he : M0 (sh j) = 0 := by omega
          have hr := hM0_ratio j; simp [he] at hr; linarith
        have hdiv_zero : ∀ f : ℕ → ℕ,
            Tendsto (fun j : ℕ => (f j : ℝ) / (Msm j : ℝ)) atTop (nhds 0) →
            Tendsto (fun j : ℕ => (f (sh j) : ℝ) / (M0 (sh j) : ℝ)) atTop (nhds 0) := by
          intro f hf
          refine squeeze_zero (fun _ => by positivity) (fun j => ?_)
            (by simpa using (hf.comp hsh.tendsto_atTop).const_mul 4)
          have hMp : (0 : ℝ) < (Msm (sh j) : ℝ) :=
            Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpm (sh j)).2.1)
          have hM0p : (0 : ℝ) < (M0 (sh j) : ℝ) :=
            Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hM0_pos j))
          have hgt := (lt_div_iff₀ hMp).mp (hM0_ratio j)
          change (f (sh j) : ℝ) / (M0 (sh j) : ℝ) ≤ 4 * ((f (sh j) : ℝ) / (Msm (sh j) : ℝ))
          rw [← mul_div_assoc, div_le_div_iff₀ hM0p hMp]
          have hf0 : (0 : ℝ) ≤ (f (sh j) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have ht1_0 : Tendsto (fun j : ℕ => (t1m (sh j) : ℝ) / (M0 (sh j) : ℝ)) atTop (nhds 0) :=
          hdiv_zero t1m ht1m
        have hqk_0 : Tendsto (fun j : ℕ => (convDen a (ksm (sh j)) : ℝ) / (M0 (sh j) : ℝ))
            atTop (nhds 0) := hdiv_zero (fun j => convDen a (ksm j)) hqkm
        have hS_0 : Tendsto (fun j : ℕ => (Ssm (sh j) : ℝ) / (M0 (sh j) : ℝ))
            atTop (nhds (1 - 0)) := by
          have he : (fun j : ℕ => (Ssm (sh j) : ℝ) / (M0 (sh j) : ℝ)) =
              fun j : ℕ => 1 - (t1m (sh j) : ℝ) / (M0 (sh j) : ℝ) := by
            funext j
            have hM0p : (0 : ℝ) < (M0 (sh j) : ℝ) :=
              Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hM0_pos j))
            have hadd : (M0 (sh j) : ℝ) = (t1m (sh j) : ℝ) + (Ssm (sh j) : ℝ) := by
              dsimp [M0]; push_cast; rfl
            field_simp; linarith
          rw [he]; exact tendsto_const_nhds.sub ht1_0
        have h1ksh : ∀ j : ℕ, 1 ≤ ksm (sh j) := fun j =>
          le_trans (by norm_num : 1 ≤ 2) (hpm (sh j)).1.le
        have hex1 : ∀ j, _ := fun j => zM_prefix_bool_equidist ha (h1ksh j)
          (GΦ (r - 1) (ksm (sh j))) (hGcongr (r - 1) (ksm (sh j)))
        let E₁ : ℕ → Set UnitAddCircle := fun j =>
          {z | GΦ (r - 1) (ksm (sh j)) (fun m => z ∈ holeSet a m)}
        let U₁ : ℕ → Set UnitAddCircle := fun j => Classical.choose (hex1 j)
        have h1s : ∀ j, _ := fun j => Classical.choose_spec (hex1 j)
        have ht := zM_mix_birkhoff_tendsto ha Cr (hkm.comp hsh)
          (fun j => ⟨h1ksh j, hM0_pos j, le_rfl, le_rfl⟩)
          ht1_0 hS_0
          (by
            have h0 : (fun j : ℕ => ((M0 (sh j) - (t1m (sh j) + Ssm (sh j)) : ℕ) : ℝ) /
                (M0 (sh j) : ℝ)) = fun _ => 0 := by
              funext j; rw [show t1m (sh j) + Ssm (sh j) = M0 (sh j) from rfl,
                tsub_self, Nat.cast_zero, zero_div]
            rw [h0]; exact tendsto_const_nhds)
          (by
            have h0 : (fun j : ℕ => ((M0 (sh j) - M0 (sh j) : ℕ) : ℝ) / (M0 (sh j) : ℝ)) =
                fun _ => 0 := by funext j; rw [tsub_self, Nat.cast_zero, zero_div]
            rw [h0]; exact tendsto_const_nhds)
          hqk_0 U₁ E₁ (fun _ => ∅) (fun _ => ∅)
          (hGvol_tend (r - 1) (ksm ∘ sh) (hkm.comp hsh))
          (by simp only [measure_empty, ENNReal.toReal_zero]; exact tendsto_const_nhds)
          (fun j w => ⟨((h1s j).2.2.2.2.1 w).trans (by
            have h0 : (0 : ℝ) ≤ (convDen a (ksm (sh j) - 1) : ℝ) := Nat.cast_nonneg _
            change (30 : ℝ) * (convDen a (ksm (sh j) - 1) : ℝ) ≤
              36 * (convDen a (ksm (sh j) - 1) : ℝ)
            linarith),
            (h1s j).2.2.2.2.2 w⟩)
          (fun j w => by simp)
          (fun j i hi => ⟨fun hu =>
            zM_essCore_of_trimmed_tail ha ((h1s j).1.inter (zM_holeSet_isOpen a (ksm (sh j))))
              ⟨hu, ((hpm (sh j)).2.2.2.2.1 i hi).1⟩ (Nat.succ_pos _)
              ((hpm (sh j)).2.2.2.2.1 i hi).2
              (fun z ⟨hzU, _⟩ htail N => by
                have hpre : (∑ m ∈ Finset.Ico 1 (ksm (sh j)),
                    (holeSet a m).indicator (fun _ => (1 : ℕ)) z) ≤ r - 1 := by
                  have h0 : (∑ m ∈ Finset.Ico 1 (ksm (sh j)),
                      @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0) ≤ r - 1 :=
                    (h1s j).2.1 hzU
                  have heq : (∑ m ∈ Finset.Ico 1 (ksm (sh j)),
                      (holeSet a m).indicator (fun _ => (1 : ℕ)) z) =
                      ∑ m ∈ Finset.Ico 1 (ksm (sh j)),
                        @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0 :=
                    Finset.sum_congr rfl fun m _ => by
                      by_cases h : z ∈ holeSet a m <;> simp [h]
                  rwa [heq]
                have hsubF : Finset.Icc 1 N ⊆ Finset.Ico 1 (ksm (sh j)) ∪ {ksm (sh j)} ∪
                    Finset.Icc (ksm (sh j) + 1) N := fun m hm => by
                  obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp hm
                  simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
                    Finset.mem_Icc]; omega
                have ht0 : (∑ m ∈ Finset.Icc (ksm (sh j) + 1) N,
                    (holeSet a m).indicator (fun _ => (1 : ℕ)) z) = 0 :=
                  Finset.sum_eq_zero fun m hm => indicator_of_notMem
                    (fun h : z ∈ holeSet a m => h (htail m (Finset.mem_Icc.mp hm).1)) _
                have hmid1 : (holeSet a (ksm (sh j))).indicator (fun _ => (1 : ℕ)) z ≤ 1 := by
                  by_cases h : z ∈ holeSet a (ksm (sh j)) <;> simp [h]
                have htot := (Finset.sum_le_sum_of_subset
                  (f := fun m => (holeSet a m).indicator (fun _ => (1 : ℕ)) z) hsubF).trans
                  ((zM_sum_union_le_nat (Finset.Ico 1 (ksm (sh j)) ∪ {ksm (sh j)})
                    (Finset.Icc (ksm (sh j) + 1) N) _).trans
                    (Nat.add_le_add_right
                      (zM_sum_union_le_nat (Finset.Ico 1 (ksm (sh j))) {ksm (sh j)} _) _))
                rw [Finset.sum_singleton, ht0, add_zero] at htot; omega),
            fun hc => by
              have hN := hsubR r hc (ksm (sh j))
              have hH := ((hpm (sh j)).2.2.2.2.1 i hi).1
              have hkm_mem : ksm (sh j) ∈ Finset.Icc 1 (ksm (sh j)) :=
                Finset.mem_Icc.mpr ⟨h1ksh j, le_rfl⟩
              rw [← Finset.add_sum_erase _ _ hkm_mem, indicator_of_mem hH] at hN
              have hle := Finset.sum_le_sum_of_subset
                (f := fun m => (holeSet a m).indicator (fun _ => (1 : ℕ))
                  (xm + i • (rapidAngle a : UnitAddCircle)))
                (fun m hm => Finset.mem_erase.mpr ⟨(Finset.mem_Ico.mp hm).2.ne,
                  Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩⟩ :
                  Finset.Ico 1 (ksm (sh j)) ⊆ (Finset.Icc 1 (ksm (sh j))).erase (ksm (sh j)))
              have heq : (∑ m ∈ Finset.Ico 1 (ksm (sh j)),
                  @ite ℕ (xm + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m)
                    (Classical.propDecidable _) 1 0) =
                  ∑ m ∈ Finset.Ico 1 (ksm (sh j)),
                    (holeSet a m).indicator (fun _ => (1 : ℕ))
                      (xm + i • (rapidAngle a : UnitAddCircle)) :=
                Finset.sum_congr rfl fun m _ => by
                  by_cases h : xm + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m <;> simp [h]
              change (∑ m ∈ Finset.Ico 1 (ksm (sh j)),
                @ite ℕ (xm + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m)
                  (Classical.propDecidable _) 1 0) ≤ r - 1
              rw [heq]; omega⟩)
          (fun j i hi =>
            absurd (Finset.mem_Ico.mp hi).2 (not_lt_of_ge (Finset.mem_Ico.mp hi).1))
        have hval : ((1 : ℝ) - 0) * (volume Cr1).toReal + 0 * 0 = (volume Cr1).toReal := by ring
        rw [hval] at ht
        have hM0_atTop : Tendsto (fun j : ℕ => M0 (sh j)) atTop atTop := by
          rw [Filter.tendsto_atTop]
          intro B
          refine ((hMm.comp hsh).tendsto_atTop.eventually (Filter.Ici_mem_atTop (4 * B))).mono ?_
          intro j hj
          have hr := hM0_ratio j
          have hMp : (0 : ℝ) < (Msm (sh j) : ℝ) :=
            Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpm (sh j)).2.1)
          have hgt := (lt_div_iff₀ hMp).mp hr
          have hBr : (4 * (B : ℝ)) ≤ (Msm (sh j) : ℝ) := by
            have h1 : 4 * B ≤ Msm (sh j) := hj; exact_mod_cast h1
          have hBM : (B : ℝ) ≤ (M0 (sh j) : ℝ) := by linarith
          exact_mod_cast hBM
        let idx : ℕ → ℕ := fun n => Nat.rec 0
          (fun _ prev => zM_find ((hM0_atTop.eventually
            (Filter.Ioi_mem_atTop (M0 (sh prev)))).and
              (Filter.Ioi_mem_atTop prev)).exists) n
        have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n =>
          (zM_find_spec ((hM0_atTop.eventually (Filter.Ioi_mem_atTop (M0 (sh (idx n))))).and
            (Filter.Ioi_mem_atTop (idx n))).exists).2
        have hM0_sub_mono : StrictMono (fun n : ℕ => M0 (sh (idx n))) :=
          strictMono_nat_of_lt_succ fun n =>
            (zM_find_spec ((hM0_atTop.eventually (Filter.Ioi_mem_atTop (M0 (sh (idx n))))).and
              (Filter.Ioi_mem_atTop (idx n))).exists).1
        let times : ℕ → ℕ := fun n => M0 (sh (idx n)) - 1
        have htm : StrictMono times := fun i j hij => by
          have a1 : 1 ≤ M0 (sh (idx i)) := hM0_pos (idx i)
          have a2 : 1 ≤ M0 (sh (idx j)) := hM0_pos (idx j)
          have hlt : M0 (sh (idx i)) < M0 (sh (idx j)) := hM0_sub_mono hij
          dsimp [times]; omega
        have hteq : ∀ n : ℕ, times n + 1 = M0 (sh (idx n)) :=
          fun n => Nat.sub_add_cancel (hM0_pos (idx n))
        refine ⟨xm, times, htm, ?_⟩
        change Tendsto (fun n : ℕ => birkhoffAvg α Cr (times n + 1) xm)
          atTop (nhds (volume Cr1).toReal)
        have hcomp : Tendsto (fun n : ℕ => birkhoffAvg α Cr (M0 (sh (idx n))) xm)
            atTop (nhds (volume Cr1).toReal) := ht.comp hidx_mono.tendsto_atTop
        simp only [hteq]; exact hcomp
      · let lam : ℝ := (y - (volume Cr1).toReal) / ((volume Cr).toReal - (volume Cr1).toReal)
        have hlam0 : 0 < lam := div_pos (sub_pos.mpr hgt) hgap
        have hlam1 : lam ≤ 1 := (div_le_one hgap).mpr (by linarith)
        obtain ⟨xm, ksm, Msm, t1m, Ssm, t2m, hkm, hMm, hpm,
          ht1m, hSm, hmidm, hremm, hqkm⟩ := zM_exists_mixing_orbit ha 2 hlam0 hlam1
        have hex1 : ∀ j, _ := fun j => zM_prefix_bool_equidist ha
          (by linarith [(hpm j).1] : 1 ≤ ksm j) (GΦ (r - 1) (ksm j)) (hGcongr (r - 1) (ksm j))
        have hex2 : ∀ j, _ := fun j => zM_prefix_bool_equidist ha
          (by linarith [(hpm j).1] : 1 ≤ ksm j) (GΦ r (ksm j)) (hGcongr r (ksm j))
        let E₁ : ℕ → Set UnitAddCircle := fun j =>
          {z | GΦ (r - 1) (ksm j) (fun m => z ∈ holeSet a m)}
        let U₁ : ℕ → Set UnitAddCircle := fun j => Classical.choose (hex1 j)
        let E₂ : ℕ → Set UnitAddCircle := fun j =>
          {z | GΦ r (ksm j) (fun m => z ∈ holeSet a m)}
        let U₂ : ℕ → Set UnitAddCircle := fun j => Classical.choose (hex2 j)
        have h1s : ∀ j, _ := fun j => Classical.choose_spec (hex1 j)
        have h2s : ∀ j, _ := fun j => Classical.choose_spec (hex2 j)
        have ht := zM_mix_birkhoff_tendsto ha Cr hkm
          (fun j => ⟨by linarith [(hpm j).1], (hpm j).2.1, (hpm j).2.2.1, (hpm j).2.2.2.1⟩)
          ht1m hSm hmidm hremm hqkm U₁ E₁ U₂ E₂
          (hGvol_tend (r - 1) ksm hkm) (hGvol_tend r ksm hkm)
          (fun j w => ⟨((h1s j).2.2.2.2.1 w).trans (by
            have h0 : (0 : ℝ) ≤ (convDen a (ksm j - 1) : ℝ) := Nat.cast_nonneg _; linarith),
            (h1s j).2.2.2.2.2 w⟩)
          (fun j w => ⟨((h2s j).2.2.2.2.1 w).trans (by
            have h0 : (0 : ℝ) ≤ (convDen a (ksm j - 1) : ℝ) := Nat.cast_nonneg _; linarith),
            (h2s j).2.2.2.2.2 w⟩)
          (fun j i hi => ⟨fun hu =>
            zM_essCore_of_trimmed_tail ha ((h1s j).1.inter (zM_holeSet_isOpen a (ksm j)))
              ⟨hu, ((hpm j).2.2.2.2.1 i hi).1⟩ (Nat.succ_pos _)
              ((hpm j).2.2.2.2.1 i hi).2
              (fun z ⟨hzU, _⟩ htail N => by
                have hpre : (∑ m ∈ Finset.Ico 1 (ksm j),
                    (holeSet a m).indicator (fun _ => (1 : ℕ)) z) ≤ r - 1 := by
                  have h0 : (∑ m ∈ Finset.Ico 1 (ksm j),
                      @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0) ≤ r - 1 :=
                    (h1s j).2.1 hzU
                  have heq : (∑ m ∈ Finset.Ico 1 (ksm j),
                      (holeSet a m).indicator (fun _ => (1 : ℕ)) z) =
                      ∑ m ∈ Finset.Ico 1 (ksm j),
                        @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0 :=
                    Finset.sum_congr rfl fun m _ => by
                      by_cases h : z ∈ holeSet a m <;> simp [h]
                  rwa [heq]
                have hsubF : Finset.Icc 1 N ⊆ Finset.Ico 1 (ksm j) ∪ {ksm j} ∪
                    Finset.Icc (ksm j + 1) N := fun m hm => by
                  obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp hm
                  simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
                    Finset.mem_Icc]; omega
                have ht0 : (∑ m ∈ Finset.Icc (ksm j + 1) N,
                    (holeSet a m).indicator (fun _ => (1 : ℕ)) z) = 0 :=
                  Finset.sum_eq_zero fun m hm => indicator_of_notMem
                    (fun h : z ∈ holeSet a m => h (htail m (Finset.mem_Icc.mp hm).1)) _
                have hmid1 : (holeSet a (ksm j)).indicator (fun _ => (1 : ℕ)) z ≤ 1 := by
                  by_cases h : z ∈ holeSet a (ksm j) <;> simp [h]
                have htot := (Finset.sum_le_sum_of_subset
                  (f := fun m => (holeSet a m).indicator (fun _ => (1 : ℕ)) z) hsubF).trans
                  ((zM_sum_union_le_nat (Finset.Ico 1 (ksm j) ∪ {ksm j})
                    (Finset.Icc (ksm j + 1) N) _).trans
                    (Nat.add_le_add_right
                      (zM_sum_union_le_nat (Finset.Ico 1 (ksm j)) {ksm j} _) _))
                rw [Finset.sum_singleton, ht0, add_zero] at htot
                omega),
            fun hc => by
              have hN := hsubR r hc (ksm j)
              have hH := ((hpm j).2.2.2.2.1 i hi).1
              have hkm_mem : ksm j ∈ Finset.Icc 1 (ksm j) :=
                Finset.mem_Icc.mpr ⟨by linarith [(hpm j).1], le_rfl⟩
              rw [← Finset.add_sum_erase _ _ hkm_mem, indicator_of_mem hH] at hN
              have hsubE : Finset.Ico 1 (ksm j) ⊆ (Finset.Icc 1 (ksm j)).erase (ksm j) :=
                fun m hm => Finset.mem_erase.mpr ⟨(Finset.mem_Ico.mp hm).2.ne,
                  Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩⟩
              have hle := Finset.sum_le_sum_of_subset
                (f := fun m => (holeSet a m).indicator (fun _ => (1 : ℕ))
                  (xm + i • (rapidAngle a : UnitAddCircle))) hsubE
              have heq : (∑ m ∈ Finset.Ico 1 (ksm j),
                  @ite ℕ (xm + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m)
                    (Classical.propDecidable _) 1 0) =
                  ∑ m ∈ Finset.Ico 1 (ksm j),
                    (holeSet a m).indicator (fun _ => (1 : ℕ))
                      (xm + i • (rapidAngle a : UnitAddCircle)) :=
                Finset.sum_congr rfl fun m _ => by
                  by_cases h : xm + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m <;> simp [h]
              change (∑ m ∈ Finset.Ico 1 (ksm j),
                @ite ℕ (xm + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m)
                  (Classical.propDecidable _) 1 0) ≤ r - 1
              rw [heq]; omega⟩)
          (fun j i hi => ⟨fun hu =>
            zM_essCore_of_trimmed_tail ha (h2s j).1 hu (by linarith [(hpm j).1])
              ((hpm j).2.2.2.2.2 i hi)
              (fun z hzU htail N => by
                have hpre : (∑ m ∈ Finset.Ico 1 (ksm j),
                    (holeSet a m).indicator (fun _ => (1 : ℕ)) z) ≤ r := by
                  have h0 : (∑ m ∈ Finset.Ico 1 (ksm j),
                      @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0) ≤ r :=
                    (h2s j).2.1 hzU
                  have heq : (∑ m ∈ Finset.Ico 1 (ksm j),
                      (holeSet a m).indicator (fun _ => (1 : ℕ)) z) =
                      ∑ m ∈ Finset.Ico 1 (ksm j),
                        @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0 :=
                    Finset.sum_congr rfl fun m _ => by
                      by_cases h : z ∈ holeSet a m <;> simp [h]
                  rwa [heq]
                have hsubF : Finset.Icc 1 N ⊆ Finset.Ico 1 (ksm j) ∪ Finset.Icc (ksm j) N :=
                  fun m hm => by
                    obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp hm
                    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
                have ht0 : (∑ m ∈ Finset.Icc (ksm j) N,
                    (holeSet a m).indicator (fun _ => (1 : ℕ)) z) = 0 :=
                  Finset.sum_eq_zero fun m hm => indicator_of_notMem
                    (fun h : z ∈ holeSet a m => h (htail m (Finset.mem_Icc.mp hm).1)) _
                have htot := (Finset.sum_le_sum_of_subset
                  (f := fun m => (holeSet a m).indicator (fun _ => (1 : ℕ)) z) hsubF).trans
                  (zM_sum_union_le_nat (Finset.Ico 1 (ksm j)) (Finset.Icc (ksm j) N) _)
                rw [ht0, add_zero] at htot; omega),
            fun hc => by
              have hN := hsubR r hc (ksm j)
              have hle := Finset.sum_le_sum_of_subset
                (f := fun m => (holeSet a m).indicator (fun _ => (1 : ℕ))
                  (xm + i • (rapidAngle a : UnitAddCircle)))
                (fun m hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1,
                  (Finset.mem_Ico.mp hm).2.le⟩ : Finset.Ico 1 (ksm j) ⊆ Finset.Icc 1 (ksm j))
              have heq : (∑ m ∈ Finset.Ico 1 (ksm j),
                  @ite ℕ (xm + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m)
                    (Classical.propDecidable _) 1 0) =
                  ∑ m ∈ Finset.Ico 1 (ksm j),
                    (holeSet a m).indicator (fun _ => (1 : ℕ))
                      (xm + i • (rapidAngle a : UnitAddCircle)) :=
                Finset.sum_congr rfl fun m _ => by
                  by_cases h : xm + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m <;> simp [h]
              change (∑ m ∈ Finset.Ico 1 (ksm j),
                @ite ℕ (xm + i • (rapidAngle a : UnitAddCircle) ∈ holeSet a m)
                  (Classical.propDecidable _) 1 0) ≤ r
              rw [heq]; omega⟩)
        have hval : (1 - lam) * (volume Cr1).toReal + lam * (volume Cr).toReal = y := by
          have hd : lam * ((volume Cr).toReal - (volume Cr1).toReal) =
              y - (volume Cr1).toReal := div_mul_cancel₀ _ hgap.ne'
          linarith
        rw [hval] at ht
        let times : ℕ → ℕ := fun j => Msm j - 1
        have htm : StrictMono times := fun i j hij => by
          have a1 := (hpm i).2.1; have a2 := (hpm j).2.1; have hlt := hMm hij
          dsimp [times]; omega
        have hteq : ∀ j, times j + 1 = Msm j := fun j => Nat.sub_add_cancel (hpm j).2.1
        refine ⟨xm, times, htm, ?_⟩
        change Tendsto (fun j : ℕ => birkhoffAvg α Cr (times j + 1) xm) atTop (nhds y)
        simp only [hteq]; exact ht
  · rintro y ⟨x, times, hmono, htend⟩
    have hyhi : y ≤ (volume Cr).toReal :=
      (zM_spectrum_subset_Icc_of_isClosed (zM_rapidAngle_irrational ha) hcl
        ⟨x, times, hmono, htend⟩).2
    by_cases hfin : ∃ K : ℕ, 1 ≤ K ∧ ∀ m ≥ K, x ∉ holeSet a m
    · right
      refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, hyhi⟩
      obtain ⟨K₀, hK₀1, hK₀⟩ := hfin
      have htr_tend := hGvol_tend (r - 3) id strictMono_id
      obtain ⟨K₁, hK₁⟩ := (htr_tend.eventually
        (Ioi_mem_nhds (show (volume Cr3).toReal - ε / 2 < (volume Cr3).toReal by linarith))).exists
      let K : ℕ := max (max (K₀ + 1) (K₁ + 1)) (⌈144 / ε⌉₊ + 2)
      have hev : ∀ᶠ j : ℕ in atTop,
          (volume Cr3).toReal - ε ≤ birkhoffAvg α Cr (times j + 1) x := by
        refine (hmono.tendsto_atTop.eventually
          (Filter.Ici_mem_atTop (4 ^ (K + 1) * convDen a K))).mono fun j hj => ?_
        let M : ℕ := times j + 1
        obtain ⟨k, hkK, hMlo, hMhi⟩ :=
          zM_scaleSelect ha (show 4 ^ (K + 1) * convDen a K ≤ M by
            have hj' : 4 ^ (K + 1) * convDen a K ≤ times j := hj; omega)
        have hk1 : 1 ≤ k := by omega
        obtain ⟨U, -, hUE, -, -, hUcnt, -⟩ :=
          zM_prefix_bool_equidist ha hk1 (GΦ (r - 3) k) (hGcongr (r - 3) k)
        let E : Set UnitAddCircle := {z | GΦ (r - 3) k (fun m => z ∈ holeSet a m)}
        have hEvol : (volume Cr3).toReal - ε / 2 ≤ (volume E).toReal := by
          have hcr_sub : zM_rawCounting a (r - 3) ⊆ E := fun z hz => by
            have hterm : (∑ m ∈ Finset.Ico 1 k,
                @ite ℕ (z ∈ holeSet a m) (Classical.propDecidable _) 1 0) =
                ∑ m ∈ Finset.Ico 1 k, (holeSet a m).indicator (fun _ => (1 : ℕ)) z :=
              Finset.sum_congr rfl fun m _ => by by_cases h : z ∈ holeSet a m <;> simp [h]
            dsimp [E, GΦ]; rw [hterm]
            exact (Finset.sum_le_sum_of_subset fun m hm =>
              Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1, (Finset.mem_Ico.mp hm).2.le⟩).trans
              (hz k)
          have hveq : (volume Cr3).toReal = (volume (zM_rawCounting a (r - 3))).toReal :=
            congrArg ENNReal.toReal (zM_volume_essCore (zM_isClosed_rawCounting a (r - 3)))
          have hge : (volume Cr3).toReal ≤ (volume E).toReal := by
            rw [hveq]; exact ENNReal.toReal_mono (zM_volume_ne_top E) (measure_mono hcr_sub)
          linarith
        have hhit : ∀ i < M, x + i • (α : UnitAddCircle) ∈ U →
            x + i • (α : UnitAddCircle) ∈ Cr := by
          intro i hiM hu
          refine zM_mem_countingCantor_of_lt ha (by omega : 1 ≤ r) fun N => ?_
          have hpre : (∑ m ∈ Finset.Ico 1 k,
              (holeSet a m).indicator (fun _ => (1 : ℕ)) (x + i • (α : UnitAddCircle))) ≤
              r - 3 := by
            have h0 : (∑ m ∈ Finset.Ico 1 k,
                @ite ℕ (x + i • (α : UnitAddCircle) ∈ holeSet a m)
                  (Classical.propDecidable _) 1 0) ≤ r - 3 := hUE hu
            have heq : (∑ m ∈ Finset.Ico 1 k,
                (holeSet a m).indicator (fun _ => (1 : ℕ)) (x + i • (α : UnitAddCircle))) =
                ∑ m ∈ Finset.Ico 1 k,
                  @ite ℕ (x + i • (α : UnitAddCircle) ∈ holeSet a m)
                    (Classical.propDecidable _) 1 0 :=
              Finset.sum_congr rfl fun m _ => by
                by_cases h : x + i • (α : UnitAddCircle) ∈ holeSet a m <;> simp [h]
            rwa [heq]
          have htail0 : (∑ m ∈ Finset.Icc (k + 2) N,
              (holeSet a m).indicator (fun _ => (1 : ℕ)) (x + i • (α : UnitAddCircle))) = 0 :=
            Finset.sum_eq_zero fun m hm => indicator_of_notMem (fun hH => by
              have hm2 := (Finset.mem_Icc.mp hm).1
              have hi_le : i ≤ 4 ^ m * convDen a (m - 1) :=
                (lt_trans hiM hMhi).le.trans
                  (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 4) hm2)
                    (zM_convDen_mono ha (by omega)))
              have hK0k : K₀ + 1 ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hkK
              rcases zM_forward_predecessor ha (by omega) hi_le hH with h1 | h2
              · exact hK₀ m (by omega) h1
              · exact hK₀ (m - 1) (by omega) h2) _
          have hsubF : Finset.Icc 1 N ⊆ Finset.Ico 1 k ∪ {k, k + 1} ∪ Finset.Icc (k + 2) N :=
            fun m hm => by
              obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp hm
              simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_Icc]; omega
          have h2le : (∑ m ∈ ({k, k + 1} : Finset ℕ),
              (holeSet a m).indicator (fun _ => (1 : ℕ)) (x + i • (α : UnitAddCircle))) ≤ 2 := by
            rw [Finset.sum_pair (by omega)]
            have b1 : (holeSet a k).indicator (fun _ => (1 : ℕ))
                (x + i • (α : UnitAddCircle)) ≤ 1 := by
              by_cases h : x + i • (α : UnitAddCircle) ∈ holeSet a k <;> simp [h]
            have b2 : (holeSet a (k + 1)).indicator (fun _ => (1 : ℕ))
                (x + i • (α : UnitAddCircle)) ≤ 1 := by
              by_cases h : x + i • (α : UnitAddCircle) ∈ holeSet a (k + 1) <;> simp [h]
            omega
          have htot := (Finset.sum_le_sum_of_subset
            (f := fun m => (holeSet a m).indicator (fun _ => (1 : ℕ))
              (x + i • (α : UnitAddCircle))) hsubF).trans
            ((zM_sum_union_le_nat (Finset.Ico 1 k ∪ {k, k + 1}) (Finset.Icc (k + 2) N) _).trans
              (Nat.add_le_add_right (zM_sum_union_le_nat (Finset.Ico 1 k) {k, k + 1} _) _))
          rw [htail0, add_zero] at htot; omega
        have havg_ge : birkhoffAvg α U M x ≤ birkhoffAvg α Cr M x := by
          rw [zM_birkhoffAvg_eq, zM_birkhoffAvg_eq]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
          by_cases hu : x + i • (α : UnitAddCircle) ∈ U
          · rw [indicator_of_mem hu, indicator_of_mem (hhit i (Finset.mem_range.mp hi) hu)]
          · rw [indicator_of_notMem hu]; exact indicator_nonneg (fun _ _ => zero_le_one) _
        have hμE1 : (volume E).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (zM_volume_le_one E)
        have hblk := (abs_le.mp (zM_block_to_prefix_avg (zM_convDen_pos ha k)
          ENNReal.toReal_nonneg hμE1 hUcnt x (Nat.succ_pos (times j)))).1
        have hkeps : 144 / ε < (k : ℝ) := by
          have hkn : ⌈144 / ε⌉₊ + 2 ≤ k := (le_max_right _ _).trans hkK
          have hc : 144 / ε ≤ (⌈144 / ε⌉₊ : ℝ) := Nat.le_ceil _
          have hkr : ((⌈144 / ε⌉₊ + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
          push_cast at hkr; linarith
        have herr1 : 30 * (convDen a (k - 1) : ℝ) / (convDen a k : ℝ) ≤ ε / 4 := by
          have hpow : k ≤ 16 ^ k := Nat.le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
            (Nat.pow_le_pow_left (by norm_num) k))
          have hak : (k : ℝ) ≤ (a (k - 1) : ℝ) := by
            have h1 := ha (k - 1); have he : k - 1 + 1 = k := by omega
            rw [he] at h1; exact_mod_cast hpow.trans h1
          have hst : (a (k - 1) : ℝ) * (convDen a (k - 1) : ℝ) ≤ (convDen a k : ℝ) := by
            have h1 := zM_convDen_step_ge a (k - 1); have he : k - 1 + 1 = k := by omega
            rw [he] at h1; exact_mod_cast h1
          have hm : 120 < (a (k - 1) : ℝ) * ε :=
            (div_lt_iff₀ hε).mp (lt_of_le_of_lt
              (div_le_div_of_nonneg_right (by norm_num : (120 : ℝ) ≤ 144) hε.le)
              (lt_of_lt_of_le hkeps hak))
          have hqkp : (0 : ℝ) < (convDen a k : ℝ) :=
            Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha k))
          have hqk0p : (0 : ℝ) < (convDen a (k - 1) : ℝ) :=
            Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha (k - 1)))
          rw [div_le_div_iff₀ hqkp (by norm_num)]; nlinarith
        have herr2 : (convDen a k : ℝ) / (M : ℝ) ≤ ε / 4 := by
          have hpow : k ≤ 4 ^ (k + 1) := Nat.le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
            ((Nat.pow_le_pow_left (by norm_num) k).trans
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))))
          have h4k : (k : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by exact_mod_cast hpow
          have hm : 4 < (4 : ℝ) ^ (k + 1) * ε :=
            (div_lt_iff₀ hε).mp (lt_of_le_of_lt
              (div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 144) hε.le)
              (lt_of_lt_of_le hkeps h4k))
          have hMr : (4 : ℝ) ^ (k + 1) * (convDen a k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMlo
          have hqkp : (0 : ℝ) < (convDen a k : ℝ) :=
            Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (zM_convDen_pos ha k))
          rw [div_le_div_iff₀ (show (0 : ℝ) < (M : ℝ) by positivity) (by norm_num)]; nlinarith
        linarith
      have hge : (volume Cr3).toReal - ε ≤ y := ge_of_tendsto htend hev
      linarith
    · left
      have hnotC : ∀ i : ℕ, x + i • (α : UnitAddCircle) ∉ Cr := by
        intro i hxi
        set z : UnitAddCircle := x + i • (α : UnitAddCircle)
        have hzR := hsubR r hxi
        let K : ℕ := i + 2
        have hi_lt : i < convDen a K := lt_of_lt_of_le
          (lt_of_lt_of_le Nat.lt_two_pow_self
            ((Nat.pow_le_pow_left (by norm_num) i).trans
              (Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ K))))
          (zM_convDen_ge_pow ha K)
        have hbdd : ∀ N : ℕ, (∑ m ∈ Finset.Icc (K + 1) N,
            (holeSet a m).indicator (fun _ => (1 : ℕ)) x) ≤ 2 * r := fun N => by
          have hpt : (∑ m ∈ Finset.Icc (K + 1) N,
              (holeSet a m).indicator (fun _ => (1 : ℕ)) x) ≤
              (∑ m ∈ Finset.Icc (K + 1) N,
                (holeSet a m).indicator (fun _ => (1 : ℕ)) z) +
              (∑ m ∈ Finset.Icc (K + 1) N,
                (holeSet a (m - 1)).indicator (fun _ => (1 : ℕ)) z) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun m hm => ?_
            have hmK := (Finset.mem_Icc.mp hm).1
            by_cases hxm : x ∈ holeSet a m
            · rw [indicator_of_mem hxm]
              have hzx : z - i • (α : UnitAddCircle) = x := add_sub_cancel_right x _
              have him : i < convDen a (m - 1) :=
                lt_of_lt_of_le hi_lt (zM_convDen_mono ha (by omega))
              rcases zM_backward_predecessor ha (by omega) him (hzx.symm ▸ hxm) with h1 | h2
              · rw [indicator_of_mem h1]; omega
              · rw [indicator_of_mem h2]; omega
            · rw [indicator_of_notMem hxm]; omega
          have hs1 : (∑ m ∈ Finset.Icc (K + 1) N,
              (holeSet a m).indicator (fun _ => (1 : ℕ)) z) ≤ r :=
            (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (by omega))).trans (hzR N)
          have hs2 : (∑ m ∈ Finset.Icc (K + 1) N,
              (holeSet a (m - 1)).indicator (fun _ => (1 : ℕ)) z) ≤ r := by
            let F : Finset ℕ := (Finset.Icc (K + 1) N).image (fun m => m - 1)
            have he : (∑ j ∈ F, (holeSet a j).indicator (fun _ => (1 : ℕ)) z) =
                ∑ m ∈ Finset.Icc (K + 1) N, (holeSet a (m - 1)).indicator (fun _ => (1 : ℕ)) z :=
              Finset.sum_image (f := fun j => (holeSet a j).indicator (fun _ => (1 : ℕ)) z)
                (g := fun m => m - 1) fun m₁ h1 m₂ h2 heq => by
                  have a1 := (Finset.mem_Icc.mp h1).1
                  have a2 := (Finset.mem_Icc.mp h2).1
                  have heq' : m₁ - 1 = m₂ - 1 := heq; omega
            rw [← he]
            exact (Finset.sum_le_sum_of_subset fun j hj => by
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
              obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp hm
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩).trans (hzR N)
          omega
        have hex_ge : ∀ B : ℕ, 1 ≤ B → ∃ m ≥ B, x ∈ holeSet a m := fun B hB => by
          by_contra hno
          exact hfin ⟨B, hB, fun m hm hxm => hno ⟨m, hm, hxm⟩⟩
        let build : ℕ → ℕ := fun t => Nat.rec (K + 1)
          (fun _ prev => zM_find (hex_ge (max 1 prev) (le_max_left _ _)) + 1) t
        have hbuild_ge1 : ∀ t : ℕ, 1 ≤ build t := fun t => by
          cases t <;> simp [build]
        let hit : ℕ → ℕ := fun t => zM_find (hex_ge (max 1 (build t)) (le_max_left _ _))
        have hhit_mono : StrictMono hit := strictMono_nat_of_lt_succ fun t => by
          have hsp : max 1 (build (t + 1)) ≤ hit (t + 1) :=
            (zM_find_spec (hex_ge (max 1 (build (t + 1))) (le_max_left _ _))).1
          have hnx : build (t + 1) = hit t + 1 := rfl
          have hle : build (t + 1) ≤ max 1 (build (t + 1)) := le_max_right _ _
          omega
        let Hset : Finset ℕ := (Finset.range (2 * r + 1)).image hit
        have hHcard : Hset.card = 2 * r + 1 := by
          rw [Finset.card_image_of_injOn hhit_mono.injective.injOn, Finset.card_range]
        let Nmax : ℕ := hit (2 * r)
        have hHsub : Hset ⊆ Finset.Icc (K + 1) Nmax := by
          intro m hm
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
          have htlt : t ≤ 2 * r := by have h1 := Finset.mem_range.mp ht; omega
          have hge0 : K + 1 ≤ hit 0 :=
            (le_max_right 1 (K + 1)).trans
              (zM_find_spec (hex_ge (max 1 (build 0)) (le_max_left _ _))).1
          exact Finset.mem_Icc.mpr
            ⟨hge0.trans (hhit_mono.monotone (Nat.zero_le t)), hhit_mono.monotone htlt⟩
        have hge_sum : 2 * r + 1 ≤ ∑ m ∈ Finset.Icc (K + 1) Nmax,
            (holeSet a m).indicator (fun _ => (1 : ℕ)) x := by
          calc 2 * r + 1 = ∑ _m ∈ Hset, 1 := by simp [hHcard]
            _ = ∑ m ∈ Hset, (holeSet a m).indicator (fun _ => (1 : ℕ)) x :=
                Finset.sum_congr rfl fun m hm => by
                  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hm
                  rw [indicator_of_mem
                    (zM_find_spec (hex_ge (max 1 (build t)) (le_max_left _ _))).2]
            _ ≤ _ := Finset.sum_le_sum_of_subset hHsub
        have hub := hbdd Nmax
        omega
      have hall0 : ∀ j : ℕ, birkhoffAvg α Cr (times j + 1) x = 0 := fun j => by
        rw [zM_birkhoffAvg_eq]
        rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (hnotC i) _, mul_zero]
      have htend' : Tendsto (fun j : ℕ => birkhoffAvg α Cr (times j + 1) x) atTop (nhds y) :=
        htend
      simp only [hall0] at htend'
      exact mem_singleton_iff.mpr (tendsto_nhds_unique htend' tendsto_const_nhds)

end PrivateHelpers

 
theorem birkhoffSpectrum_universal_bounds {α : ℝ} (hα : Irrational α)
    {C : Set UnitAddCircle} (hC : FatCantor C) :
    (0 : ℝ) ∈ spectrum α C ∧
      spectrum α C ⊆ Set.Icc 0 (MeasureTheory.volume C).toReal ∧
      0 < (MeasureTheory.volume C).toReal ∧
      (MeasureTheory.volume C).toReal ≤ 1 := by
  obtain ⟨hcl, hint, hpos, hle⟩ := zM_fatCantor_isClosed_and_empty_interior hC
  exact ⟨zM_zero_mem_spectrum_of_nowhereDense α hcl hint,
    zM_spectrum_subset_Icc_of_isClosed hα hcl, hpos, hle⟩

 
theorem twoPoint_spectrum_iff_pointwise_dichotomy (α : ℝ) {C : Set UnitAddCircle}
    (hC : FatCantor C) :
    spectrum α C = {0, (MeasureTheory.volume C).toReal} ↔
      (MeasureTheory.volume C).toReal ∈ spectrum α C ∧
        ∀ x : UnitAddCircle,
          Filter.Tendsto (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop (nhds 0) ∨
            Filter.Tendsto (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop
              (nhds (MeasureTheory.volume C).toReal) := by
  obtain ⟨hcl, hint, hpos, -⟩ := zM_fatCantor_isClosed_and_empty_interior hC
  constructor
  · intro heq
    refine ⟨heq ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton _),
      zM_pointwise_dichotomy_of_twoPoint α C hpos heq.subset⟩
  · rintro ⟨hmem, hdich⟩
    refine Set.Subset.antisymm ?_ fun y hy => ?_
    · rintro y ⟨x, times, hmono, htend⟩
      rcases hdich x with h0 | hμ
      · exact Set.mem_insert_iff.mpr (Or.inl
          (tendsto_nhds_unique htend (h0.comp hmono.tendsto_atTop)))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr
          (tendsto_nhds_unique htend (hμ.comp hmono.tendsto_atTop))))
    · rcases Set.mem_insert_iff.mp hy with rfl | h2
      · exact zM_zero_mem_spectrum_of_nowhereDense α hcl hint
      · rw [Set.mem_singleton_iff.mp h2]; exact hmem

 
theorem rapidAngle_irrational_and_injective :
    (∀ a : ℕ → ℕ, IsRapidQuotients a →
      Irrational (rapidAngle a) ∧
        rapidAngle a ∈ Set.Ioo (0 : ℝ) (1 / 16) ∧
        ∀ n : ℕ, 0 < convErr a n ∧
          (convDen a (n + 1) : ℝ) * convErr a n +
            (convDen a n : ℝ) * convErr a (n + 1) = 1) ∧
    Set.InjOn rapidAngle {a : ℕ → ℕ | IsRapidQuotients a} :=
  ⟨fun a ha => ⟨zM_rapidAngle_irrational ha, zM_rapidAngle_mem_Ioo ha,
    fun n => ⟨zM_convErr_pos ha n, zM_convErr_conservation a n⟩⟩,
    zM_rapidAngle_injOn⟩

 
theorem twoPoint_spectrum_harmonicCantor {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    FatCantor (harmonicCantor a k₀) ∧
      1 - 1 / (6 * (4 : ℝ) ^ k₀) < (MeasureTheory.volume (harmonicCantor a k₀)).toReal ∧
      (MeasureTheory.volume (harmonicCantor a k₀)).toReal < 1 ∧
      spectrum (rapidAngle a) (harmonicCantor a k₀) =
        {0, (MeasureTheory.volume (harmonicCantor a k₀)).toReal} ∧
      (∀ x : UnitAddCircle,
        Filter.Tendsto
          (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
          Filter.atTop (nhds 0) ∨
        Filter.Tendsto
          (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
          Filter.atTop (nhds (MeasureTheory.volume (harmonicCantor a k₀)).toReal)) ∧
      Dense {x : UnitAddCircle | Filter.Tendsto
        (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
        Filter.atTop (nhds 0)} ∧
      MeasureTheory.volume {x : UnitAddCircle | Filter.Tendsto
        (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
        Filter.atTop (nhds 0)} = 0 ∧
      MeasureTheory.volume {x : UnitAddCircle | Filter.Tendsto
        (fun n : ℕ => birkhoffAvg (rapidAngle a) (harmonicCantor a k₀) (n + 1) x)
        Filter.atTop (nhds (MeasureTheory.volume (harmonicCantor a k₀)).toReal)} = 1 := by
  let α : ℝ := rapidAngle a
  let C : Set UnitAddCircle := harmonicCantor a k₀
  obtain ⟨hFC, hv1, hv2⟩ := zM_harmonicCantor_fatCantor ha hk₀
  obtain ⟨hconv, hdiv⟩ := zM_harmonic_pointwise ha hk₀
  have hdich : ∀ x : UnitAddCircle,
      Filter.Tendsto (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop (nhds 0) ∨
        Filter.Tendsto (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop
          (nhds (MeasureTheory.volume C).toReal) := fun x => by
    by_cases hb : ∃ B : ℝ, ∀ N : ℕ,
        (∑ k ∈ Finset.Icc k₀ N,
          (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) x) ≤ B
    · exact Or.inr (hconv x hb)
    · left
      have h0 : ∀ n : ℕ, birkhoffAvg α C (n + 1) x = 0 := hdiv x hb
      have hfun : (fun n : ℕ => birkhoffAvg α C (n + 1) x) = fun _ => 0 := funext h0
      rw [hfun]; exact tendsto_const_nhds
  let FinH : Set UnitAddCircle := {z | ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, z ∉ holeSet a k}
  have hFin_sub : FinH ⊆ {x : UnitAddCircle | Filter.Tendsto
      (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop
      (nhds (MeasureTheory.volume C).toReal)} := by
    rintro x ⟨K, -, hK⟩
    refine hconv x ⟨(K : ℝ), fun N => ?_⟩
    calc (∑ k ∈ Finset.Icc k₀ N,
            (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) x)
        = ∑ k ∈ (Finset.Icc k₀ N).filter (fun k => k ≤ K),
            (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k ≤ K
          · rw [if_pos hk]
          · rw [if_neg hk]; exact Set.indicator_of_notMem (hK k (by omega)) _
      _ ≤ ∑ k ∈ Finset.Icc k₀ K,
            (holeSet a k).indicator (fun _ => (1 : ℝ) / (k : ℝ)) x :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1,
              (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
      _ ≤ ∑ _k ∈ Finset.Icc k₀ K, (1 : ℝ) := Finset.sum_le_sum fun k hk => by
          have hk1 : 1 ≤ k := le_trans hk₀ (Finset.mem_Icc.mp hk).1
          by_cases h : x ∈ holeSet a k
          · rw [Set.indicator_of_mem h]
            exact div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity)
          · rw [Set.indicator_of_notMem h]; exact zero_le_one
      _ = ((Finset.Icc k₀ K).card : ℝ) := by simp
      _ ≤ (K : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : K + 1 - k₀ ≤ K)
  have hbc : MeasureTheory.volume FinHᶜ = 0 := zM_borel_cantelli_finHit ha
  have hpos_μ : 0 < (MeasureTheory.volume C).toReal :=
    (zM_fatCantor_isClosed_and_empty_interior hFC).2.2.1
  have hzero_null : MeasureTheory.volume {x : UnitAddCircle | Filter.Tendsto
      (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop (nhds 0)} = 0 := by
    refine MeasureTheory.measure_mono_null (t := FinHᶜ) (fun x hx hxF => ?_) hbc
    have heq := tendsto_nhds_unique hx (hFin_sub hxF)
    linarith
  have hfull_one : MeasureTheory.volume {x : UnitAddCircle | Filter.Tendsto
      (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop
      (nhds (MeasureTheory.volume C).toReal)} = 1 := by
    refine le_antisymm (zM_volume_le_one _) ?_
    have hcov : (Set.univ : Set UnitAddCircle) ⊆
        {x : UnitAddCircle | Filter.Tendsto
          (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop
          (nhds (MeasureTheory.volume C).toReal)} ∪ FinHᶜ := fun x _ => by
      by_cases hx : x ∈ FinH
      · exact Or.inl (hFin_sub hx)
      · exact Or.inr hx
    calc (1 : ENNReal) = MeasureTheory.volume (Set.univ : Set UnitAddCircle) := zM_volume_univ.symm
      _ ≤ MeasureTheory.volume {x : UnitAddCircle | Filter.Tendsto
            (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop
            (nhds (MeasureTheory.volume C).toReal)} + MeasureTheory.volume FinHᶜ :=
          (MeasureTheory.measure_mono hcov).trans (MeasureTheory.measure_union_le _ _)
      _ = _ := by rw [hbc, add_zero]
  have hμ_mem : (MeasureTheory.volume C).toReal ∈ spectrum α C := by
    obtain ⟨x, hx⟩ := MeasureTheory.nonempty_of_measure_ne_zero
      (show MeasureTheory.volume {x : UnitAddCircle | Filter.Tendsto
        (fun n : ℕ => birkhoffAvg α C (n + 1) x) Filter.atTop
        (nhds (MeasureTheory.volume C).toReal)} ≠ 0 by rw [hfull_one]; exact one_ne_zero)
    exact ⟨x, id, strictMono_id, hx⟩
  have hspec : spectrum α C = {0, (MeasureTheory.volume C).toReal} :=
    (twoPoint_spectrum_iff_pointwise_dichotomy α hFC).mpr ⟨hμ_mem, hdich⟩
  exact ⟨hFC, hv1, hv2, hspec, hdich, zM_harmonic_zero_set_dense ha hk₀, hzero_null, hfull_one⟩

 
theorem fullInterval_spectrum_intervalCantor {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    FatCantor (intervalCantor a k₀) ∧
      1 - 1 / (6 * (4 : ℝ) ^ (k₀ - 1)) < (MeasureTheory.volume (intervalCantor a k₀)).toReal ∧
      (MeasureTheory.volume (intervalCantor a k₀)).toReal < 1 ∧
      spectrum (rapidAngle a) (intervalCantor a k₀) =
        Set.Icc 0 (MeasureTheory.volume (intervalCantor a k₀)).toReal := by
  obtain ⟨hFC, hv1, hv2⟩ := zM_rawInterval_fatCantor ha hk₀
  exact ⟨hFC, hv1, hv2, zM_intervalCantor_spectrum ha hk₀⟩

 
theorem gapped_intermediate_spectrum_countingCantor {a : ℕ → ℕ} (ha : IsRapidQuotients a)
    {r : ℕ} (hr : 3 ≤ r) :
    FatCantor (countingCantor a r) ∧
      5 / 6 < (MeasureTheory.volume (countingCantor a (r - 3))).toReal ∧
      (MeasureTheory.volume (countingCantor a (r - 3))).toReal <
        (MeasureTheory.volume (countingCantor a (r - 1))).toReal ∧
      (MeasureTheory.volume (countingCantor a (r - 1))).toReal <
        (MeasureTheory.volume (countingCantor a r)).toReal ∧
      (MeasureTheory.volume (countingCantor a r)).toReal < 1 ∧
      ({(0 : ℝ)} ∪ Set.Icc (MeasureTheory.volume (countingCantor a (r - 1))).toReal
        (MeasureTheory.volume (countingCantor a r)).toReal) ⊆
        spectrum (rapidAngle a) (countingCantor a r) ∧
      spectrum (rapidAngle a) (countingCantor a r) ⊆
        ({(0 : ℝ)} ∪ Set.Icc (MeasureTheory.volume (countingCantor a (r - 3))).toReal
          (MeasureTheory.volume (countingCantor a r)).toReal) ∧
      spectrum (rapidAngle a) (countingCantor a r) ≠
        {0, (MeasureTheory.volume (countingCantor a r)).toReal} ∧
      spectrum (rapidAngle a) (countingCantor a r) ≠
        Set.Icc 0 (MeasureTheory.volume (countingCantor a r)).toReal := by
  obtain ⟨hFC_all, hmono⟩ := zM_countingCantor_fatCantor_and_mono ha
  obtain ⟨hinc1, hinc2⟩ := zM_countingCantor_spectrum ha hr
  have hv56 := (hFC_all (r - 3)).2.1
  have hlt1 : (MeasureTheory.volume (countingCantor a (r - 3))).toReal <
      (MeasureTheory.volume (countingCantor a (r - 1))).toReal := hmono (by omega)
  have hlt2 : (MeasureTheory.volume (countingCantor a (r - 1))).toReal <
      (MeasureTheory.volume (countingCantor a r)).toReal := hmono (by omega)
  have hne_two : spectrum (rapidAngle a) (countingCantor a r) ≠
      {0, (MeasureTheory.volume (countingCantor a r)).toReal} := by
    intro heq
    have hmem : (MeasureTheory.volume (countingCantor a (r - 1))).toReal ∈
        spectrum (rapidAngle a) (countingCantor a r) :=
      hinc1 (Or.inr ⟨le_rfl, hlt2.le⟩)
    rw [heq] at hmem
    rcases Set.mem_insert_iff.mp hmem with h0 | h1
    · linarith
    · linarith [Set.mem_singleton_iff.mp h1]
  have hne_int : spectrum (rapidAngle a) (countingCantor a r) ≠
      Set.Icc 0 (MeasureTheory.volume (countingCantor a r)).toReal := by
    intro heq
    have hmem : (1 / 2 : ℝ) ∈ spectrum (rapidAngle a) (countingCantor a r) := by
      rw [heq]; exact ⟨by norm_num, by linarith⟩
    rcases hinc2 hmem with h0 | ⟨hlo, _⟩
    · linarith [Set.mem_singleton_iff.mp h0]
    · linarith
  exact ⟨(hFC_all r).1, hv56, hlt1, hlt2, (hFC_all r).2.2, hinc1, hinc2, hne_two, hne_int⟩

 
theorem simultaneous_extremal_spectra_near_full_measure :
    ∃ α : ℝ, Irrational α ∧ ∀ ε : ℝ, 0 < ε →
      (∃ C₁ : Set UnitAddCircle, FatCantor C₁ ∧
        1 - ε < (MeasureTheory.volume C₁).toReal ∧
        spectrum α C₁ = {0, (MeasureTheory.volume C₁).toReal}) ∧
      (∃ C₂ : Set UnitAddCircle, FatCantor C₂ ∧
        1 - ε < (MeasureTheory.volume C₂).toReal ∧
        spectrum α C₂ = Set.Icc 0 (MeasureTheory.volume C₂).toReal) := by
  let a : ℕ → ℕ := fun n => 16 ^ (n + 1)
  have ha : IsRapidQuotients a := fun _ => le_rfl
  refine ⟨rapidAngle a, zM_rapidAngle_irrational ha, fun ε hε => ?_⟩
  let k₀ : ℕ := ⌈1 / ε⌉₊ + 2
  have hk₀ : 1 ≤ k₀ := by omega
  have htail : 1 / (6 * (4 : ℝ) ^ (k₀ - 1)) < ε := by
    have hpow : ⌈1 / ε⌉₊ + 1 ≤ 4 ^ (k₀ - 1) :=
      Nat.le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_left (by norm_num) (k₀ - 1)))
    have hgt : 1 / ε < 6 * (4 : ℝ) ^ (k₀ - 1) := by
      have hc : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hpr : ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (k₀ - 1) := by exact_mod_cast hpow
      push_cast at hpr; linarith
    have hm := (div_lt_iff₀ hε).mp hgt
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have htail2 : 1 / (6 * (4 : ℝ) ^ k₀) < ε :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k₀ 1))
        (by norm_num))) htail
  obtain ⟨hFC1, hv1, -, hsp1, -⟩ := twoPoint_spectrum_harmonicCantor ha hk₀
  obtain ⟨hFC2, hv2, -, hsp2⟩ := fullInterval_spectrum_intervalCantor ha hk₀
  exact ⟨⟨harmonicCantor a k₀, hFC1, by linarith, hsp1⟩,
    ⟨intervalCantor a k₀, hFC2, by linarith, hsp2⟩⟩

 
theorem mathoverflow_355860 :
    (∃ (α : ℝ) (C : Set UnitAddCircle), Irrational α ∧ FatCantor C ∧
      spectrum α C = {0, (MeasureTheory.volume C).toReal}) ∧
    (∃ (α : ℝ) (C : Set UnitAddCircle), Irrational α ∧ FatCantor C ∧
      spectrum α C = Set.Icc 0 (MeasureTheory.volume C).toReal) := by
  let a : ℕ → ℕ := fun n => 16 ^ (n + 1)
  have ha : IsRapidQuotients a := fun _ => le_rfl
  have hα : Irrational (rapidAngle a) := zM_rapidAngle_irrational ha
  obtain ⟨hFC1, -, -, hsp1, -⟩ := twoPoint_spectrum_harmonicCantor ha le_rfl
  obtain ⟨hFC2, -, -, hsp2⟩ := fullInterval_spectrum_intervalCantor ha le_rfl
  exact ⟨⟨rapidAngle a, harmonicCantor a 1, hα, hFC1, hsp1⟩,
    ⟨rapidAngle a, intervalCantor a 1, hα, hFC2, hsp2⟩⟩

end Mathoverflow355860

theorem OMA.solution : type_of% @OMA.S_mo_355860.main :=
  Mathoverflow355860.mathoverflow_355860
