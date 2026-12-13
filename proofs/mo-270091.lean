/-
SPDX-License-Identifier: Apache-2.0
Formal statement by romechenko (upstream commit d23b2a92fa179693625896f543b4d8735cd6f240).
Proof from @asieke (PR #261835, commit 55ce4893c8fc84c38e1b4cfcc2b9dbbe9be245bf).
Source: https://github.com/lefttosolve2/open-math-agents/blob/55ce4893c8fc84c38e1b4cfcc2b9dbbe9be245bf/proofs/mo-270091.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_270091

/-!
We construct a separable metrizable complex vector space that admits only
scalar continuous endomorphisms. Its completion has trivial dual, so that
every nonzero operator on the completion has large rank. Diagonalizing
over the operators excludes all the nonscalar ones on the dense subspace.
-/

noncomputable section
namespace ScalarOnly

open MeasureTheory Set Metric Topology Filter UniformSpace TopologicalSpace

def μ : Measure ℝ := volume.restrict (Ioc 0 1)
instance finiteμ : IsFiniteMeasure μ := by unfold μ; infer_instance

abbrev Raw := ℝ →ₘ[μ] ℂ

def gap (f g : Raw) (t : ℝ) := min (dist (f t) (g t)) 1

lemma gapInt (f g : Raw) : Integrable (gap f g) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    ((f.aestronglyMeasurable.dist g.aestronglyMeasurable).aemeasurable.min
      aemeasurable_const).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  simp [gap, Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]

instance rawMetric : PseudoMetricSpace Raw where
  dist f g := ∫ t, gap f g t ∂μ
  dist_self f := by simp [gap]
  dist_comm f g := by simp only [gap, dist_comm (f _) (g _)]
  dist_triangle f g h := by
    rw [← integral_add (gapInt f g) (gapInt g h)]
    refine integral_mono (gapInt f h) ((gapInt f g).add (gapInt g h)) fun t => ?_
    simp only [gap]
    have := dist_triangle (f t) (g t) (h t)
    have := dist_nonneg (x := f t) (y := g t)
    have := dist_nonneg (x := g t) (y := h t)
    grind

lemma raw_translate (x y z : Raw) : dist (x - z) (y - z) = dist x y := by
  apply integral_congr_ae
  filter_upwards [AEEqFun.coeFn_sub x z, AEEqFun.coeFn_sub y z] with t hx hy
  simp only [gap, hx, hy, Pi.sub_apply, dist_sub_right]

instance rawUniform : IsUniformAddGroup Raw where
  uniformContinuous_sub := by
    refine Metric.uniformContinuous_iff.mpr fun ε h => ⟨ε / 2, by positivity, ?_⟩
    rintro ⟨x, y⟩ ⟨a, b⟩ hab
    rw [Prod.dist_eq, max_lt_iff] at hab
    refine lt_of_le_of_lt (dist_triangle _ (a - y) _) ?_
    change dist (x - y) (a - y) + dist (a - y) (a - b) < ε
    rw [raw_translate, show dist (a-y) (a-b) = dist y b by
      rw [← raw_translate _ _ (a-y-b)]
      rw [dist_comm y b]
      congr 1 <;> abel]
    simpa only [add_halves] using add_lt_add hab.1 hab.2

lemma raw_scale (c : ℂ) (x y : Raw) :
    dist (c • x) (c • y) ≤ (‖c‖ + 1) * dist x y := by
  change (∫ t, gap _ _ t ∂μ) ≤ _ * ∫ t, gap _ _ t ∂μ
  rw [← integral_const_mul]
  refine integral_mono_ae (gapInt _ _) ((gapInt _ _).const_mul _) ?_
  filter_upwards [AEEqFun.coeFn_smul c x, AEEqFun.coeFn_smul c y] with t hx hy
  simp only [gap, hx, hy, Pi.smul_apply, dist_eq_norm, ← smul_sub, norm_smul]
  have := norm_nonneg c
  have := norm_nonneg (x t - y t)
  rcases le_total ‖x t - y t‖ 1 with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by nlinarith)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

instance rawUC : UniformContinuousConstSMul ℂ Raw where
  uniformContinuous_const_smul c :=
    (LipschitzWith.of_dist_le_mul (K := ‖c‖₊ + 1) (raw_scale c)).uniformContinuous

abbrev Big := Completion Raw

set_option maxHeartbeats 800000 in
lemma big_scale (c : ℂ) (x y : Big) :
    dist (c • x) (c • y) ≤ (‖c‖ + 1) * dist x y := by
  refine Completion.induction_on₂ x y (isClosed_le
    ((continuous_fst.const_smul c).dist (continuous_snd.const_smul c))
    (continuous_const.mul (continuous_fst.dist continuous_snd))) ?_
  intro a b
  rw [← Completion.coe_smul, ← Completion.coe_smul, Completion.dist_eq, Completion.dist_eq]
  exact raw_scale c a b

end ScalarOnly
namespace ScalarOnly
open MeasureTheory Set Metric Topology Filter UniformSpace TopologicalSpace

lemma raw_lim (x : Raw) (d : ℂ) :
    Tendsto (fun c : ℂ => dist (c • x) (d • x)) (𝓝 d) (𝓝 0) := by
  let F := fun (c : ℂ) (t : ℝ) => min (dist (c • x t) (d • x t)) 1
  have he (c : ℂ) : gap (c • x) (d • x) =ᵐ[μ] F c := by
    filter_upwards [AEEqFun.coeFn_smul c x, AEEqFun.coeFn_smul d x] with t ht hu
    simp only [F, gap, ht, hu, Pi.smul_apply]
  have hd : (∫ t, F d t ∂μ) = 0 := by simp [F]
  simp_rw [show ∀ c : ℂ, dist (c • x) (d • x) = ∫ t, F c t ∂μ from
    fun c => integral_congr_ae (he c)]
  rw [← hd]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun c => (gapInt (c • x) (d • x)).aestronglyMeasurable.congr (he c))
    (.of_forall fun c => .of_forall fun t => ?_) (integrable_const _) (.of_forall fun t => ?_)
  · simp [F, Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
  · exact (show Continuous fun c => F c t by unfold F; fun_prop).tendsto d

lemma big_lim (x : Big) (d : ℂ) : Tendsto (fun c : ℂ => c • x) (𝓝 d) (𝓝 (d • x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hpos : 0 < 4 * (‖d‖ + 2) := by positivity
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x
    (show 0 < ε / (4 * (‖d‖ + 2)) by positivity)
  change dist x (y : Big) < _ at hy
  have hb := (lt_div_iff₀ hpos).mp hy
  filter_upwards [(raw_lim y d).eventually (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity)),
    (continuous_norm.tendsto d).eventually (gt_mem_nhds (show ‖d‖ < ‖d‖ + 1 by linarith))]
      with c hc hn
  have hmid : dist (c • (y : Big)) (d • (y : Big)) < ε / 2 := by
    rw [← Completion.coe_smul, ← Completion.coe_smul, Completion.dist_eq]
    exact hc
  refine lt_of_le_of_lt (dist_triangle _ (c • (y : Big)) _) ?_
  refine lt_of_le_of_lt (add_le_add (big_scale c _ _) (dist_triangle _ (d • (y : Big)) _)) ?_
  rw [dist_comm (d • (y : Big))]
  refine lt_of_le_of_lt (add_le_add le_rfl (add_le_add le_rfl (big_scale d _ _))) ?_
  change ‖c‖ < ‖d‖ + 1 at hn
  nlinarith [dist_nonneg (x := x) (y := (y : Big))]

set_option maxHeartbeats 600000 in
instance bigCS : ContinuousSMul ℂ Big where
  continuous_smul := by
    refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨d, x⟩
    have ht := (big_lim x d).comp (continuous_fst.tendsto (d,x))
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun p => (dist_triangle _ (p.1 • x) _).trans (add_le_add (big_scale p.1 p.2 x) le_rfl)) ?_
    have ht' := tendsto_iff_dist_tendsto_zero.mp ht
    have hn' : Tendsto (fun p : ℂ × Big => (‖p.1‖ + 1) * dist p.2 x) (𝓝 (d, x)) (𝓝 0) := by
      simpa using! ((continuous_fst.norm.add (continuous_const (y := (1 : ℝ)))).mul
        (continuous_snd.dist (continuous_const (y := x)))).tendsto (d, x)
    simpa only [zero_add] using! hn'.add ht'

end ScalarOnly
namespace ScalarOnly
open MeasureTheory Set Metric Topology Filter UniformSpace TopologicalSpace

def cut (s : ℝ) : Raw :=
  AEEqFun.mk ((Ioc 0 s).indicator fun _ => (1 : ℂ))
    ((measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)

def jump (s : ℝ) : Big := ↑(cut s)

lemma jump_zero : jump 0 = 0 := by
  have h : cut 0 = 0 := by
    apply AEEqFun.ext
    unfold cut
    refine (AEEqFun.coeFn_mk _ _).trans ?_
    simpa using! (AEEqFun.coeFn_zero (μ := μ) (β := ℂ)).symm
  rw [jump, h]
  rfl

lemma jump_one : dist (jump 1) (jump 0) = 1 := by
  unfold jump
  rw [Completion.dist_eq]
  change (∫ t, gap (cut 1) (cut 0) t ∂μ) = 1
  have h : (∫ _ : ℝ, (1 : ℝ) ∂μ) = 1 := by
    simp [μ, Real.volume_real_Ioc]
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [show (cut 1 : ℝ → ℂ) =ᵐ[μ] _ from AEEqFun.coeFn_mk _ _,
    show (cut 0 : ℝ → ℂ) =ᵐ[μ] _ from AEEqFun.coeFn_mk _ _,
    show ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with t ht hu hv
  simp [gap, ht, hu, hv]

lemma jump_le (c : ℂ) {a b : ℝ} (h : a ≤ b) :
    dist (c • jump a) (c • jump b) ≤ b - a := by
  unfold jump
  rw [← Completion.coe_smul, ← Completion.coe_smul, Completion.dist_eq]
  have hi : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const _).indicator measurableSet_Ioc
  refine le_trans (integral_mono_ae (gapInt (c • cut a) (c • cut b)) hi ?_) ?_
  · filter_upwards [AEEqFun.coeFn_smul c (cut a), AEEqFun.coeFn_smul c (cut b),
      show (cut a : ℝ → ℂ) =ᵐ[μ] _ from AEEqFun.coeFn_mk _ _,
      show (cut b : ℝ → ℂ) =ᵐ[μ] _ from AEEqFun.coeFn_mk _ _] with t ht hu hv hw
    by_cases h' : t ∈ Ioc a b
    · simpa only [gap, indicator_of_mem h', Pi.one_apply] using min_le_right
        (dist ((c • cut a : Raw) t) ((c • cut b : Raw) t)) 1
    · have he : t ∈ Ioc 0 a ↔ t ∈ Ioc 0 b := by simp only [mem_Ioc] at *; grind
      simp only [gap, ht, hu, Pi.smul_apply, hv, hw, indicator_apply, he, h']
      simp
  · rw [integral_indicator_one measurableSet_Ioc]
    refine le_trans (b := volume.real (Ioc a b)) ?_ (by
      rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr h)])
    exact ENNReal.toReal_mono (measure_Ioc_lt_top.ne) (Measure.restrict_le_self _)

lemma jump_bound (c : ℂ) (a b : ℝ) :
    dist (c • jump a) (c • jump b) ≤ dist a b := by
  rcases le_total a b with h|h
  · rw [dist_comm a, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    exact jump_le c h
  · rw [dist_comm (c • jump a), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    exact jump_le c h

def lake : Submodule ℂ Big := (Submodule.span ℂ (range jump)).topologicalClosure

lemma lakeClosed : IsClosed (lake : Set Big) := Submodule.isClosed_topologicalClosure _

instance lakeComplete : CompleteSpace lake := @IsClosed.completeSpace_coe _ _ _ _ lakeClosed

instance lakeSep : SeparableSpace lake := by
  have hc : Continuous jump := by
    apply LipschitzWith.continuous (K := 1)
    exact LipschitzWith.of_dist_le_mul fun a b => by simpa using jump_bound 1 a b
  exact (isSeparable_range hc).span.closure.separableSpace

def wave (s : ℝ) : lake :=
  ⟨jump s, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self _))⟩

instance lakeNon : Nontrivial lake := by
  refine ⟨wave 1, wave 0, fun h => ?_⟩
  have he : jump 1 = jump 0 := congrArg Subtype.val h
  have := jump_one
  simp [he] at this

end ScalarOnly
namespace ScalarOnly
open Set Metric Topology Filter TopologicalSpace

set_option maxHeartbeats 700000 in
lemma dual_zero (f : lake →L[ℂ] ℂ) : f = 0 := by
  obtain ⟨δ, hd, h⟩ := Metric.continuous_iff.mp f.continuous 0 1 zero_lt_one
  have hl : IsLocallyConstant (fun s => f (wave s)) := by
    intro S
    refine Metric.isOpen_iff.mpr fun s hs => ⟨δ, hd, ?_⟩
    intro t ht
    have he : f (wave t) = f (wave s) := by
      by_contra hne
      let c := (f (wave t) - f (wave s))⁻¹
      have hx : dist (c • wave t - c • wave s) 0 ≤ dist t s := by
        have hi : ∀ x y : lake, dist (x-y) 0 = dist x y := by
          intro x y
          have ht' : ∀ a b z : Big, dist (a - z) (b - z) = dist a b := by
            intro a b z
            refine UniformSpace.Completion.induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) ?_
            intro i
            refine UniformSpace.Completion.induction_on₂ b z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
            intro j k
            simp only [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.dist_eq, raw_translate]
          simpa only [sub_self] using! ht' x y y
        rw [hi]
        exact jump_bound c t s
      have hb := h _ (lt_of_le_of_lt hx ht)
      rw [map_sub, map_smul, map_smul, map_zero, dist_zero_right, ← smul_sub, smul_eq_mul,
        inv_mul_cancel₀ (sub_ne_zero.mpr hne), norm_one] at hb
      exact (lt_irrefl _ hb)
    change f (wave t) ∈ S
    rwa [he]
  have h0 : wave 0 = 0 := Subtype.ext jump_zero
  have hker : lake ≤ (LinearMap.ker f.toLinearMap).map lake.subtype := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (lakeClosed.isClosedMap_subtype_val _ f.isClosed_ker)
    rintro _ ⟨s, rfl⟩
    refine ⟨wave s, ?_, rfl⟩
    change f (wave s) = 0
    exact (hl.apply_eq_of_preconnectedSpace s 0).trans (by rw [h0, map_zero])
  ext x
  obtain ⟨y, hy, hyx⟩ := hker x.property
  have he : y = x := Subtype.ext hyx
  subst y
  exact hy

end ScalarOnly
namespace ScalarOnly
open Set Metric Topology Filter TopologicalSpace

variable {E : Type} [AddCommGroup E] [Module ℂ E] [MetricSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

lemma tiny_escape (T : E →L[ℂ] E) (ht : ¬ FiniteDimensional ℂ (LinearMap.range T.toLinearMap))
    (p : Submodule ℂ E) [FiniteDimensional ℂ p] (x : E) (ε : ℝ) (he : 0 < ε) :
    ∃ y, dist y x < ε ∧ T y ∉ p := by
  by_contra! bad
  apply ht
  apply Submodule.finiteDimensional_of_le (S₂ := p)
  rintro _ ⟨z, rfl⟩
  have htend := (show Continuous (fun c : ℂ => x + c • z) by fun_prop).tendsto 0
  rw [zero_smul, add_zero] at htend
  obtain ⟨c, hc, h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)).and
    ((htend.eventually (ball_mem_nhds x he)).filter_mono nhdsWithin_le_nhds)).exists
  have hi := bad _ (mem_ball.mp h)
  rw [map_add, map_smul] at hi
  have hx := bad x (by simpa)
  exact (p.smul_mem_iff (show c ≠ 0 from hc)).mp ((p.add_mem_iff_right hx).mp hi)

lemma perturb_fin (T : E →L[ℂ] E) (ht : ¬ FiniteDimensional ℂ (LinearMap.range T.toLinearMap))
    (ε : ℝ) (he : 0 < ε) (n : ℕ) (x : Fin n → E) :
    ∃ y : Fin n → E, (∀ i, dist (y i) (x i) < ε) ∧ LinearIndependent ℂ (T ∘ y) := by
  induction n with
  | zero => exact ⟨x, fun _ => by simpa, linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨y, hy, hi⟩ := ih (Fin.tail x)
    have : FiniteDimensional ℂ (Submodule.span ℂ (range (T ∘ y))) := FiniteDimensional.span_of_finite ℂ (finite_range _)
    obtain ⟨z, hz, hz'⟩ := tiny_escape T ht (Submodule.span ℂ (range (T ∘ y))) (x 0) ε he
    refine ⟨Fin.cons z y, ?_, linearIndependent_finSucc.mpr ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ i => simpa [Fin.tail] using hy i
    · have heq : Fin.tail (T ∘ Fin.cons z y) = T ∘ y := by ext i; simp [Fin.tail]
      rw [heq]
      exact ⟨hi, by simpa using hz'⟩

lemma perturb {I : Type} [Finite I] (T : E →L[ℂ] E)
    (ht : ¬ FiniteDimensional ℂ (LinearMap.range T.toLinearMap))
    (ε : ℝ) (he : 0 < ε) (x : I → E) :
    ∃ y : I → E, (∀ i, dist (y i) (x i) < ε) ∧ LinearIndependent ℂ (T ∘ y) := by
  let e := Finite.equivFin I
  obtain ⟨y, hy, hi⟩ := perturb_fin T ht ε he _ (x ∘ e.symm)
  exact ⟨y ∘ e, fun i => by simpa using hy (e i), hi.comp e e.injective⟩

abbrev Bits := ℕ → Bool

def trunc (s : Finset ℕ) (x : Bits) : s → Bool := fun i => x i

lemma trunc_cont (s : Finset ℕ) : Continuous (trunc s) :=
  continuous_pi fun i => continuous_apply i.val

omit [AddCommGroup E] [Module ℂ E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] in
lemma enough_bits (f : C(Bits, E)) (ε : ℝ) (he : 0 < ε) :
    ∃ t : Finset ℕ, ∀ x y, trunc t x = trunc t y → dist (f x) (f y) < ε := by
  let S := {p : Bits × Bits | ε ≤ dist (f p.1) (f p.2)}
  have hs : IsCompact S :=
    (isClosed_le continuous_const ((f.continuous.comp continuous_fst).dist
      (f.continuous.comp continuous_snd))).isCompact
  obtain ⟨t, h⟩ := hs.elim_finite_subcover (fun i => {p : Bits × Bits | p.1 i ≠ p.2 i})
    (fun i => isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)) (by
      rintro ⟨x, y⟩ hxy
      have hne : x ≠ y := by
        rintro rfl
        exact (not_le.mpr he) (by simpa [S] using hxy)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨t, fun x y hxy => lt_of_not_ge fun hn => ?_⟩
  obtain ⟨i, hi, hne⟩ := mem_iUnion₂.mp (h (show (x,y) ∈ S from hn))
  exact hne (congrFun hxy ⟨i, hi⟩)

end ScalarOnly
namespace ScalarOnly
open Set Metric Topology Filter TopologicalSpace

variable {E : Type} [AddCommGroup E] [Module ℂ E] [MetricSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

lemma ind_open (I : Type) [Fintype I] : IsOpen {v : I → E | LinearIndependent ℂ v} := by
  classical
  let S := {p : (I → E) × (I → ℂ) | ∑ i, p.2 i • p.1 i ≠ (0 : E)}
  have hs : IsOpen S := isOpen_ne_fun (by fun_prop) continuous_const
  refine isOpen_iff_forall_mem_open.mpr fun v hv => ?_
  have hli : LinearIndependent ℂ v := hv
  obtain ⟨u, w, hu, -, hvu, hsw, hx⟩ := generalized_tube_lemma (isCompact_singleton (x := v))
    (isCompact_sphere (0 : I → ℂ) 1) hs (by
      rintro ⟨x,c⟩ ⟨hx,hc⟩
      change x = v at hx
      subst x
      intro hz
      have he : c = 0 := funext (Fintype.linearIndependent_iff.mp hli c hz)
      simp [he] at hc)
  refine ⟨u, ?_, hu, hvu (mem_singleton _)⟩
  intro y hy
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr fun h => hi (congrFun h i)
  have hb : (‖c‖ : ℂ)⁻¹ • c ∈ sphere 0 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]
  have hnz := hx (mk_mem_prod hy (hsw hb))
  apply hnz
  change ∑ j, ((‖c‖ : ℂ)⁻¹ • c) j • y j = 0
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hc, smul_zero]

def separate (T : E →L[ℂ] E) (k : ℕ × Finset ℕ) : Set C(Bits,E) :=
  {f | ∀ x : Fin k.1 → Bits, Function.Injective (trunc k.2 ∘ x) →
    LinearIndependent ℂ (fun i => T (f (x i)))}

lemma sep_open (T : E →L[ℂ] E) (k : ℕ × Finset ℕ) : IsOpen (separate T k) := by
  let P := fun p : C(Bits,E) × (Fin k.1 → Bits) => trunc k.2 ∘ p.2
  have hp : Continuous P := continuous_pi fun i =>
    (trunc_cont k.2).comp ((continuous_apply i).comp continuous_snd)
  have hc : IsClosed {p | Function.Injective (P p)} :=
    (isClosed_discrete {v : Fin k.1 → (k.2 → Bool) | Function.Injective v}).preimage hp
  let F := fun p : C(Bits,E) × (Fin k.1 → Bits) => fun i => T (p.1 (p.2 i))
  have hf : Continuous F := continuous_pi fun i =>
    T.continuous.comp (continuous_fst.eval ((continuous_apply i).comp continuous_snd))
  have ho := (ind_open (E := E) (Fin k.1)).preimage hf
  have hj := isClosedMap_fst_of_compactSpace _ (hc.inter ho.isClosed_compl)
  rw [← isClosed_compl_iff]
  convert hj using 1
  ext f
  simp [separate, P, F]

lemma sep_dense (T : E →L[ℂ] E) (ht : ¬ FiniteDimensional ℂ (LinearMap.range T.toLinearMap))
    (k : ℕ × Finset ℕ) : Dense (separate T k) := by
  classical
  refine Metric.dense_iff.mpr fun f ε he => ?_
  obtain ⟨s, hs⟩ := enough_bits f (ε/2) (by positivity)
  let t := s ∪ k.2
  let r := fun (i : t → Bool) (n : ℕ) => if h : n ∈ t then i ⟨n,h⟩ else false
  obtain ⟨y, hy, hi⟩ := perturb T ht (ε/2) (by positivity) (f ∘ r)
  let g : C(Bits,E) := ⟨y ∘ trunc t, continuous_of_discreteTopology.comp (trunc_cont t)⟩
  refine ⟨g, (ContinuousMap.dist_lt_iff he).mpr fun x => ?_, ?_⟩
  · have hx : trunc s (r (trunc t x)) = trunc s x := by
      ext i
      have h : i.val ∈ t := Finset.mem_union_left _ i.property
      simp [r, trunc, h]
    exact lt_of_le_of_lt (dist_triangle _ (f (r (trunc t x))) _)
      (by simpa only [add_halves] using! add_lt_add (hy (trunc t x)) (hs _ _ hx))
  · intro x hx
    apply hi.comp (trunc t ∘ x)
    intro i j hij
    apply hx
    ext n
    exact congrFun hij ⟨n.val, Finset.mem_union_right _ n.property⟩

end ScalarOnly
namespace ScalarOnly
open Set Metric Topology Filter TopologicalSpace Cardinal

variable {E : Type} [AddCommGroup E] [Module ℂ E] [MetricSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [CompleteSpace E]

lemma high_rank (T : E →L[ℂ] E) (ht : ¬ FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    continuum ≤ Module.rank ℂ (LinearMap.range T.toLinearMap) := by
  classical
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen (sep_open T) (sep_dense T ht)).nonempty
  have hi : LinearIndependent ℂ (fun x : Bits => T (f x)) := by
    refine linearIndependent_iff_finset_linearIndependent.mpr ?_
    intro s
    let e := Finite.equivFin s
    let v : Fin (Nat.card s) → Bits := fun i => (e.symm i).val
    have hinj : Function.Injective v := Subtype.val_injective.comp e.symm.injective
    have hsep : ∀ p : Fin (Nat.card s) × Fin (Nat.card s), ∃ n : ℕ,
        v p.1 n = v p.2 n → p.1 = p.2 := by
      intro p
      by_cases h : p.1 = p.2
      · exact ⟨0, fun _ => h⟩
      obtain ⟨i, hne⟩ := Function.ne_iff.mp (hinj.ne h)
      exact ⟨i, fun hi => (hne hi).elim⟩
    choose n hn using hsep
    let t := Finset.univ.image n
    have htr : Function.Injective (trunc t ∘ v) := by
      intro i j hij
      exact hn (i,j) (congrFun hij ⟨n (i,j), Finset.mem_image_of_mem n (Finset.mem_univ _)⟩)
    have ht := mem_iInter.mp hf (Nat.card s, t) v htr
    simpa [Function.comp_def, v] using! ht.comp e e.injective
  have hr : LinearIndependent ℂ (fun x : Bits => T.toLinearMap.rangeRestrict (f x)) :=
    LinearIndependent.of_comp (LinearMap.range T.toLinearMap).subtype hi
  simpa only [Bits, mk_arrow, mk_bool, mk_nat, lift_id, two_power_aleph0] using hr.cardinal_le_rank

end ScalarOnly
namespace ScalarOnly
open Set Metric Topology Filter TopologicalSpace Cardinal Submodule

variable {E : Type} [AddCommGroup E] [Module ℂ E] [MetricSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [CompleteSpace E]

def Scalar (T : E →L[ℂ] E) : Prop := ∃ c : ℂ, ∀ x, T x = c • x

lemma big_image (hd : ∀ f : E →L[ℂ] ℂ, f = 0) (T : E →L[ℂ] E) (hn : T ≠ 0)
    (S : Set E) (hs : #S < 𝔠) : ∃ x, T x ∉ span ℂ S := by
  have hfin : ¬ FiniteDimensional ℂ (LinearMap.range T.toLinearMap) := by
    intro h
    have hne : LinearMap.range T.toLinearMap ≠ ⊥ :=
      fun h0 => hn (ContinuousLinearMap.ext fun x =>
        DFunLike.congr_fun (LinearMap.range_eq_bot.mp h0) x)
    have : Nontrivial (LinearMap.range T.toLinearMap) := nontrivial_iff_ne_bot.mpr hne
    obtain ⟨g, hg, -⟩ := (⊥ : Submodule ℂ (LinearMap.range T.toLinearMap)).exists_le_ker_of_lt_top
      bot_lt_top
    have he := hd ((⟨g, g.continuous_of_finiteDimensional⟩ : _ →L[ℂ] ℂ).comp T.rangeRestrict)
    apply hg
    apply LinearMap.ext
    rintro ⟨_, x, rfl⟩
    exact DFunLike.congr_fun he x
  by_contra! h
  have hle : LinearMap.range T.toLinearMap ≤ span ℂ S := by
    rintro _ ⟨x,rfl⟩
    exact h x
  exact (not_lt_of_ge (high_rank T hfin)) (((rank_mono hle).trans (rank_span_le S)).trans_lt hs)

lemma escape (hd : ∀ f : E →L[ℂ] ℂ, f = 0) (T : E →L[ℂ] E) (ht : ¬ Scalar T)
    (S : Set E) (hs : #S < 𝔠) : ∃ x, x ∉ span ℂ S ∧ T x ∉ span ℂ (insert x S) := by
  obtain ⟨z, hz⟩ := big_image hd T (fun h => ht ⟨0, fun x => by simp [h]⟩) S hs
  let x := T z
  let P := span ℂ S
  let Q := span ℂ (insert x S)
  have hp : P ≤ Q := span_mono (subset_insert _ _)
  have hx : x ∉ P := hz
  have hxq : x ∈ Q := subset_span (mem_insert _ _)
  by_contra! bad
  obtain ⟨a, ha⟩ := mem_span_insert'.mp (bad x hx)
  let U : E →L[ℂ] E := T + a • ContinuousLinearMap.id ℂ E
  have hu : U ≠ 0 := by
    intro h
    apply ht
    refine ⟨-a, fun y => ?_⟩
    have hy : T y + a • y = 0 := DFunLike.congr_fun h y
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hy
  have hm (y : E) (hy : y ∉ Q) : U y ∈ P := by
    have hxy : x+y ∉ Q := fun h => hy ((Q.add_mem_iff_right hxq).mp h)
    obtain ⟨b, hb⟩ := mem_span_insert'.mp (bad y (mt (@hp y) hy))
    obtain ⟨c, hc⟩ := mem_span_insert'.mp (bad (x+y) (mt (@hp _) hxy))
    have hc' : (c-a) • x + (c-b) • y ∈ P := by
      convert P.sub_mem (P.sub_mem hc ha) hb using 1
      rw [map_add]
      module
    have hcb : c = b := by
      by_contra h
      exact hy ((Q.smul_mem_iff (sub_ne_zero.mpr h)).mp
        ((Q.add_mem_iff_right (Q.smul_mem _ hxq)).mp (hp hc')))
    subst b
    rw [sub_self, zero_smul, add_zero] at hc'
    have hca : c = a := by
      by_contra h
      exact hx ((P.smul_mem_iff (sub_ne_zero.mpr h)).mp hc')
    subst c
    exact hb
  have hs' : #(insert x S : Set E) < 𝔠 :=
    mk_insert_le.trans_lt (add_lt_of_lt aleph0_lt_continuum.le hs
      (one_lt_aleph0.trans aleph0_lt_continuum))
  obtain ⟨y, hy⟩ := big_image hd U hu (insert x S) hs'
  obtain ⟨w, hw⟩ := big_image hd T (fun h => ht ⟨0, fun x => by simp [h]⟩) (insert x S) hs'
  have hyq : y ∈ Q := of_not_not fun h => hy (hp (hm y h))
  have he := P.sub_mem (hm (y + T w) (fun h => hw ((Q.add_mem_iff_right hyq).mp h))) (hm _ hw)
  rw [map_add, add_sub_cancel_right] at he
  exact hy (hp he)

end ScalarOnly
namespace ScalarOnly
open Set Metric Topology Filter TopologicalSpace Cardinal Submodule

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    {I : Type} [LinearOrder I]

lemma fin_support {D : Set E} {x : I → E} {z : E} (hz : z ∈ span ℂ (D ∪ range x)) :
    ∃ s : Finset I, z ∈ span ℂ (D ∪ x '' (s : Set I)) := by
  classical
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with h|⟨i, rfl⟩
    · exact ⟨∅, subset_span (.inl h)⟩
    · exact ⟨{i}, subset_span (.inr ⟨i, by simp, rfl⟩)⟩
  | zero => exact ⟨∅, zero_mem _⟩
  | smul a _ _ h =>
    obtain ⟨s, hs⟩ := h
    exact ⟨s, smul_mem _ _ hs⟩
  | add _ _ _ _ h k =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨t, ht⟩ := k
    exact ⟨s ∪ t, add_mem (span_mono (union_subset_union_right _ (image_mono (by simp))) hs)
      (span_mono (union_subset_union_right _ (image_mono (by simp))) ht)⟩

def past (D : Set E) (x y : I → E) (i : I) : Set E :=
  D ∪ x '' Iio i ∪ y '' Iio i

lemma avoided (D : Set E) (x y : I → E)
    (h : ∀ i, x i ∉ span ℂ (past D x y i) ∧
      y i ∉ span ℂ (insert (x i) (past D x y i))) (i : I) :
    y i ∉ span ℂ (D ∪ range x) := by
  classical
  intro hi
  obtain ⟨s, hs⟩ := fin_support hi
  induction s using Finset.induction_on_max with
  | empty =>
    apply (h i).2
    apply span_mono _ hs
    simp only [Finset.coe_empty, image_empty, union_empty]
    exact (subset_union_left.trans subset_union_left).trans (subset_insert _ _)
  | insert j s hj ih =>
    rw [Finset.coe_insert, image_insert_eq, union_insert] at hs
    have hp : D ∪ x '' (s : Set I) ⊆ past D x y j :=
      (union_subset_union_right _ (image_mono (fun k hk => hj k hk))).trans subset_union_left
    rcases le_or_gt j i with hji | hji
    · apply (h i).2
      refine span_mono (insert_subset ?_ ?_) hs
      · rcases hji.eq_or_lt with rfl|hlt
        · exact mem_insert _ _
        · exact .inr (.inl (.inr ⟨j, hlt, rfl⟩))
      · exact hp.trans ((union_subset_union
          (union_subset_union_right _ (image_mono (Iio_subset_Iio hji)))
          (image_mono (Iio_subset_Iio hji))).trans (subset_insert _ _))
    · obtain ⟨a, ha⟩ := mem_span_insert'.mp hs
      by_cases h0 : a = 0
      · exact ih (by simpa [h0] using ha)
      apply (h j).1
      exact ((span ℂ (past D x y j)).smul_mem_iff h0).mp
        (((span ℂ (past D x y j)).add_mem_iff_right
          (subset_span (.inr ⟨i, hji, rfl⟩))).mp (span_mono hp ha))

variable [MetricSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [CompleteSpace E]

lemma diagonal [WellFoundedLT I] (hi : ∀ i : I, #(Iio i) < 𝔠)
    (D : Set E) (hD : #D < 𝔠) (hd : ∀ f : E →L[ℂ] ℂ, f = 0)
    (T : I → E →L[ℂ] E) (ht : ∀ i, ¬ Scalar (T i)) :
    ∃ V : Submodule ℂ E, D ⊆ V ∧ ∀ i, ∃ x ∈ V, T i x ∉ V := by
  classical
  let S := fun (i : I) (u : ∀ j : I, j < i → E) =>
    D ∪ range (fun j : Iio i => u j j.property) ∪
      range (fun j : Iio i => T j (u j j.property))
  have hs (i : I) (u : ∀ j : I, j < i → E) : #(S i u) < 𝔠 :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_lt_continuum.le
      ((mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_lt_continuum.le hD
        (mk_range_le.trans_lt (hi i)))) (mk_range_le.trans_lt (hi i)))
  let F := fun i u => (escape hd (T i) (ht i) _ (hs i u)).choose
  let x : I → E := wellFounded_lt.fix (C := fun _ => E) F
  let y : I → E := fun i => T i (x i)
  have h (i : I) : x i ∉ span ℂ (past D x y i) ∧
      y i ∉ span ℂ (insert (x i) (past D x y i)) := by
    let u : ∀ j : I, j < i → E := fun j _ => x j
    have he : x i = F i u := WellFounded.fix_eq _ F _
    have he' : S i u = past D x y i := by
      ext z
      simp [S, u, past, y, Set.mem_range]
    change x i ∉ _ ∧ T i (x i) ∉ _
    rw [he, ← he']
    exact (escape hd (T i) (ht i) _ (hs i u)).choose_spec
  exact ⟨span ℂ (D ∪ range x), fun _ h => subset_span (.inl h), fun i =>
    ⟨x i, subset_span (.inr (mem_range_self i)), avoided D x y h i⟩⟩

end ScalarOnly
namespace ScalarOnly
open Set Metric Topology Filter TopologicalSpace Cardinal Submodule

variable {E : Type} [AddCommGroup E] [Module ℂ E] [MetricSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [CompleteSpace E] [SeparableSpace E]

omit [CompleteSpace E] [ContinuousSMul ℂ E] [IsTopologicalAddGroup E] in
lemma few : #(E →L[ℂ] E) ≤ 𝔠 := by
  have he : #E ≤ 𝔠 := by
    let f := fun x : E => (dist x) ∘ denseSeq E
    have hi : Function.Injective f := by
      intro x y h
      have heq : dist x = dist y := (denseRange_denseSeq E).equalizer
        (continuous_const.dist continuous_id) (continuous_const.dist continuous_id) h
      simpa using congrFun heq y
    refine (mk_le_of_injective hi).trans ?_
    simp only [mk_arrow, mk_nat, mk_real, lift_id, continuum_power_aleph0, le_refl]
  let f := fun T : E →L[ℂ] E => T ∘ denseSeq E
  have hi : Function.Injective f := by
    intro T U h
    exact DFunLike.coe_injective
      ((denseRange_denseSeq E).equalizer T.continuous U.continuous h)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow, mk_nat, lift_id, lift_id]
  exact (power_le_power_right he).trans_eq continuum_power_aleph0

lemma rigid [IsUniformAddGroup E] (hd : ∀ f : E →L[ℂ] ℂ, f = 0) :
    ∃ V : Submodule ℂ E, Dense (V : Set E) ∧ ∀ T : V →L[ℂ] V, Scalar T := by
  let B := {T : E →L[ℂ] E | ¬ Scalar T}
  let I := (#B).ord.ToType
  obtain ⟨e⟩ : Nonempty (I ≃ B) := Cardinal.eq.mp (by simp [I])
  have hi (i : I) : #(Iio i) < 𝔠 := by
    have h : #I = #B := Cardinal.eq.mpr ⟨e⟩
    refine (mk_Iio_lt i ?_).trans_le (h.le.trans ((mk_set_le B).trans few))
    rw [h, Ordinal.type_toType]
  let D := range (denseSeq E)
  have hD : #D < 𝔠 := mk_range_le.trans_lt (mk_nat ▸ aleph0_lt_continuum)
  obtain ⟨V, hV, hh⟩ := diagonal hi D hD hd (fun i => (e i).val) (fun i => (e i).property)
  have hden : Dense (V : Set E) := Dense.mono hV (show Dense D from denseRange_denseSeq E)
  refine ⟨V, hden, ?_⟩
  intro T
  have : IsUniformAddGroup V :=
    IsUniformInducing.isUniformAddGroup V.subtype isUniformEmbedding_subtype_val.isUniformInducing
  let U := (V.subtypeL.comp T).extend V.subtypeL
  have he (x : V) : U x = T x :=
    ContinuousLinearMap.extend_eq (V.subtypeL.comp T) (e := V.subtypeL)
      hden.denseRange_val isUniformEmbedding_subtype_val.isUniformInducing x
  have hu : Scalar U := by
    by_contra h
    obtain ⟨i, hi⟩ := e.surjective ⟨U, h⟩
    obtain ⟨x, hx, hbad⟩ := hh i
    rw [hi] at hbad
    exact hbad ((he ⟨x,hx⟩).symm ▸ (T ⟨x,hx⟩).property)
  obtain ⟨c, hc⟩ := hu
  exact ⟨c, fun x => Subtype.ext ((he x).symm.trans (hc _))⟩

omit [SeparableSpace E] [CompleteSpace E] in
lemma infinite_of_dense (V : Submodule ℂ E) (h : Dense (V : Set E))
    [FiniteDimensional ℂ V] : FiniteDimensional ℂ E := by
  apply FiniteDimensional.of_surjective V.subtype
  intro x
  exact ⟨⟨x, V.closed_of_finiteDimensional.closure_subset (h x)⟩, rfl⟩

omit [CompleteSpace E] [SeparableSpace E] in
lemma not_cyclic (hi : ¬ FiniteDimensional ℂ E) (hs : ∀ T : E →L[ℂ] E, Scalar T)
    (A : Subgroup (E ≃L[ℂ] E)) (v : E) :
    ¬ Dense (span ℂ (range fun T : A => (T : E ≃L[ℂ] E) v) : Set E) := by
  have hs' : span ℂ (range fun T : A => (T : E ≃L[ℂ] E) v) ≤ span ℂ {v} := by
    apply span_le.mpr
    rintro _ ⟨T, rfl⟩
    obtain ⟨c, hc⟩ := hs T.val.toContinuousLinearMap
    exact mem_span_singleton.mpr ⟨c, (hc v).symm⟩
  intro h
  exact hi (infinite_of_dense (span ℂ {v}) (h.mono hs'))

instance lakeUniform : IsUniformAddGroup lake :=
  IsUniformInducing.isUniformAddGroup lake.subtype isUniformEmbedding_subtype_val.isUniformInducing

lemma lake_inf : ¬ FiniteDimensional ℂ lake := by
  intro h
  obtain ⟨g, hg, -⟩ := (⊥ : Submodule ℂ lake).exists_le_ker_of_lt_top bot_lt_top
  have he := dual_zero ⟨g, g.continuous_of_finiteDimensional⟩
  exact hg (LinearMap.ext fun x => DFunLike.congr_fun he x)

end ScalarOnly
open ScalarOnly TopologicalSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270091.main) := by
  intro h
  obtain ⟨V, hv, hs⟩ := rigid dual_zero
  have hi : ¬ FiniteDimensional ℂ V :=
    fun _ => lake_inf (infinite_of_dense V hv)
  obtain ⟨A, -, -, v, hd⟩ := h V hi
  exact not_cyclic hi hs A v hd
