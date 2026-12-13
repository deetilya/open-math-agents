import OMAStatements.S_mo_302617

/-
Crux

∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M],
  ∃ (r : ℕ) (U : CoordinateCover n M r) (L : Fin r → Fin r → Coordinates n → ℂ),
    (∀ i j : Fin r, ContDiffOn ℂ ω (L i j) (inChart U j (U.domain i ∩ U.domain j))) ∧
    (∀ (i j : Fin r) (p : M), p ∈ U.domain i → p ∈ U.domain j →
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L i j (coordinate U j p)) =
        tangentDetTransition U i j (coordinate U j p)).
-/

open scoped BigOperators ContDiff Manifold
open Set OMA.S_mo_302617

universe u

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

private abbrev overlap (x y : M) := ((chartAt (Coordinates n) x).symm ≫ₕ chartAt (Coordinates n) y).source

private theorem mem_overlap {x y p : M} (hx : p ∈ (chartAt (Coordinates n) x).source)
    (hy : p ∈ (chartAt (Coordinates n) y).source) : chartAt (Coordinates n) x p ∈ overlap (n := n) x y := by
  exact ⟨(chartAt (Coordinates n) x).mapsTo hx, by simpa [(chartAt (Coordinates n) x).left_inv hx] using hy⟩

private theorem change_chart {x y p : M} (hx : p ∈ (chartAt (Coordinates n) x).source) :
    change x y (chartAt (Coordinates n) x p) = chartAt (Coordinates n) y p := by
  simp [change, (chartAt (Coordinates n) x).left_inv hx]

variable [IsManifold (𝓘(ℂ, Coordinates n)) ω M]

private theorem change_smooth (x y : M) : ContDiffOn ℂ ω (change x y) (overlap (n := n) x y) := by
  have h := (contDiffGroupoid ω (𝓘(ℂ, Coordinates n))).compatible
    (chart_mem_atlas (Coordinates n) x) (chart_mem_atlas (Coordinates n) y)
  have hh := (mem_groupoid_of_pregroupoid.mpr h).1
  simpa [contDiffPregroupoid, change, overlap, OpenPartialHomeomorph.trans_source] using hh

private theorem smooth_det {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAlgebra 𝕜 ℂ] {m : ℕ} {s : Set E} {d : ℕ∞ω}
    {F : E → Matrix (Fin m) (Fin m) ℂ}
    (hF : ∀ i j, ContDiffOn 𝕜 d (fun z => F z i j) s) :
    ContDiffOn 𝕜 d (fun z => (F z).det) s := by
  simp only [Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ _
  have hp (t : Finset (Fin m)) :
      ContDiffOn 𝕜 d (fun z => ∏ i ∈ t, F z (σ i) i) s := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using (contDiffOn_const (c := (1 : ℂ)))
    | insert i t hi ih => simpa only [Finset.prod_insert hi] using (hF (σ i) i).mul ih
  exact (hp Finset.univ).const_smul _

private theorem jacobian_smooth (x y : M) :
    ContDiffOn ℂ ω (fun z => (jacobian x y z).det) (overlap (n := n) x y) := by
  apply smooth_det
  intro i j
  have hd := (change_smooth x y).fderiv_of_isOpen
    ((chartAt (Coordinates n) x).symm ≫ₕ chartAt (Coordinates n) y).open_source
    (m := ω) (by simp)
  have hh := hd.clm_apply (contDiffOn_const (c := Pi.single j 1))
  exact contDiffOn_pi.mp hh i

private theorem change_deriv {x y p : M} (hx : p ∈ (chartAt (Coordinates n) x).source)
    (hy : p ∈ (chartAt (Coordinates n) y).source) : HasFDerivAt (change x y)
      (fderiv ℂ (change x y) (chartAt (Coordinates n) x p)) (chartAt (Coordinates n) x p) :=
  ((change_smooth x y).contDiffAt
    (((chartAt (Coordinates n) x).symm ≫ₕ chartAt (Coordinates n) y).open_source.mem_nhds (mem_overlap hx hy))).differentiableAt
      (by simp) |>.hasFDerivAt

private theorem change_comp_deriv {x y t p : M} (hx : p ∈ (chartAt (Coordinates n) x).source)
    (hy : p ∈ (chartAt (Coordinates n) y).source) (ht : p ∈ (chartAt (Coordinates n) t).source) :
    fderiv ℂ (change x t) (chartAt (Coordinates n) x p) =
      (fderiv ℂ (change y t) (chartAt (Coordinates n) y p)).comp (fderiv ℂ (change x y) (chartAt (Coordinates n) x p)) := by
  have hd := ((change_chart (y := y) hx).symm ▸ change_deriv hy ht).comp
    (chartAt (Coordinates n) x p) (change_deriv hx hy)
  rw [← change_chart (y := y) hx]
  apply (hd.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [((chartAt (Coordinates n) x).symm ≫ₕ chartAt (Coordinates n) y).open_source.mem_nhds (mem_overlap hx hy)] with z hz
  have hzy : (chartAt (Coordinates n) x).symm z ∈ (chartAt (Coordinates n) y).source := hz.2
  simp [change, (chartAt (Coordinates n) y).left_inv hzy]

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem change_id_deriv {x p : M} (hx : p ∈ (chartAt (Coordinates n) x).source) :
    fderiv ℂ (change x x) (chartAt (Coordinates n) x p) = ContinuousLinearMap.id ℂ (Coordinates n) := by
  rw [← fderiv_id (𝕜 := ℂ)]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(chartAt (Coordinates n) x).open_target.mem_nhds ((chartAt (Coordinates n) x).mapsTo hx)] with z hz
  exact (chartAt (Coordinates n) x).right_inv hz

private def coordMatrix (f : Coordinates n →L[ℂ] Coordinates n) :
    Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' f.toLinearMap

private theorem coordMatrix_apply (f : Coordinates n →L[ℂ] Coordinates n) (i j : Fin n) :
    coordMatrix f i j = f (Pi.single j 1) i := by
  simp [coordMatrix, LinearMap.toMatrix'_apply]

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem jacobian_eq (x y : M) (z : Coordinates n) :
    jacobian x y z = coordMatrix (fderiv ℂ (change x y) z) := by
  ext i j
  exact (coordMatrix_apply _ _ _).symm

private theorem jacobian_comp_det {x y t p : M} (hx : p ∈ (chartAt (Coordinates n) x).source)
    (hy : p ∈ (chartAt (Coordinates n) y).source) (ht : p ∈ (chartAt (Coordinates n) t).source) :
    (jacobian x t (chartAt (Coordinates n) x p)).det =
      (jacobian y t (chartAt (Coordinates n) y p)).det * (jacobian x y (chartAt (Coordinates n) x p)).det := by
  rw [jacobian_eq, change_comp_deriv hx hy ht, jacobian_eq y t, jacobian_eq x y]
  have hc (f g : Coordinates n →L[ℂ] Coordinates n) :
      coordMatrix (f.comp g) = coordMatrix f * coordMatrix g :=
    LinearMap.toMatrix'_comp f.toLinearMap g.toLinearMap
  rw [hc, Matrix.det_mul]

private theorem jacobian_det_ne {x y p : M} (hx : p ∈ (chartAt (Coordinates n) x).source)
    (hy : p ∈ (chartAt (Coordinates n) y).source) : (jacobian x y (chartAt (Coordinates n) x p)).det ≠ 0 := by
  have h := jacobian_comp_det hx hy hx
  rw [jacobian_eq x x, change_id_deriv hx] at h
  simp [coordMatrix] at h
  exact right_ne_zero_of_mul_eq_one h.symm

private def expScale : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem expScale_ne : expScale ≠ 0 := by
  unfold expScale
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem local_lift {x y p : M} (hx : p ∈ (chartAt (Coordinates n) x).source)
    (hy : p ∈ (chartAt (Coordinates n) y).source) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ (chartAt (Coordinates n) x).source ∩ (chartAt (Coordinates n) y).source ∧
    ∃ L : Coordinates n → ℂ, ContDiffOn ℂ ω L (chartAt (Coordinates n) x '' V) ∧
      ∀ q ∈ V, Complex.exp (expScale * L (chartAt (Coordinates n) x q)) = (jacobian x y (chartAt (Coordinates n) x q)).det := by
  let g : Coordinates n → ℂ := fun z => (jacobian x y z).det
  let a := g (chartAt (Coordinates n) x p)
  have ha : a ≠ 0 := jacobian_det_ne hx hy
  let P : Set (Coordinates n) := (fun z => g z / a) ⁻¹' Complex.slitPlane
  have hp : P ∈ nhds (chartAt (Coordinates n) x p) := by
    apply ((jacobian_smooth x y).continuousOn.continuousAt
      (((chartAt (Coordinates n) x).symm ≫ₕ chartAt (Coordinates n) y).open_source.mem_nhds (mem_overlap hx hy))
      |>.div_const a).preimage_mem_nhds
    apply Complex.isOpen_slitPlane.mem_nhds
    change a / a ∈ Complex.slitPlane
    simp [ha]
  have hN : ((chartAt (Coordinates n) x).source ∩ (chartAt (Coordinates n) y).source) ∩ (chartAt (Coordinates n) x ⁻¹' P) ∈ nhds p :=
    Filter.inter_mem ((chartAt (Coordinates n) x).open_source.inter (chartAt (Coordinates n) y).open_source |>.mem_nhds ⟨hx, hy⟩)
      ((chartAt (Coordinates n) x).continuousAt hx |>.preimage_mem_nhds hp)
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp hN
  let L : Coordinates n → ℂ :=
    fun z => (Complex.log a + Complex.log (g z / a)) / expScale
  refine ⟨V, hVo, hpV, fun q hq => (hV hq).1, L, ?_, ?_⟩
  · rintro z ⟨q, hq, rfl⟩
    have hq' := hV hq
    have hg := (jacobian_smooth x y).contDiffAt
      (((chartAt (Coordinates n) x).symm ≫ₕ chartAt (Coordinates n) y).open_source.mem_nhds
        (mem_overlap hq'.1.1 hq'.1.2))
    have hlogAt := Complex.contDiffAt_log (n := ω)
      (show g (chartAt (Coordinates n) x q) / a ∈ _ from hq'.2)
    have hlog := hlogAt.comp (chartAt (Coordinates n) x q) (hg.div_const a)
    exact ((contDiffAt_const.add hlog).div_const expScale).contDiffWithinAt
  · intro q hq
    have hq' : g (chartAt (Coordinates n) x q) / a ∈ Complex.slitPlane := (hV hq).2
    change Complex.exp (expScale * ((Complex.log a + Complex.log (g (chartAt (Coordinates n) x q) / a)) /
      expScale)) = g (chartAt (Coordinates n) x q)
    rw [mul_comm expScale, div_mul_cancel₀ _ expScale_ne, Complex.exp_add, Complex.exp_log ha,
      Complex.exp_log (Complex.slitPlane_ne_zero hq'), mul_comm a, div_mul_cancel₀ _ ha]

private theorem finite_lifts [T2Space M] [CompactSpace M] :
    ∃ (r : ℕ) (U : CoordinateCover n M r)
      (L : Fin r → Fin r → Coordinates n → ℂ),
      (∀ i j, ContDiffOn ℂ ω (L i j) (inChart U j (U.domain i ∩ U.domain j))) ∧
      ∀ i j p, p ∈ U.domain i → p ∈ U.domain j →
        Complex.exp (expScale * L i j (coordinate U j p)) =
          tangentDetTransition U i j (coordinate U j p) := by
  classical
  -- First choose closed chart neighborhoods whose interiors cover the manifold.
  have hclosed (p : M) : ∃ K : Set M, K ∈ nhds p ∧ IsClosed K ∧ K ⊆ (chartAt (Coordinates n) p).source :=
    exists_mem_nhds_isClosed_subset ((chartAt (Coordinates n) p).open_source.mem_nhds (mem_chart_source _ p))
  choose K hKn hKc hKs using hclosed
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun p => interior (K p))
    (fun _ => isOpen_interior) (by
      intro p _
      exact mem_iUnion.mpr ⟨p, mem_interior_iff_mem_nhds.mpr (hKn p)⟩)
  have hown (p : M) : ∃ i : ↥T, p ∈ interior (K i) := by
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hT (mem_univ p))
    obtain ⟨ht, hp⟩ := mem_iUnion.mp hq
    exact ⟨⟨q, ht⟩, hp⟩
  choose own hown using hown
  -- Near each point, choose logarithms for charts whose closed sets contain it,
  -- and avoid the closed sets of the other charts.
  have hlocal (p : M) (i : ↥T) : ∃ (V : Set M) (L : Coordinates n → ℂ),
      IsOpen V ∧ p ∈ V ∧
      (p ∈ K i → ContDiffOn ℂ ω L (chartAt (Coordinates n) (own p : M) '' V) ∧
        ∀ q ∈ V, Complex.exp (expScale * L (chartAt (Coordinates n) (own p : M) q)) =
          (jacobian (own p : M) i (chartAt (Coordinates n) (own p : M) q)).det) ∧
      (p ∉ K i → Disjoint V (K i)) := by
    by_cases hp : p ∈ K i
    · obtain ⟨V, hVo, hpV, _, L, hLs, hLe⟩ :=
        local_lift (hKs _ (interior_subset (hown p))) (hKs _ hp)
      exact ⟨V, L, hVo, hpV, fun _ => ⟨hLs, hLe⟩, fun hn => (hn hp).elim⟩
    · exact ⟨(K i)ᶜ, 0, (hKc i).isOpen_compl, hp, fun hc => (hp hc).elim,
        fun _ => disjoint_compl_left⟩
  choose V L hVo hVp hVL hVd using hlocal
  let W (p : M) := interior (K (own p)) ∩ ⋂ i : ↥T, V p i
  have hWo (p : M) : IsOpen (W p) :=
    isOpen_interior.inter (isOpen_iInter_of_finite (hVo p))
  have hWp (p : M) : p ∈ W p := ⟨hown p, mem_iInter.mpr (hVp p)⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover W hWo (by
    intro p _
    exact mem_iUnion.mpr ⟨p, hWp p⟩)
  let e := (Fintype.equivFin ↥S).symm
  let point (i : Fin (Fintype.card ↥S)) : M := e i
  let U : CoordinateCover n M (Fintype.card ↥S) :=
    { domain := fun i => W (point i)
      isOpen := fun i => hWo (point i)
      covers := fun p => by
        obtain ⟨q, hq⟩ := mem_iUnion.mp (hS (mem_univ p))
        obtain ⟨ht, hp⟩ := mem_iUnion.mp hq
        exact ⟨e.symm ⟨q, ht⟩, by simpa [point] using hp⟩
      center := fun i => own (point i)
      subordinate := fun i _ hp => hKs _ (interior_subset hp.1) }
  have hactive {i j} {p : M} (hi : p ∈ U.domain i) (hj : p ∈ U.domain j) :
      point j ∈ K (own (point i)) := by
    by_contra hn
    exact (Set.disjoint_left.mp (hVd _ _ hn))
      (mem_iInter.mp hj.2 _) (interior_subset hi.1)
  refine ⟨_, U, fun i j => L (point j) (own (point i)), ?_, ?_⟩
  · intro i j z hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact (hVL _ _ (hactive hp.1 hp.2)).1 _ ⟨p, mem_iInter.mp hp.2.2 _, rfl⟩
      |>.mono (by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨q, mem_iInter.mp hq.2.2 _, rfl⟩)
  · intro i j p hi hj
    exact (hVL _ _ (hactive hi hj)).2 p (mem_iInter.mp hj.2 _)

variable {r : ℕ}

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem overlap_open (U : CoordinateCover n M r) (i j : Fin r) :
    IsOpen (inChart U j (U.domain i ∩ U.domain j)) :=
  (chartAt (Coordinates n) (U.center j)).isOpen_image_of_subset_source
    ((U.isOpen i).inter (U.isOpen j)) (fun _ hp => U.subordinate j hp.2)

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem lift_continuous (U : CoordinateCover n M r)
    (L : Fin r → Fin r → Coordinates n → ℂ)
    (hL : ∀ i j, ContDiffOn ℂ ω (L i j) (inChart U j (U.domain i ∩ U.domain j)))
    (i j : Fin r) {s : Set M} (hs : s ⊆ U.domain i ∩ U.domain j) :
    Continuous (fun p : s => L i j (coordinate U j p.val)) := by
  have hc : ContinuousOn (fun p => L i j (coordinate U j p)) s :=
    (hL i j).continuousOn.comp
      ((chartAt (Coordinates n) (U.center j)).continuousOn.mono
        (fun _ hp => U.subordinate j (hs hp).2)) (fun p hp => ⟨p, hs hp, rfl⟩)
  exact continuousOn_iff_continuous_domRestrict.mp hc

private def make_cocycle (U : CoordinateCover n M r)
    (L : Fin r → Fin r → Coordinates n → ℂ)
    (hL : ∀ i j, ContDiffOn ℂ ω (L i j) (inChart U j (U.domain i ∩ U.domain j)))
    (hE : ∀ i j p, p ∈ U.domain i → p ∈ U.domain j →
        Complex.exp (expScale * L i j (coordinate U j p)) =
          tangentDetTransition U i j (coordinate U j p)) : ExponentialCocycle U := by
  let S (i j k : Fin r) (p : ↥(U.domain i ∩ U.domain j ∩ U.domain k)) :=
    L j k (coordinate U k p.val) - L i k (coordinate U k p.val) +
      L i j (coordinate U j p.val)
  have hZ (i j k : Fin r) (p : ↥(U.domain i ∩ U.domain j ∩ U.domain k)) :
      ∃ a : ℤ, (a : ℂ) = S i j k p := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := p.property
    have hp := jacobian_comp_det (U.subordinate k hk) (U.subordinate j hj) (U.subordinate i hi)
    have hne := jacobian_det_ne (U.subordinate k hk) (U.subordinate i hi)
    have he : Complex.exp (expScale * S i j k p) = 1 := by
      dsimp [S]
      rw [mul_add, mul_sub, Complex.exp_add, Complex.exp_sub,
        hE j k _ hj hk, hE i k _ hi hk, hE i j _ hi hj]
      change (jacobian (U.center k) (U.center j) _).det /
        (jacobian (U.center k) (U.center i) _).det *
        (jacobian (U.center j) (U.center i) _).det = 1
      simp only [coordinate]
      rw [div_mul_eq_mul_div, mul_comm _ (jacobian (U.center j) (U.center i) _).det, ← hp,
        div_self hne]
    obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp he
    exact ⟨a, (mul_left_cancel₀ expScale_ne (ha.trans (mul_comm _ _))).symm⟩
  choose Z hZ using hZ
  refine ⟨L, hL, hE, fun i j k => ⟨Z i j k, ?_⟩, hZ⟩
  apply (IsLocallyConstant.iff_continuous _).mpr
  apply Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
  have hc : Continuous (S i j k) :=
    ((lift_continuous U L hL j k (fun _ hp => ⟨hp.1.2, hp.2⟩)).sub
      (lift_continuous U L hL i k (fun _ hp => ⟨hp.1.1, hp.2⟩))).add
      (lift_continuous U L hL i j (fun _ hp => hp.1))
  convert Complex.continuous_re.comp hc using 1
  ext p
  simpa using congrArg Complex.re (hZ i j k p)

private theorem hermitianValue_single (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    hermitianValue A (Pi.single i 1) (Pi.single j 1) = A i j := by
  simp [hermitianValue, Pi.single_apply, apply_ite]

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem metric_matrix (h : KahlerMetric n M) {x y p : M}
    (hx : p ∈ (chartAt (Coordinates n) x).source)
    (hy : p ∈ (chartAt (Coordinates n) y).source) :
    let J := jacobian x y (chartAt (Coordinates n) x p)
    h.matrix x (chartAt (Coordinates n) x p) =
      J.transpose * (h.matrix y (chartAt (Coordinates n) y p) * J.conjTranspose.transpose) := by
  intro J
  ext i j
  rw [← hermitianValue_single (h.matrix x (chartAt (Coordinates n) x p)) i j, h.compatible x y p hx hy]
  dsimp only [hermitianValue, J]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, jacobian]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem metric_det_real (h : KahlerMetric n M) {x : M} {z : Coordinates n}
    (hz : z ∈ (chartAt (Coordinates n) x).target) :
    ((h.matrix x z).det.re : ℂ) = (h.matrix x z).det := by
  have hh := congrArg Matrix.det (h.hermitian x z hz).eq
  rw [Matrix.det_conjTranspose] at hh
  have hi := Complex.conj_eq_iff_im.mp hh
  apply Complex.ext <;> simp [hi]

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem metric_det_re_ne (h : KahlerMetric n M) {x : M} {z : Coordinates n}
    (hz : z ∈ (chartAt (Coordinates n) x).target) : (h.matrix x z).det.re ≠ 0 := by
  intro hre
  have hd := metric_det_real h hz
  rw [hre, Complex.ofReal_zero] at hd
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd.symm
  have hvalue : hermitianValue (h.matrix x z) (star v) (star v) =
      star v ⬝ᵥ (h.matrix x z).mulVec v := by
    simp only [hermitianValue, dotProduct, Matrix.mulVec, Pi.star_apply, star_star,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hv' : star v ≠ 0 := by simpa using hv
  have hp := h.positive x z hz (star v) hv'
  rw [hvalue, hv0] at hp
  simp at hp

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem metric_det_transform (h : KahlerMetric n M) {x y p : M}
    (hx : p ∈ (chartAt (Coordinates n) x).source)
    (hy : p ∈ (chartAt (Coordinates n) y).source) :
    (h.matrix x (chartAt (Coordinates n) x p)).det.re =
      Complex.normSq (jacobian x y (chartAt (Coordinates n) x p)).det *
        (h.matrix y (chartAt (Coordinates n) y p)).det.re := by
  have hd := congrArg Matrix.det (metric_matrix h hx hy)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
    Matrix.det_conjTranspose] at hd
  let g := (jacobian x y (chartAt (Coordinates n) x p)).det
  change (h.matrix x (chartAt (Coordinates n) x p)).det =
    g * ((h.matrix y (chartAt (Coordinates n) y p)).det * star g) at hd
  have hy' := metric_det_real h ((chartAt (Coordinates n) y).mapsTo hy)
  rw [← hy', ← mul_assoc, mul_comm g, mul_assoc, show g * star g = (Complex.normSq g : ℂ)
    from Complex.mul_conj g, ← Complex.ofReal_mul] at hd
  simpa [g, mul_comm] using congrArg Complex.re hd

private def logMetric (h : KahlerMetric n M) (x : M) (z : Coordinates n) : ℝ :=
  Real.log (h.matrix x z).det.re

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem logMetric_smooth (h : KahlerMetric n M) (x : M) :
    ContDiffOn ℝ ∞ (logMetric h x) (chartAt (Coordinates n) x).target := by
  have hd := smooth_det (h.smooth x)
  exact (Complex.reCLM.contDiff.comp_contDiffOn hd).log fun z hz => metric_det_re_ne h hz

private theorem normSq_expScale (l : ℂ) :
    Complex.normSq (Complex.exp (expScale * l)) = Real.exp (-4 * Real.pi * l.im) := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, pow_two, ← Real.exp_add]
  congr 1
  simp [expScale, Complex.mul_re, Complex.mul_im]
  ring

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem logMetric_change (h : KahlerMetric n M) {x y p : M}
    (hx : p ∈ (chartAt (Coordinates n) x).source)
    (hy : p ∈ (chartAt (Coordinates n) y).source) (l : ℂ)
    (hl : Complex.exp (expScale * l) = (jacobian x y (chartAt (Coordinates n) x p)).det) :
    logMetric h x (chartAt (Coordinates n) x p) =
      logMetric h y (chartAt (Coordinates n) y p) - (4 * Real.pi) * l.im := by
  rw [logMetric, metric_det_transform h hx hy, ← hl, normSq_expScale,
    Real.log_mul (Real.exp_ne_zero _) (metric_det_re_ne h ((chartAt (Coordinates n) y).mapsTo hy)),
    Real.log_exp, logMetric]
  ring

private def rawPrimitive (h : KahlerMetric n M) (x : M) (z : Coordinates n) :
    Coordinates n →L[ℝ] ℝ :=
  (fderiv ℝ (logMetric h x) z).comp (complexStructure n)

private def primitive (h : KahlerMetric n M) (x : M) (z : Coordinates n) :
    Coordinates n →L[ℝ] ℝ :=
  (4 * Real.pi)⁻¹ • rawPrimitive h x z

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem rawPrimitive_smooth (h : KahlerMetric n M) (x : M) :
    ContDiffOn ℝ ∞ (rawPrimitive h x) (chartAt (Coordinates n) x).target := by
  let F := (ContinuousLinearMap.compL ℝ (Coordinates n) (Coordinates n) ℝ).flip
    (complexStructure n)
  exact F.contDiff.comp_contDiffOn ((logMetric_smooth h x).fderiv_of_isOpen
    (chartAt (Coordinates n) x).open_target (by simp))

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem primitive_curvature (h : KahlerMetric n M) (x : M) (z : Coordinates n)
    (hz : z ∈ (chartAt (Coordinates n) x).target) (v w : Coordinates n) :
    exteriorOne (primitive h x) z v w = ricciForm h x z v w / (2 * Real.pi) := by
  let A := rawPrimitive h x
  have hd (t : Coordinates n) : DifferentiableAt ℝ (fun q => A q t) z :=
    (((rawPrimitive_smooth h x).clm_apply (contDiffOn_const (c := t))).contDiffAt
      ((chartAt (Coordinates n) x).open_target.mem_nhds hz)).differentiableAt (by simp)
  let s : ℝ := (4 * Real.pi)⁻¹
  change fderiv ℝ (s • (fun q => A q w)) z v - fderiv ℝ (s • (fun q => A q v)) z w =
    (fderiv ℝ (fun q => A q w) z v - fderiv ℝ (fun q => A q v) z w) / 2 / (2 * Real.pi)
  rw [fderiv_const_smul (hd w), fderiv_const_smul (hd v)]
  simp only [smul_apply, smul_eq_mul, s]
  (field_simp [Real.pi_ne_zero]; ring)

omit [IsManifold (𝓘(ℂ, Coordinates n)) ω M] in
private theorem overlap_formula (h : KahlerMetric n M)
    (U : CoordinateCover n M r) (c : ExponentialCocycle U)
    (i j : Fin r) (p : M) (hi : p ∈ U.domain i) (hj : p ∈ U.domain j) :
    logMetric h (U.center j) =ᶠ[nhds (coordinate U j p)] (fun z =>
      logMetric h (U.center i) (change (U.center j) (U.center i) z) -
        (4 * Real.pi) * (c.lift i j z).im) := by
  have hp : coordinate U j p ∈ inChart U j (U.domain i ∩ U.domain j) :=
    ⟨p, ⟨hi, hj⟩, rfl⟩
  filter_upwards [(overlap_open U i j).mem_nhds hp] with z hz
  obtain ⟨q, hq, rfl⟩ := hz
  have hqj := U.subordinate j hq.2
  have hh := logMetric_change h hqj (U.subordinate i hq.1)
    (c.lift i j (coordinate U j q)) (c.exp_lift i j q hq.1 hq.2)
  simpa [coordinate, change_chart (y := U.center i) hqj] using hh

private theorem primitive_overlap (h : KahlerMetric n M)
    (U : CoordinateCover n M r) (c : ExponentialCocycle U)
    (i j : Fin r) (p : M) (hi : p ∈ U.domain i) (hj : p ∈ U.domain j)
    (v : Coordinates n) :
    primitive h (U.center j) (coordinate U j p) v -
      primitive h (U.center i) (coordinate U i p)
        (fderiv ℂ (change (U.center j) (U.center i)) (coordinate U j p) v) =
      fderiv ℝ (fun z => -(c.lift i j z).re) (coordinate U j p) v := by
  let z := coordinate U j p
  let w := coordinate U i p
  let F : Coordinates n → Coordinates n := change (U.center j) (U.center i)
  let D := fderiv ℂ F z
  let L := fderiv ℂ (c.lift i j) z
  have hz : z ∈ inChart U j (U.domain i ∩ U.domain j) := ⟨p, ⟨hi, hj⟩, rfl⟩
  have hw : w ∈ (chartAt (Coordinates n) (U.center i)).target :=
    (chartAt (Coordinates n) (U.center i)).mapsTo (U.subordinate i hi)
  have hFz : F z = w := change_chart (U.subordinate j hj)
  have hD : HasFDerivAt F (D.restrictScalars ℝ) z :=
    (change_deriv (U.subordinate j hj) (U.subordinate i hi)).restrictScalars ℝ
  have hL : HasFDerivAt (c.lift i j) (L.restrictScalars ℝ) z :=
    (((c.holomorphic i j).contDiffAt
      ((overlap_open U i j).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      |>.restrictScalars ℝ
  have hφ : HasFDerivAt (logMetric h (U.center i))
      (fderiv ℝ (logMetric h (U.center i)) w) w :=
    (((logMetric_smooth h (U.center i)).contDiffAt
      ((chartAt (Coordinates n) (U.center i)).open_target.mem_nhds hw)).differentiableAt
      (by simp)).hasFDerivAt
  have hφF := (show HasFDerivAt (logMetric h (U.center i))
      (fderiv ℝ (logMetric h (U.center i)) w) (F z) from hFz ▸ hφ).comp z hD
  have him := (Complex.imCLM.hasFDerivAt.comp z hL).fun_const_smul (4 * Real.pi)
  have hderiv := (hφF.sub him).congr_of_eventuallyEq (overlap_formula h U c i j p hi hj)
  have hb := (Complex.reCLM.hasFDerivAt.comp z hL).neg.fderiv
  have he := congrArg (fun T : Coordinates n →L[ℝ] ℝ => T (Complex.I • v)) hderiv.fderiv
  change (fderiv ℝ (logMetric h (U.center j)) z) (Complex.I • v) =
    (fderiv ℝ (logMetric h (U.center i)) w) (D (Complex.I • v)) -
      (4 * Real.pi) * (L (Complex.I • v)).im at he
  rw [D.map_smul Complex.I v, L.map_smul Complex.I v] at he
  simp only [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at he
  change fderiv ℝ (fun q => -(c.lift i j q).re) z = _ at hb
  change (4 * Real.pi)⁻¹ * fderiv ℝ (logMetric h (U.center j)) z (Complex.I • v) -
    (4 * Real.pi)⁻¹ * fderiv ℝ (logMetric h (U.center i)) w (Complex.I • D v) =
      fderiv ℝ (fun q => -(c.lift i j q).re) z v
  rw [he, hb]
  change (4 * Real.pi)⁻¹ *
      (fderiv ℝ (logMetric h (U.center i)) w (Complex.I • D v) -
        (4 * Real.pi) * (L v).re) -
    (4 * Real.pi)⁻¹ * fderiv ℝ (logMetric h (U.center i)) w (Complex.I • D v) = -(L v).re
  (field_simp [Real.pi_ne_zero]; ring)

private theorem represents (h : KahlerMetric n M) (U : CoordinateCover n M r)
    (c : ExponentialCocycle U) : RepresentsRicciClass h U c := by
  refine ⟨fun i => primitive h (U.center i), fun i j z => -(c.lift i j z).re,
    ?_, ?_, ?_, primitive_overlap h U c, ?_⟩
  · intro i
    exact ((rawPrimitive_smooth h (U.center i)).const_smul (4 * Real.pi)⁻¹).mono
      (by rintro _ ⟨p, hp, rfl⟩
          exact (chartAt (Coordinates n) (U.center i)).mapsTo (U.subordinate i hp))
  · intro i j
    exact (Complex.reCLM.contDiff.comp_contDiffOn
      (((c.holomorphic i j).restrict_scalars ℝ).of_le (by simp))).neg
  · intro i p hp v w
    exact primitive_curvature h (U.center i) _
      ((chartAt (Coordinates n) (U.center i)).mapsTo (U.subordinate i hp)) v w
  · intro i j k p
    have hh := congrArg Complex.re (c.coboundary_lift i j k p)
    simp only [Complex.intCast_re, Complex.add_re, Complex.sub_re] at hh
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_302617.main := by
  intro n M _ _ _ _ _ h
  obtain ⟨r, U, L, hL, hE⟩ := finite_lifts (n := n) (M := M)
  let c := make_cocycle U L hL hE
  exact ⟨r, U, c, represents h U c⟩
