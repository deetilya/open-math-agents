/-
SPDX-License-Identifier: Apache-2.0
Formal statement by deepqntm (upstream commit 626be1ba2da174b64c856b2f49e72ca55ed7613c).
Proof from @asieke (PR #262642, commit 3a7dabdce923b01297f3f96a4077dd7854f1fdce).
Source: https://github.com/lefttosolve2/open-math-agents/blob/3a7dabdce923b01297f3f96a4077dd7854f1fdce/proofs/mo-130866.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_130866

/-!
## Folding planar convex bodies

In dimension two every body admits a strict improvement. Take a diameter bisected
by the origin, put its endpoints at ±e and rotate the bottom half by half a turn.
The convex hull of the resulting two caps has at most the original area.

For the key inequality, color the upper extreme points of the hull by their cap.
In angular order the normalized area of a polygon on this base is twice the sum
of its vertex heights minus the sum of z over consecutive pairs. Across a color
change z is nonnegative because a segment through the original body crosses the
base. The deficit in the area comparison dominates z for every such pair, even
for nonconsecutive points. This uniform estimate survives passage to the limit.
Equality forces two triangles with a common base. They give a second bisected
diameter with both endpoints nonextreme, so folding there decreases area strictly.

Lattices are stable under negation, so folding cannot lower the critical
determinant. Thickening the folded hull slightly makes the origin interior.
-/

open MeasureTheory OMA.S_mo_130866 Module Set Metric Filter
open scoped Topology Pointwise
noncomputable section
namespace Fold
abbrev P := E 2
abbrev Bs := Basis (Fin 2) ℝ P
abbrev eb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

lemma det_formula (b : Bs) : latticeDet b = |eb.det b| := by
  unfold latticeDet
  rw [← Real.sqrt_sq_eq_abs, Basis.det_apply]
  congr 1
  simp [eb, Matrix.det_fin_two, PiLp.inner_apply, Fin.sum_univ_two,
    OrthonormalBasis.coe_toBasis_repr_apply, Basis.toMatrix_apply]
  ring

lemma adm {K : Set P} (hk : IsCompact K) : ∃ b, IsAdmissible K b := by
  obtain ⟨R,hR,hK⟩ := hk.isBounded.subset_ball_lt 0 0
  let c : ℝˣ := Units.mk0 R hR.ne'
  refine ⟨eb.unitsSMul (fun _ => c), ?_⟩
  intro v hv hvK
  have h : ∀ i, ∃ z : ℤ, v i = z * R := by
    clear hvK
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,rfl⟩ := hw
      intro i
      by_cases e : i = j
      · subst i
        exact ⟨1, by simp [Basis.unitsSMul_apply, Units.smul_def, eb, c]⟩
      · exact ⟨0, by simp [Basis.unitsSMul_apply, Units.smul_def, eb, c, e]⟩
    | zero => exact fun _ => ⟨0, by simp⟩
    | add v w _ _ hv hw =>
      intro i
      obtain ⟨a,ha⟩ := hv i
      obtain ⟨b,hb⟩ := hw i
      exact ⟨a+b, by simp [ha,hb,add_mul]⟩
    | smul a x _ hx =>
      intro i
      obtain ⟨z,hz⟩ := hx i
      exact ⟨a*z, by simp [hz, zsmul_eq_mul, mul_assoc]⟩
  ext i
  obtain ⟨z,hz⟩ := h i
  have hv' := lt_of_le_of_lt (PiLp.norm_apply_le v i) (mem_ball_zero_iff.mp (hK hvK))
  rw [Real.norm_eq_abs,hz,abs_mul,abs_of_pos hR] at hv'
  have hl : |(z : ℝ)| < 1 := (mul_lt_mul_iff_left₀ hR).mp (by simpa using hv')
  have : |z| < 1 := by exact_mod_cast hl
  simp [hz, show z = 0 by rw [abs_lt] at this; omega]

lemma lowdet {K : Set P} (h : IsConvexBodyAroundOrigin K) : 0 < criticalDet K := by
  obtain ⟨r,hr,hrK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h.2.2)
  have hv : 0 < volume.real (ball (0:P) r) := ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' (by finiteness)
  apply lt_of_lt_of_le (show 0 < volume.real (ball (0:P) r) / 4 by positivity)
  apply le_csInf
  · obtain ⟨b,hb⟩ := adm h.1
    exact ⟨_,b,hb,rfl⟩
  rintro _ ⟨b,hb,rfl⟩
  have : Countable ↥(Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable ↥(Submodule.span ℤ (Set.range b)))
  have bound : volume (ball (0:P) r) ≤ volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ P := by
    by_contra! bad
    obtain ⟨x,hx,hy⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' b volume) (by intro x h; simpa using h) (convex_ball _ _) bad
    exact hx (Subtype.ext (hb x x.property (hrK hy)))
  rw [ZSpan.measure_fundamentalDomain b volume eb, measure_congr
    (ZSpan.fundamentalDomain_ae_parallelepiped eb volume)] at bound
  have unit : volume (parallelepiped eb) = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).volume_parallelepiped
  rw [unit,mul_one] at bound
  have hle := ENNReal.toReal_mono (by finiteness) bound
  simp [P,E,ENNReal.toReal_mul,ENNReal.toReal_pow] at hle
  rw [det_formula, div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  simpa [measureReal_def,show (2:ℝ)^2 = 4 by norm_num] using hle

def Covers (K H : Set P) : Prop := ∀ x ∈ K, x ∈ H ∨ -x ∈ H

lemma decrease {K H : Set P} (h : IsConvexBodyAroundOrigin K)
    (hc : IsCompact H) (hv : Convex ℝ H) (hcover : Covers K H) (ha : volume H < volume K) :
    ∃ L : Set P, IsConvexBodyAroundOrigin L ∧ ratio L < ratio K := by
  have h0 : (0:P) ∈ H := by simpa using hcover 0 (interior_subset h.2.2)
  have ht := tendsto_measure_cthickening (μ := volume) (s := H)
    ⟨1, one_pos, hc.cthickening.measure_lt_top.ne⟩
  rw [hc.isClosed.closure_eq] at ht
  obtain ⟨r,hr,hrv⟩ := ((eventually_mem_nhdsWithin :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0).and
    ((ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ha))).exists
  change 0 < r at hr
  let L := cthickening r H
  have hL : IsConvexBodyAroundOrigin L :=
    ⟨hc.cthickening, hv.cthickening r, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (ball_mem_nhds (0:P) hr)
        ((ball_subset_thickening h0 r).trans (thickening_subset_cthickening _ _)))⟩
  have hD : criticalDet K ≤ criticalDet L := by
    apply le_csInf
    · obtain ⟨b,hb⟩ := adm hL.1
      exact ⟨_,b,hb,rfl⟩
    rintro _ ⟨b,hb,rfl⟩
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨a,_,rfl⟩
      exact Real.sqrt_nonneg _
    refine ⟨b, ?_, rfl⟩
    intro v hv hK
    rcases hcover v hK with hx|hx
    · exact hb v hv (self_subset_cthickening H hx)
    · exact neg_eq_zero.mp (hb (-v) ((lattice b).neg_mem hv) (self_subset_cthickening H hx))
  refine ⟨L,hL,lt_of_le_of_lt (div_le_div_of_nonneg_left ENNReal.toReal_nonneg
    (lowdet h) hD) ((div_lt_div_iff_of_pos_right (lowdet h)).mpr ?_)⟩
  exact (ENNReal.toReal_lt_toReal hL.1.measure_lt_top.ne h.1.measure_lt_top.ne).mpr hrv

section

-- Area in units of the standard triangle, and gluing across a line.
def e : P := eb 0
@[simp] lemma e0 : e 0 = 1 := by simp [e,eb]
@[simp] lemma e1 : e 1 = 0 := by simp [e,eb]
def tri (a b c : P) := convexHull ℝ ({a,b,c} : Set P)
def unitA := volume.real (tri 0 (eb 0) (eb 1))
lemma unitA_pos : 0 < unitA := by
  have h : range eb = {eb 0, eb 1} := by ext; simp [Fin.exists_fin_two,eq_comm]
  have hne : (interior (tri 0 (eb 0) (eb 1))).Nonempty := by
    apply (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
    rw [affineSpan_convexHull, ← h]
    ext x
    change x ∈ (affineSpan ℝ (insert 0 (range eb)) : Set P) ↔ _
    rw [affineSpan_insert_zero,eb.span_eq]; simp
  exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hne).trans_le
    (measure_mono interior_subset)).ne' ((Set.finite_singleton _ |>.insert _ |>.insert _
      |>.isCompact_convexHull ℝ).measure_lt_top.ne)

def area (S : Set P) := volume.real S / unitA
lemma mono {S T : Set P} (h : S ⊆ T) (ht : IsCompact T) : area S ≤ area T :=
  div_le_div_of_nonneg_right (measureReal_mono h ht.measure_lt_top.ne) unitA_pos.le

lemma add {S T : Set P} (hs : IsCompact S) (ht : IsCompact T)
    (h : volume (S ∩ T) = 0) : area (S ∪ T) = area S + area T := by
  unfold area
  rw [← add_div,measureReal_union₀ ht.measurableSet.nullMeasurableSet h
    hs.measure_lt_top.ne ht.measure_lt_top.ne]

lemma area_tri (a b c : P) : area (tri a b c) =
    |(b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)| := by
  let f := eb.constr ℝ ![b-a,c-a]
  have hh : tri a b c = a +ᵥ (f '' tri 0 (eb 0) (eb 1)) := by
    unfold tri
    rw [LinearMap.image_convexHull, ← convexHull_vadd]
    congr 1
    simp only [image_insert_eq, image_singleton, map_zero, f, Basis.constr_basis]
    change _ = (fun x => a + x) '' _
    simp [image_insert_eq,add_sub_cancel]
  have det : f.det = (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1) := by
    rw [← LinearMap.det_toMatrix eb, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, f, Basis.constr_basis]
    simp [eb, OrthonormalBasis.coe_toBasis_repr_apply]
  unfold area
  rw [hh,measureReal_def,measure_vadd,Measure.addHaar_image_linearMap,det, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  exact mul_div_cancel_right₀ _ unitA_pos.ne'

lemma seg_null (a b : P) : volume (segment ℝ a b) = 0 := by
  have ha := area_tri a b b
  rw [sub_self,abs_zero] at ha
  simp only [tri, insert_eq_of_mem (mem_singleton _), convexHull_pair] at ha
  exact (ENNReal.toReal_eq_zero_iff _).mp
    ((div_eq_zero_iff.mp ha).resolve_right unitA_pos.ne') |>.resolve_right
    (show IsCompact (segment ℝ a b) by rw [← convexHull_pair]; exact ((finite_singleton b).insert a).isCompact_convexHull ℝ).measure_lt_top.ne

lemma glue {a b : P} {C D : Set P} (hc : Convex ℝ C) (hd : Convex ℝ D)
    (ha : a ∈ C) (hb : b ∈ D) {f : P → ℝ} (hf : Continuous f)
    (hfa : f a ≤ 0) (hfb : 0 ≤ f b)
    (hh : ∀ z ∈ segment ℝ a b, f z = 0 → z ∈ C ∩ D) : segment ℝ a b ⊆ C ∪ D := by
  obtain ⟨z,hz,he⟩ := (convex_segment a b).isPreconnected.intermediate_value
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b) hf.continuousOn
    (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨hfa,hfb⟩)
  have hz' := hh z hz he
  rw [segment_eq_image_lineMap] at hz ⊢
  obtain ⟨t,ht,rfl⟩ := hz
  rintro _ ⟨u,hu,rfl⟩
  let g := AffineMap.lineMap a b (k := ℝ)
  rcases le_total u t with h|h
  · left
    exact (hc.affine_preimage g).segment_subset (x:=0) (y:=t)
      (by simpa [g] using ha) hz'.1 (Icc_subset_segment ⟨hu.1,h⟩)
  · right
    exact (hd.affine_preimage g).segment_subset (x:=t) (y:=1)
      hz'.2 (by simpa [g] using hb) (Icc_subset_segment ⟨h,hu.2⟩)

end

section

-- Geometric constraints on extreme points in order of increasing x/y.
def d (p q : P) := q 0 * p 1 - p 0 * q 1
def z (p q : P) := p 1 + q 1 - d p q
def angle (p : P) := p 0 / p 1
def prior (p q : P) := angle p < angle q
def vertex (H : Set P) := {p ∈ extremePoints ℝ H | 0 < p 1}

structure Cap (H : Set P) : Prop where
  conv : Convex ℝ H
  left : -e ∈ H
  right : e ∈ H
  up : ∀ p ∈ H, 0 ≤ p 1

variable {H : Set P} {p q r : P}

lemma base {w : P} (hw : w 1 = 0) (h : |w 0| ≤ 1) : w ∈ segment ℝ (-e) e := by
  rw [abs_le] at h
  refine ⟨(1-w 0)/2,(1+w 0)/2, by linarith,by linarith,by ring,?_⟩
  ext i; fin_cases i <;> simp [hw]; ring

lemma not_far (c : Cap H) (hp : p ∈ vertex H) (hq : q ∈ H) (hn : p ≠ q) :
    q 1 - p 1 < |d p q| := by
  have a := hp.2
  by_contra! h
  have b := (abs_nonneg _).trans h
  rcases (sub_nonneg.mp b).eq_or_lt with he|he
  · have hd := abs_nonpos_iff.mp (h.trans (by linarith))
    apply hn
    ext i; fin_cases i
    · change p 0 = q 0
      apply mul_right_cancel₀ a.ne'
      unfold d at hd
      rw [←he] at hd
      linarith
    · exact he
  have m := sub_pos.mpr he
  have k := a.trans he
  let w := (-(d p q)/(q 1-p 1)) • e
  have hw : w ∈ H := by
    apply c.conv.segment_subset c.left c.right
    apply base (by simp [w])
    simpa [w,abs_div,abs_of_pos m] using (div_le_one m).mpr h
  have hf := hp.1.2 hw hq (show p ∈ openSegment ℝ w q from
    ⟨(q 1-p 1)/q 1,p 1/q 1,div_pos m k,div_pos a k, by field_simp; ring, by
      ext i; fin_cases i <;> simp [w,d] <;> field_simp; ring⟩)
  have : p 1 = 0 := by rw [←hf]; simp [w]
  exact a.ne' this

lemma dist_bound (c : Cap H) (hp : p ∈ vertex H) (hq : q ∈ vertex H) (h : prior p q) :
    0 < d p q ∧ q 1 - p 1 < d p q ∧ p 1 - q 1 < d p q := by
  have hn : p ≠ q := by rintro rfl; exact lt_irrefl _ h
  have hd : 0 < d p q := sub_pos.mpr ((div_lt_div_iff₀ hp.2 hq.2).mp h)
  refine ⟨hd,?_,?_⟩
  · simpa [abs_of_pos hd] using not_far c hp hq.1.1 hn
  · rw [← abs_of_pos hd,show d p q = -d q p by unfold d; ring,abs_neg]
    exact not_far c hq hp.1.1 (Ne.symm hn)

lemma angle_inj (c : Cap H) : InjOn angle (vertex H) := by
  intro p hp q hq he
  by_contra hn
  have hd := (div_eq_div_iff hp.2.ne' hq.2.ne').mp he
  have h1 := not_far c hp hq.1.1 hn
  have h2 := not_far c hq hp.1.1 (Ne.symm hn)
  simp [d,hd] at h1 h2
  linarith

lemma strict (c : Cap H) (hp : p ∈ vertex H) (hq : q ∈ vertex H) (hr : r ∈ vertex H)
    (hpq : prior p q) (hqr : prior q r) (hn : 0 ≤ z p r) :
    z p r < z p q ∧ z p r < z q r := by
  obtain ⟨_,ha,hb⟩ := dist_bound c hp hq hpq
  obtain ⟨_,hc,hd⟩ := dist_bound c hq hr hqr
  have eq : d p r * q 1 = d p q * r 1 + d q r * p 1 := by unfold d; ring
  have t : z p r * q 1 = z p q * r 1 - (r 1 - q 1 + d q r) * p 1 := by
    unfold z; linarith
  have u : z p r * q 1 = z q r * p 1 - (p 1 - q 1 + d p q) * r 1 := by
    unfold z; linarith
  have ap := hp.2
  have aq := hq.2
  have ar := hr.2
  have hz1 : 0 < z p q := pos_of_mul_pos_left
    (show 0 < z p q * r 1 by nlinarith [mul_pos (show 0 < r 1 - q 1 + d q r by linarith) ap]) ar.le
  have hz2 : 0 < z q r := pos_of_mul_pos_left
    (show 0 < z q r * p 1 by nlinarith [mul_pos (show 0 < p 1 - q 1 + d p q by linarith) ar]) ap.le
  constructor
  · apply lt_of_mul_lt_mul_right _ aq.le
    rcases le_total (r 1) (q 1) with h|h
    · nlinarith [mul_pos (show 0 < r 1 - q 1 + d q r by linarith) ap]
    · have : z p q < 2*p 1 := by unfold z; linarith
      nlinarith [mul_le_mul_of_nonneg_right this.le (sub_nonneg.mpr h)]
  · apply lt_of_mul_lt_mul_right _ aq.le
    rcases le_total (p 1) (q 1) with h|h
    · nlinarith [mul_pos (show 0 < p 1 - q 1 + d p q by linarith) ar]
    · have : z q r < 2*r 1 := by unfold z; linarith
      nlinarith [mul_le_mul_of_nonneg_right this.le (sub_nonneg.mpr h)]

def side (q w : P) := (1+w 0)*q 1 - (1+q 0)*w 1
lemma on_edge (c : Cap H) (hq : q ∈ vertex H) {w : P} (hw : w ∈ H)
    (he : side q w = 0) : w ∈ segment ℝ (-e) q := by
  have ha := hq.2
  have hb := c.up w hw
  unfold side at he
  have hc : w 1 ≤ q 1 := by
    by_contra! hn
    have h := not_far c hq hw (by rintro rfl; exact lt_irrefl _ hn)
    rw [show d q w = w 1 - q 1 by unfold d; linarith,abs_of_pos (sub_pos.mpr hn)] at h
    exact lt_irrefl _ h
  refine ⟨(q 1-w 1)/q 1,w 1/q 1,div_nonneg (by linarith) ha.le,div_nonneg hb ha.le,
    by field_simp; ring,?_⟩
  ext i; fin_cases i <;> simp <;> field_simp; linarith

end

section

-- Adding the first vertex adds a triangle along the exposed left edge.
def pts (L : List P) : Set P := {w | w ∈ L ∨ w = -e ∨ w = e}
def poly (L : List P) := convexHull ℝ (pts L)
def cost (L : List P) := area (poly L)
def bonus (p : P) : List P → ℝ
| [] => 0
| q::_ => z p q
variable {H : Set P} {p q r : P} {L : List P}
lemma pts_cons : pts (p::L) = insert p (pts L) := by ext; simp [pts,or_assoc]
lemma pts_nil : pts [] = {-e,e} := by ext; simp [pts]
lemma pcomp (L : List P) : IsCompact (poly L) := by
  apply Set.Finite.isCompact_convexHull
  induction L with
  | nil => rw [pts_nil]; exact (finite_singleton _).insert _
  | cons p L h => rw [pts_cons]; exact h.insert _
lemma psub (c : Cap H) (hv : ∀ p ∈ L, p ∈ H) : poly L ⊆ H := by
  apply convexHull_min _ c.conv
  rintro p (h|rfl|rfl)
  · exact hv _ h
  · exact c.left
  · exact c.right
lemma cost_nil : cost [] = 0 := by
  simp [cost,poly,area,pts_nil,convexHull_pair,measureReal_def,seg_null]
lemma sing (hp : 0 < p 1) : cost [p] = 2 * p 1 := by
  unfold cost poly
  rw [pts_cons,pts_nil]
  change area (tri p (-e) e) = _
  rw [area_tri]
  simp only [PiLp.neg_apply,e0,e1]
  rw [abs_of_pos (by linarith)]
  ring
lemma three (a b c : P) : IsCompact (tri a b c) :=
  (((finite_singleton c).insert b).insert a).isCompact_convexHull ℝ
lemma sideC (q : P) : Convex ℝ {w | 0 ≤ side q w} ∧ Convex ℝ {w | side q w ≤ 0} := by
  have lin (a b : ℝ) (hab : a+b=1) (u v : P) :
      side q (a • u + b • v) = a * side q u + b * side q v := by
    simp [side]; linear_combination -q 1 * hab
  constructor
  · intro u hu v hv a b ha hb hab
    change 0 ≤ side q _
    rw [lin _ _ hab]
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  · intro u hu v hv a b ha hb hab
    change side q _ ≤ 0
    rw [lin _ _ hab]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu)
      (mul_nonpos_of_nonneg_of_nonpos hb hv)

lemma side_lt (c : Cap H) (hp : p ∈ vertex H) (hq : q ∈ vertex H) (h : prior p q) :
    side q p < 0 ∧ 0 < side p q := by
  obtain ⟨_,a,_⟩ := dist_bound c hp hq h
  unfold d at a
  unfold side
  constructor <;> linarith

lemma cost_cons (c : Cap H) (hp : p ∈ vertex H) (hv : ∀ q ∈ L, q ∈ vertex H)
    (hs : L.Pairwise prior) (h : ∀ q ∈ L, prior p q) :
    cost (p::L) = cost L + 2*p 1 - bonus p L := by
  cases L with
  | nil => rw [cost_nil,sing hp.2,bonus]; ring
  | cons q L =>
    have hq := hv q (by simp)
    have a := (side_lt c hp hq (h _ (by simp))).1
    have hb : poly (q::L) ⊆ {w | 0 ≤ side q w} := by
      apply convexHull_min _ (sideC q).1
      rintro w (hw|rfl|rfl)
      · rcases List.mem_cons.mp hw with rfl|hw
        · simp [side]
        · exact (side_lt c hq (hv _ (by simp [hw])) ((List.pairwise_cons.mp hs).1 _ hw)).2.le
      · simp [side]
      · simp [side]; linarith [hq.2]
    have ht : tri p (-e) q ⊆ {w | side q w ≤ 0} := by
      apply convexHull_min _ (sideC q).2
      simp only [insert_subset_iff,singleton_subset_iff,mem_ofPred_eq]
      exact ⟨a.le,by simp [side],by simp [side]⟩
    have src : poly (p::q::L) ⊆ H := psub c (by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hp.1.1
      · exact (hv w hw).1.1)
    have htri : tri p (-e) q ⊆ poly (p::q::L) := by
      apply convexHull_mono
      simp [insert_subset_iff,pts]
    have hpoly : poly (q::L) ⊆ poly (p::q::L) :=
      convexHull_mono (by rw [pts_cons (p:=p)]; exact subset_insert _ _)
    have hp' : p ∈ tri p (-e) q := subset_convexHull ℝ _ (by simp)
    have he : poly (p::q::L) = tri p (-e) q ∪ poly (q::L) := by
      apply subset_antisymm _ (union_subset htri hpoly)
      unfold poly
      rw [pts_cons,convexHull_insert (show (pts (q::L)).Nonempty from ⟨q,by simp [pts]⟩),
        convexJoin_singleton_left]
      refine iUnion₂_subset fun w hw => glue (convex_convexHull ℝ _) (convex_convexHull ℝ _)
        hp' hw (f:=side q) (by unfold side; fun_prop) a.le (hb hw) ?_
      intro v hv he
      have inside := c.conv.segment_subset hp.1.1 (src (hpoly hw)) hv
      have hh := on_edge c hq inside he
      exact ⟨segment_subset_convexHull (by simp) (by simp) hh,
        segment_subset_convexHull (by simp [pts]) (by simp [pts]) hh⟩
    have hnull : volume (tri p (-e) q ∩ poly (q::L)) = 0 := by
      refine measure_mono_null ?_ (seg_null (-e) q)
      intro w hw
      exact on_edge c hq (src (htri hw.1)) (le_antisymm (ht hw.1) (hb hw.2))
    unfold cost
    rw [he, add (three _ _ _) (pcomp _) hnull, area_tri,bonus]
    simp only [PiLp.neg_apply,e0,e1]
    unfold side at a
    rw [abs_of_pos (by linarith)]
    unfold z d
    ring

end

section

-- Induct on the ordered list while retaining a bound for every pair of different colors.
variable {H : Set P} {p q r : P} {L : List P}
def pick (f : P → Bool) (b : Bool) (L : List P) := L.filter (fun x => f x == b)
@[simp] lemma mpick {f : P → Bool} {b : Bool} : p ∈ pick f b L ↔ p ∈ L ∧ f p = b := by
  simp [pick]
def total (f : P → Bool) (L : List P) := cost (pick f true L) + cost (pick f false L)
def Cross (H : Set P) (f : P → Bool) :=
  ∀ ⦃p q⦄, p ∈ vertex H → q ∈ vertex H → prior p q → f p ≠ f q → 0 ≤ z p q
def Good (_H : Set P) (f : P → Bool) (L : List P) :=
  cost L ≤ total f L ∧ ∀ ⦃p q⦄, p ∈ L → q ∈ L → prior p q → f p ≠ f q →
    cost L + z p q ≤ total f L

lemma total_cons (f : P → Bool) (c : Cap H) (hp : p ∈ vertex H) (hv : ∀ q ∈ L, q ∈ vertex H)
    (hs : L.Pairwise prior) (h : ∀ q ∈ L, prior p q) :
    total f (p::L) = total f L + 2*p 1 - bonus p (pick f (f p) L) := by
  have hg := cost_cons c hp (L:=pick f (f p) L) (fun q hq => hv q (mpick.mp hq).1)
    (hs.filter _) (fun q hq => h q (mpick.mp hq).1)
  unfold total pick
  unfold pick at hg
  cases he : f p <;> simp [he] at hg ⊢ <;> linarith

lemma estimate {f : P → Bool} (c : Cap H) (hc : Cross H f)
    (hv : ∀ q ∈ L, q ∈ vertex H) (hs : L.Pairwise prior) : Good H f L := by
  induction L with
  | nil => simp [Good,total,pick,cost_nil]
  | cons p L ih =>
    have hp := hv p (by simp)
    have hu : ∀ q ∈ L, q ∈ vertex H := fun q hq => hv _ (List.mem_cons_of_mem _ hq)
    obtain ⟨h,hs'⟩ := List.pairwise_cons.mp hs
    have ht := ih hu hs'
    have eq := total_cons f c hp hu hs' h
    have eq' := cost_cons c hp hu hs' h
    have bound : bonus p (pick f (f p) L) ≤ bonus p L ∧
        ∀ r ∈ L, f p ≠ f r → cost L + bonus p (pick f (f p) L) + z p r ≤ total f L + bonus p L := by
      cases L with
      | nil => simp [pick,bonus]
      | cons q L =>
        have mq : q ∈ q::L := by simp
        have hq := hu q mq
        have hpq := h q mq
        have hqr := (List.pairwise_cons.mp hs').1
        by_cases he : f p = f q
        · rw [show pick f (f p) (q::L) = q :: pick f (f p) L by simp [pick,he],bonus,bonus]
          refine ⟨le_rfl,?_⟩
          intro r hr hn
          have t := hqr r ((List.mem_cons.mp hr).resolve_left (by rintro rfl; contradiction))
          have w := ht.2 mq hr t (by rw [←he]; exact hn)
          have b := (strict c hp hq (hu r hr) hpq t (hc hp (hu r hr) (h r hr) hn)).2
          linarith
        have h0 := hc hp hq hpq he
        have bx : bonus p (pick f (f p) (q::L)) ≤ z p q ∧
            cost (q::L) + bonus p (pick f (f p) (q::L)) ≤ total f (q::L) := by
          cases hh : pick f (f p) (q::L) with
          | nil => simp [bonus,h0,ht.1]
          | cons v V =>
            obtain ⟨mv,ev⟩ := mpick.mp (show v ∈ pick f (f p) (q::L) by rw [hh]; simp)
            have t := hqr v ((List.mem_cons.mp mv).resolve_left (by rintro rfl; exact he ev.symm))
            rw [bonus]
            rcases le_total (z p v) 0 with hn|hn
            · exact ⟨hn.trans h0,by linarith [ht.1]⟩
            obtain ⟨a,b⟩ := strict c hp hq (hu v mv) hpq t hn
            exact ⟨a.le,by linarith [ht.2 mq mv t (by rw [ev]; exact Ne.symm he)]⟩
        refine ⟨bx.1,?_⟩
        intro r hr hn
        rw [bonus]
        apply add_le_add bx.2
        rcases List.mem_cons.mp hr with rfl|mr
        · exact le_rfl
        exact (strict c hp hq (hu r hr) hpq (hqr r mr) (hc hp (hu r hr) (h r hr) hn)).1.le
    refine ⟨by linarith [ht.1,bound.1],?_⟩
    intro x y mx my hxy hn
    have my' := (List.mem_cons.mp my).resolve_left (by
      rintro rfl
      rcases List.mem_cons.mp mx with rfl|mx'
      · exact lt_irrefl _ hxy
      · exact (lt_asymm hxy (h _ mx')))
    rcases List.mem_cons.mp mx with rfl|mx'
    · linarith [bound.2 _ my' hn]
    · linarith [bound.1, ht.2 mx' my' hxy hn]

end

section

-- Approximate the hull by finite polygons that contain any prescribed finite set of vertices.
variable {H A B : Set P} {p q r : P} {L : List P} {f : P → Bool}
lemma sorted (c : Cap H) {s : Set P} (hs : s.Finite) (hv : s ⊆ vertex H) :
    ∃ L : List P, L.Pairwise prior ∧ ∀ x, x ∈ L ↔ x ∈ s := by
  classical
  let le (a b : P) := decide (angle a ≤ angle b)
  let L := hs.toFinset.toList.mergeSort le
  have hL : ∀ x, x ∈ L ↔ x ∈ s := by simp [L]
  refine ⟨L,?_,hL⟩
  have hn : L.Pairwise (· ≠ ·) := List.nodup_mergeSort.mpr hs.toFinset.nodup_toList
  have ht : L.Pairwise (fun a b => le a b = true) := List.pairwise_mergeSort
    (by simp [le]; exact fun a b c => le_trans) (by simp [le]; exact fun a b => le_total _ _) _
  apply List.Pairwise.imp_of_mem _ (ht.and hn)
  intro a b ha hb hh
  have he : angle a ≤ angle b := of_decide_eq_true hh.1
  exact he.lt_of_ne (fun h => hh.2 (angle_inj c (hv ((hL _).mp ha)) (hv ((hL _).mp hb)) h))

structure Colors (H A B : Set P) (f : P → Bool) : Prop where
  cap : Cap H
  ac : Cap A
  bc : Cap B
  hk : IsCompact H
  ak : IsCompact A
  bk : IsCompact B
  at0 : ∀ p ∈ extremePoints ℝ H, p 1 = 0 → |p 0| ≤ 1
  color : ∀ p ∈ vertex H, (f p = true → p ∈ A) ∧ (f p = false → p ∈ B)
  cross : Cross H f

lemma closed_bound (h : Colors H A B f) {U : Set P} (hu : IsClosed U) (hc : Cap U)
    (hv : vertex H ⊆ U) : H ⊆ U := by
  have hh := closure_convexHull_extremePoints h.hk h.cap.conv
  rw [←hh]
  apply hu.closure_subset_iff.mpr
  apply convexHull_min _ hc.conv
  intro w hw
  rcases (h.cap.up w hw.1).eq_or_lt with he|he
  · exact hc.conv.segment_subset hc.left hc.right (base he.symm (h.at0 _ hw he.symm))
  · exact hv ⟨hw,he⟩

lemma total_bound (h : Colors H A B f) (hv : ∀ p ∈ L, p ∈ vertex H) :
    total f L ≤ area A + area B := by
  apply add_le_add
  · apply mono _ h.ak
    apply psub h.ac
    intro p hp
    obtain ⟨m,e⟩ := mpick.mp hp
    exact (h.color p (hv _ m)).1 e
  · apply mono _ h.bk
    apply psub h.bc
    intro p hp
    obtain ⟨m,e⟩ := mpick.mp hp
    exact (h.color p (hv _ m)).2 e

lemma approx (h : Colors H A B f) {s : Set P} (hs : s.Finite) (hv : s ⊆ vertex H)
    {a : ℝ} (bound : ∀ L : List P, L.Pairwise prior → (∀ x ∈ L, x ∈ vertex H) →
      (∀ x ∈ s, x ∈ L) → cost L ≤ a) : area H ≤ a := by
  classical
  have hsep : TopologicalSpace.IsSeparable (vertex H) := by
    simpa using (TopologicalSpace.isSeparable_range
      (continuous_subtype_val (p:=fun x => x ∈ vertex H)))
  obtain ⟨t,ht,htc,htd⟩ := hsep.exists_countable_dense_subset
  have : Countable ↥t := htc
  let T (i : Finset ↥t) : Set P := s ∪ (Subtype.val '' (i : Set ↥t))
  let U (i : Finset ↥t) := convexHull ℝ (T i ∪ {-e,e})
  have hm : Monotone U := by
    intro i j hij
    exact convexHull_mono (union_subset_union_left _ (union_subset_union_right _
      (image_mono (show (i : Set ↥t) ⊆ j from hij))))
  have hss (i) : T i ⊆ vertex H := union_subset hv (by rintro _ ⟨x,_,rfl⟩; exact ht x.2)
  have hu (i) : U i ⊆ H := convexHull_min (union_subset
    (fun _ hx => (hss i hx).1.1) (by simp [insert_subset_iff,h.cap.left,h.cap.right])) h.cap.conv
  have hb (i) : area (U i) ≤ a := by
    obtain ⟨L,hL,hm⟩ := sorted h.cap (hs.union (i.finite_toSet.image _)) (hss i)
    have eq : U i = poly L := by
      unfold U poly
      congr 1
      ext w
      simp only [pts,mem_ofPred_eq,hm,mem_union,mem_insert_iff,mem_singleton_iff]
      rfl
    rw [eq]
    exact bound L hL (fun x hx => hss i ((hm _).mp hx)) (fun x hx => (hm _).mpr (.inl hx))
  let W := ⋃ i, U i
  have hw : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    exact mem_iUnion.mpr ⟨k,convex_convexHull ℝ _ (hm hik hi) (hm hjk hj) ha hb hab⟩
  have hw' : W ⊆ H := iUnion_subset hu
  have hH : H ⊆ closure W := by
    apply closed_bound h isClosed_closure ⟨hw.closure,?_,?_,?_⟩
    · apply htd.trans
      apply closure_mono
      intro x hx
      exact mem_iUnion.mpr ⟨{⟨x,hx⟩},subset_convexHull ℝ _ (.inl (.inr ⟨⟨x,hx⟩,by simp,rfl⟩))⟩
    · exact subset_closure (mem_iUnion.mpr ⟨∅,subset_convexHull ℝ _ (.inr (by simp))⟩)
    · exact subset_closure (mem_iUnion.mpr ⟨∅,subset_convexHull ℝ _ (.inr (by simp))⟩)
    · intro p hp
      apply h.cap.up p
      exact h.hk.isClosed.closure_subset_iff.mpr hw' hp
  have ha : 0 ≤ a * unitA := (measureReal_nonneg.trans ((div_le_iff₀ unitA_pos).mp (hb ∅)))
  apply (div_le_iff₀ unitA_pos).mpr
  apply (ENNReal.le_ofReal_iff_toReal_le h.hk.measure_lt_top.ne ha).mp
  apply (measure_mono hH).trans
  rw [← measure_sdiff_null (hw.addHaar_frontier volume),closure_sdiff_frontier]
  apply (measure_mono interior_subset).trans
  unfold W
  rw [hm.measure_iUnion]
  exact iSup_le fun i => (ENNReal.le_ofReal_iff_toReal_le
    (measure_ne_top_of_subset (hu i) h.hk.measure_lt_top.ne) ha).mpr
    ((div_le_iff₀ unitA_pos).mp (hb i))

end

section

-- In the equality case every pair of different colors has zero z.
variable {H A B : Set P} {p q r : P} {L : List P} {f : P → Bool}

lemma same_area {U V : Set P} (hc : Convex ℝ V) (hk : IsCompact V) (hu : IsCompact U)
    (hi : (interior V).Nonempty) (hs : U ⊆ V) (he : area V ≤ area U) : V ⊆ U := by
  have h : interior V ⊆ U := by
    by_contra! hh
    have pos := (isOpen_interior.sdiff hu.isClosed).measure_pos volume
      (Set.not_subset.mp hh)
    have hn := pos.trans_le (measure_mono (sdiff_subset_sdiff interior_subset (Subset.refl U)))
    rw [measure_sdiff hs hu.measurableSet.nullMeasurableSet hu.measure_lt_top.ne] at hn
    have hh' := (div_le_div_iff_of_pos_right unitA_pos).mp he
    exact ((ENNReal.toReal_lt_toReal hu.measure_lt_top.ne hk.measure_lt_top.ne).mpr
      (tsub_pos_iff_lt.mp hn)).not_ge hh'
  have h' := hu.isClosed.closure_subset_iff.mpr h
  rwa [hc.closure_interior_eq_closure_of_nonempty_interior hi,hk.isClosed.closure_eq] at h'

lemma pcap (c : Cap H) (hv : ∀ p ∈ L, p ∈ vertex H) : Cap (poly L) :=
  ⟨convex_convexHull ℝ _,subset_convexHull ℝ _ (by simp [pts]),subset_convexHull ℝ _ (by simp [pts]),
    fun p hp => c.up _ (psub c (fun q hq => (hv _ hq).1.1) hp)⟩

structure Tight (H A B : Set P) (f : P → Bool) extends Colors H A B f where
  eq : area A + area B ≤ area H
  ai : (interior A).Nonempty
  bi : (interior B).Nonempty

lemma zero_cross (h : Tight H A B f) (hp : p ∈ vertex H) (hq : q ∈ vertex H)
    (hpr : prior p q) (he : f p ≠ f q) : z p q = 0 := by
  have hb : area H ≤ area A + area B - z p q := by
    apply approx h.toColors ((finite_singleton q).insert p) (by simp [insert_subset_iff,hp,hq])
    intro L hs hv hm
    have hg := (estimate h.cap h.cross hv hs).2 (hm p (by simp)) (hm q (by simp)) hpr he
    linarith [total_bound h.toColors hv]
  exact le_antisymm (by linarith [h.eq]) (h.cross hp hq hpr he)

lemma swap (h : Tight H A B f) : Tight H B A (fun x => !(f x)) := by
  refine ⟨⟨h.cap,h.bc,h.ac,h.hk,h.bk,h.ak,h.at0,?_,?_⟩,by linarith [h.eq],h.bi,h.ai⟩
  · intro x hx
    simpa using (h.color x hx).symm
  · intro x y hx hy hxy hn
    exact h.cross hx hy hxy (by simpa using hn)

lemma other (h : Tight H A B f) : ∃ p ∈ vertex H, f p = true := by
  by_contra! hh
  have hb := closed_bound h.toColors h.bk.isClosed h.bc (fun x hx =>
    (h.color x hx).2 (by simpa using hh x hx))
  have pa : 0 < area A := div_pos (ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume h.ai).trans_le (measure_mono interior_subset)).ne'
    h.ak.measure_lt_top.ne) unitA_pos
  linarith [h.eq,mono hb h.bk]

lemma alt (h : Tight H A B f) (hp : p ∈ vertex H) (hq : q ∈ vertex H) (hr : r ∈ vertex H)
    (a : prior p q) (b : prior q r) :
    (f p ≠ f q → f q ≠ f r) ∧ (f q ≠ f r → f p ≠ f q) := by
  have hc : f p ≠ f r → z p r = 0 := zero_cross h hp hr (lt_trans a b)
  constructor
  · intro hn he
    have ht := hc (by rw [←he]; exact hn)
    linarith [(strict h.cap hp hq hr a b ht.ge).1,zero_cross h hp hq a hn]
  · intro hn he
    have ht := hc (by rw [he]; exact hn)
    linarith [(strict h.cap hp hq hr a b ht.ge).2,zero_cross h hq hr b hn]

lemma bet (h : Tight H A B f) (hp : p ∈ vertex H) (hq : q ∈ vertex H) (hr : r ∈ vertex H)
    (a : prior p r) (h1 : f p = true) (h2 : f q = false) (h3 : f r = true) :
    prior p q ∧ prior q r := by
  have b : prior p q := by
    rcases lt_trichotomy (angle p) (angle q) with b|b|b
    · exact b
    · have := angle_inj h.cap hp hq b; grind
    · exact False.elim ((alt h hq hp hr b a).1 (by simp [h1,h2]) (by rw [h1,h3]))
  refine ⟨b,?_⟩
  rcases lt_trichotomy (angle q) (angle r) with t|t|t
  · exact t
  · have := angle_inj h.cap hq hr t; grind
  · exact False.elim ((alt h hp hr hq a t).2 (by simp [h2,h3]) (by rw [h1,h3]))

end

section

-- Three alternating vertices force strict inequality via the negative outer z.
variable {H A B : Set P} {p q r : P} {L : List P} {f : P → Bool}

lemma same_side (h : Tight H A B f) (hp : p ∈ vertex H) (hq : q ∈ vertex H) (hr : r ∈ vertex H)
    (a : prior p q) (b : prior r q) (h1 : f p ≠ f q) (h2 : f r = f p) : p = r := by
  rcases lt_trichotomy (angle p) (angle r) with t|t|t
  · exact False.elim ((alt h hp hr hq t b).2 (by rwa [h2]) h2.symm)
  · exact angle_inj h.cap hp hr t
  · exact False.elim ((alt h hr hp hq t a).2 h1 h2)

lemma same_right (h : Tight H A B f) (hp : p ∈ vertex H) (hq : q ∈ vertex H) (hr : r ∈ vertex H)
    (a : prior q p) (b : prior q r) (h1 : f p ≠ f q) (h2 : f r = f p) : p = r := by
  rcases lt_trichotomy (angle p) (angle r) with t|t|t
  · exact False.elim ((alt h hq hp hr a t).1 h1.symm h2.symm)
  · exact angle_inj h.cap hp hr t
  · exact False.elim ((alt h hq hr hp b t).1 (by rw [h2]; exact h1.symm) h2)

lemma no_two (h : Tight H A B f) (hp : p ∈ vertex H) (hr : r ∈ vertex H)
    (a : prior p r) (h1 : f p = true) (h3 : f r = true) : False := by
  obtain ⟨q,hq,h2'⟩ := other (swap h)
  have h2 : f q = false := by simpa using h2'
  obtain ⟨b,t⟩ := bet h hp hq hr a h1 h2 h3
  have v : ∀ x ∈ [p,q,r], x ∈ vertex H := by simp [hp,hq,hr]
  have hc : H ⊆ poly [p,q,r] := by
    apply closed_bound h.toColors (pcomp _).isClosed (pcap h.cap v)
    intro w hw
    apply subset_convexHull ℝ _
    left
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    cases hw' : f w with
    | false =>
      have g := (bet h hp hw hr a h1 hw' h3).1
      exact .inr (.inl (same_right h hw hp hq g b (by simp [h1,hw']) (by rw [h2,hw'])))
    | true =>
      rcases lt_trichotomy (angle w) (angle q) with i|i|i
      · exact .inl (same_side h hw hq hp i b (by simp [h2,hw']) (by rw [h1,hw']))
      · have := angle_inj h.cap hw hq i; grind
      · exact .inr (.inr (same_right h hw hq hr i t (by simp [h2,hw']) (by rw [h3,hw'])))
  have hpr := cost_cons h.cap hp (L:=[r]) (by simp [hr]) (by simp) (by simp [a])
  have hqr := cost_cons h.cap hq (L:=[r]) (by simp [hr]) (by simp) (by simp [t])
  have hall := cost_cons h.cap hp (L:=[q,r]) (by simp [hq,hr]) (by simp [t]) (by simp [a,b])
  have hle : cost [p,r] + cost [q] ≤ area A + area B := by
    simpa [total,pick,h1,h2,h3] using total_bound h.toColors v
  have hpq := zero_cross h hp hq b (by simp [h1,h2])
  have ht := zero_cross h hq hr t (by simp [h2,h3])
  have hn : z p r < 0 := by
    by_contra! h'
    linarith [(strict h.cap hp hq hr b t h').1]
  have hu : area H ≤ cost [p,q,r] := mono hc (pcomp _)
  simp only [bonus] at hpr hqr hall
  linarith [h.eq,sing hq.2]

lemma unique (h : Tight H A B f) (hp : p ∈ vertex H) (hr : r ∈ vertex H)
    (h1 : f p = true) (h3 : f r = true) : p = r := by
  rcases lt_trichotomy (angle p) (angle r) with t|t|t
  · exact (no_two h hp hr t h1 h3).elim
  · exact angle_inj h.cap hp hr t
  · exact (no_two h hr hp t h3 h1).elim

lemma classify_aux (h : Tight H A B f) (hp : p ∈ vertex H) (hq : q ∈ vertex H)
    (h1 : f p = true) (h2 : f q = false) (b : prior p q) :
    A = poly [p] ∧ B = poly [q] ∧ z p q = 0 := by
  have hc : H ⊆ poly [p,q] := by
    apply closed_bound h.toColors (pcomp _).isClosed (pcap h.cap (by simp [hp,hq]))
    intro w hw
    apply subset_convexHull ℝ _
    left
    cases hw' : f w with
    | false =>
      have := unique (swap h) hw hq (by simp [hw']) (by simp [h2])
      simp [this]
    | true => simp [unique h hw hp hw' h1]
  have hle : area H ≤ cost [p,q] := mono hc (pcomp _)
  have hpq := zero_cross h hp hq b (by simp [h1,h2])
  have ht := cost_cons h.cap hp (L:=[q]) (by simp [hq]) (by simp) (by simp [b])
  rw [bonus,hpq] at ht
  have u : poly [p] ⊆ A := psub h.ac (by simp [(h.color p hp).1 h1])
  have v : poly [q] ⊆ B := psub h.bc (by simp [(h.color q hq).2 h2])
  have hu : cost [p] ≤ area A := mono u h.ak
  have hv : cost [q] ≤ area B := mono v h.bk
  have eq : area A ≤ cost [p] ∧ area B ≤ cost [q] := by
    constructor <;> linarith [sing hp.2,h.eq]
  exact ⟨subset_antisymm (same_area h.ac.conv h.ak (pcomp _) h.ai u eq.1) u,
    subset_antisymm (same_area h.bc.conv h.bk (pcomp _) h.bi v eq.2) v,hpq⟩

lemma classify (h : Tight H A B f) :
    ∃ p q : P, 0 < p 1 ∧ 0 < q 1 ∧ z p q = 0 ∧
      ((A = poly [p] ∧ B = poly [q]) ∨ (B = poly [p] ∧ A = poly [q])) := by
  obtain ⟨p,hp,h1⟩ := other h
  obtain ⟨q,hq,h2'⟩ := other (swap h)
  have h2 : f q = false := by simpa using h2'
  rcases lt_trichotomy (angle p) (angle q) with b|b|b
  · obtain ⟨a,b,c⟩ := classify_aux h hp hq h1 h2 b
    exact ⟨p,q,hp.2,hq.2,c,.inl ⟨a,b⟩⟩
  · have := angle_inj h.cap hp hq b; grind
  · obtain ⟨a,b,c⟩ := classify_aux (swap h) hq hp (by simp [h2]) (by simp [h1]) b
    exact ⟨q,p,hq.2,hp.2,c,.inr ⟨a,b⟩⟩

end

section

-- Normalize a diameter through the origin by an invertible linear map.
variable {K : Set P} {p q : P}

structure Minimal (K : Set P) : Prop where
  body : IsConvexBodyAroundOrigin K
  minimal : ∀ H : Set P, IsCompact H → Convex ℝ H → Covers K H → volume K ≤ volume H

structure Diameter (K : Set P) (p : P) : Prop where
  pos : p ∈ K
  neg : -p ∈ K
  norm : ∀ t : ℝ, t • p ∈ K → |t| ≤ 1

structure NormedK (K : Set P) extends Minimal K, Diameter K e

lemma symmMinimal (h : Minimal K) : Minimal (-K) := by
  refine ⟨⟨h.body.1.neg,h.body.2.1.neg,?_⟩,?_⟩
  · rw [mem_interior_iff_mem_nhds]
    have ht := continuous_neg.continuousAt (x := (0:P))
    have hm : K ∈ 𝓝 (-(0:P)) := by simpa [mem_interior_iff_mem_nhds] using h.body.2.2
    exact ht.preimage_mem_nhds hm
  · intro H hc hv hs
    rw [Measure.measure_neg]
    apply h.minimal H hc hv
    intro p hp
    simpa [or_comm] using hs (-p) (by simpa using hp)

lemma symmK (h : NormedK K) : NormedK (-K) :=
  ⟨symmMinimal h.toMinimal,⟨h.neg,by simpa using h.pos,fun t ht => by
    simpa using h.norm (-t) (by simpa using ht)⟩⟩

lemma first (h : Minimal K) : ∃ p : P, p ≠ 0 ∧ Diameter K p := by
  have hm := mem_interior_iff_mem_nhds.mp h.body.2.2
  have hg := continuous_gauge h.body.2.1 hm
  have hr : 1 < Module.rank ℝ P := by
    rw [← finrank_eq_rank]
    simp [P,E]
  have he : e ≠ 0 := by intro he; have h := e0; simp [he] at h
  have hc := (isPathConnected_compl_singleton_of_one_lt_rank hr (0:P)).isConnected.isPreconnected
  have ht : ∃ x : P, x ≠ 0 ∧ gauge K x = gauge K (-x) := by
    let g := fun x => gauge K x - gauge K (-x)
    have hgc : Continuous g := hg.sub (hg.comp continuous_neg)
    have a : e ∈ ({0} : Set P)ᶜ := he
    have b : -e ∈ ({0} : Set P)ᶜ := neg_ne_zero.mpr he
    have hb : g (-e) = -g e := by simp [g]
    have hz : 0 ∈ g '' ({0} : Set P)ᶜ := by
      rcases le_total (g e) 0 with t|t
      · exact hc.intermediate_value a b hgc.continuousOn ⟨t,by linarith⟩
      · exact hc.intermediate_value b a hgc.continuousOn ⟨by linarith,t⟩
    obtain ⟨x,hx,he⟩ := hz
    exact ⟨x,hx,sub_eq_zero.mp he⟩
  obtain ⟨x,hx,heq⟩ := ht
  have hp := (gauge_pos (absorbent_nhds_zero hm) (h.body.1.isVonNBounded ℝ)).mpr hx
  let w := (gauge K x)⁻¹ • x
  have a : gauge K w = 1 := by
    unfold w
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hp.le),smul_eq_mul,inv_mul_cancel₀ hp.ne']
  have b : gauge K (-w) = 1 := by
    unfold w
    rw [← smul_neg,gauge_smul_of_nonneg (inv_nonneg.mpr hp.le),←heq,smul_eq_mul,inv_mul_cancel₀ hp.ne']
  have mem (v : P) (hv : gauge K v = 1) : v ∈ K :=
    h.body.1.isClosed.closure_subset ((gauge_le_one_iff_mem_closure h.body.2.1 hm).mp hv.le)
  refine ⟨w,smul_ne_zero (inv_ne_zero hp.ne') hx,mem w a,mem (-w) b,?_⟩
  intro t ht
  rcases le_total 0 t with k|k
  · rw [abs_of_nonneg k]
    simpa [gauge_smul_of_nonneg k,a] using
      (show gauge K (t • w) ≤ 1 from gauge_le_one_of_mem ht)
  · have hu : (-t) • (-w) ∈ K := by simpa using ht
    rw [abs_of_nonpos k]
    have hf := gauge_le_one_of_mem hu
    rwa [gauge_smul_of_nonneg (neg_nonneg.mpr k),b,smul_eq_mul,mul_one] at hf

lemma rotate (hp : p ≠ 0) : ∃ g : P ≃ₗ[ℝ] P, g e = p := by
  let q : P := !₂[-p 1,p 0]
  let f := eb.constr ℝ ![p,q]
  have hh : IsUnit ((LinearMap.toMatrix eb eb) f).det := by
    rw [Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply,f,Basis.constr_basis]
    simp [eb,OrthonormalBasis.coe_toBasis_repr_apply,q]
    by_contra! hn
    apply hp
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
  refine ⟨LinearEquiv.ofIsUnitDet hh,?_⟩
  rw [LinearEquiv.ofIsUnitDet_apply]
  unfold f e
  rw [Basis.constr_basis]; rfl

lemma pull (h : Minimal K) (g : P ≃ₗ[ℝ] P) (he : g e = p)
    (hd : Diameter K p) : NormedK (g ⁻¹' K) := by
  have hg : Continuous g := g.toContinuousLinearEquiv.continuous
  have hkc : IsCompact (g ⁻¹' K) := by
    rw [show g ⁻¹' K = g.symm '' K from (g.toEquiv.image_symm_eq_preimage K).symm]
    exact h.body.1.image g.symm.toContinuousLinearEquiv.continuous
  refine ⟨⟨⟨hkc,h.body.2.1.linear_preimage g.toLinearMap,?_⟩,?_⟩,
    ⟨by simpa [he] using hd.pos,by simpa [he] using hd.neg,?_⟩⟩
  · rw [mem_interior_iff_mem_nhds]
    exact hg.continuousAt.preimage_mem_nhds (by simpa [mem_interior_iff_mem_nhds] using h.body.2.2)
  · intro H hc hv hs
    have hm := h.minimal (g '' H) (hc.image hg) (hv.linear_image g.toLinearMap) (by
      intro x hx
      rcases hs (g.symm x) (by simpa using hx) with h'|h'
      · exact .inl ⟨_,h',g.apply_symm_apply x⟩
      · exact .inr ⟨_,h',by simp⟩)
    have aux (T : Set P) : volume (g '' T) = ENNReal.ofReal |g.toLinearMap.det| * volume T :=
      Measure.addHaar_image_linearMap volume g.toLinearMap T
    have ha := aux (g ⁻¹' K)
    rw [image_preimage_eq _ g.surjective] at ha
    rw [ha,aux] at hm
    have hn : g.toLinearMap.det ≠ 0 := by rw [←LinearMap.det_toMatrix eb]; exact (g.isUnit_det eb eb).ne_zero
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (abs_pos.mpr hn)).ne'
      ENNReal.ofReal_ne_top).mp hm
  · intro t ht
    exact hd.norm t (by simpa [he] using ht)

lemma horizontal (h : NormedK K) (hp : p ∈ K) (he : p 1 = 0) : |p 0| ≤ 1 := by
  apply h.norm
  rwa [show p 0 • e = p by ext i; fin_cases i <;> simp [he]]

end

section

-- Fold along the normalized diameter and apply the equality classification.
variable {K : Set P} {p q : P}
def half (K : Set P) := K ∩ {p | 0 ≤ p 1}
def folded (K : Set P) := convexHull ℝ (half K ∪ half (-K))

lemma half_conv : Convex ℝ {p : P | 0 ≤ p 1} := by
  intro x hx y hy a b ha hb _
  change 0 ≤ (a • x + b • y) 1
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

lemma half_cap (h : NormedK K) : Cap (half K) :=
  ⟨h.body.2.1.inter half_conv,⟨h.neg,by simp⟩,⟨h.pos,by simp⟩,fun _ hp => hp.2⟩

lemma half_comp (h : NormedK K) : IsCompact (half K) :=
  h.body.1.inter_right (isClosed_le continuous_const (by fun_prop))

lemma half_int (h : NormedK K) : (interior (half K)).Nonempty := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h.body.2.2)
  have hs : ball (0:P) r ∩ {p : P | 0 < p 1} ⊆ half K := fun p hp => ⟨hb hp.1,le_of_lt (show 0 < p 1 from hp.2)⟩
  have ho : IsOpen (ball (0:P) r ∩ {p : P | 0 < p 1}) := isOpen_ball.inter (isOpen_lt (f:=fun _ : P => (0:ℝ)) (g:=fun p => p 1)
    continuous_const (by fun_prop))
  refine ⟨(r/2) • eb 1, interior_maximal hs ho ?_⟩
  constructor
  · rw [mem_ball_zero_iff,norm_smul]
    simp [eb,Real.norm_eq_abs,abs_of_pos hr]
    linarith
  · simp [eb,hr]

lemma fold_comp (h : NormedK K) : IsCompact (folded K) := by
  let U := half K
  let V := half (-K)
  have hu := half_cap h
  have hv := half_cap (symmK h)
  unfold folded
  rw [hu.conv.convexHull_union hv.conv ⟨_,hu.left⟩ ⟨_,hv.left⟩]
  let g := fun x : P × P × ℝ => (AffineMap.lineMap x.1 x.2.1) x.2.2
  have he : convexJoin ℝ U V = g '' (U ×ˢ (V ×ˢ Icc 0 1)) := by
    ext w
    rw [mem_convexJoin]
    constructor
    · rintro ⟨u,hu,v,hv,hw⟩
      rw [segment_eq_image_lineMap] at hw
      obtain ⟨t,ht,rfl⟩ := hw
      exact ⟨(u,v,t),⟨hu,hv,ht⟩,rfl⟩
    · rintro ⟨⟨u,v,t⟩,⟨hu,hv,ht⟩,rfl⟩
      exact ⟨u,hu,v,hv,lineMap_mem_segment ℝ u v ht⟩
  rw [he]
  exact ((half_comp h).prod ((half_comp (symmK h)).prod isCompact_Icc)).image
    (by unfold g; simp only [AffineMap.lineMap_apply_module]; fun_prop)

lemma fold_cap (h : NormedK K) : Cap (folded K) := by
  have a := half_cap h
  refine ⟨convex_convexHull ℝ _,subset_convexHull ℝ _ (.inl a.left),
    subset_convexHull ℝ _ (.inl a.right),?_⟩
  intro p hp
  exact convexHull_min (union_subset inter_subset_right inter_subset_right) half_conv hp

lemma fold_large (h : NormedK K) : area (half K) + area (half (-K)) ≤ area (folded K) := by
  have ha : K = half K ∪ -half (-K) := by
    ext p
    simp [half,or_iff_not_imp_left]
    grind
  have hk := half_comp h
  have hk' := half_comp (symmK h)
  have hn : volume (half K ∩ -half (-K)) = 0 := by
    apply measure_mono_null _ (seg_null (-e) e)
    intro p hp
    have h1 : 0 ≤ p 1 := hp.1.2
    have h2 : 0 ≤ (-p) 1 := (Set.mem_neg.mp hp.2).2
    have he : p 1 = 0 := by simp at h2; linarith
    exact base he (horizontal h hp.1.1 he)
  have eq : area K = area (half K) + area (half (-K)) := by
    calc
      area K = area (half K ∪ -half (-K)) := congrArg area ha
      _ = _ := by rw [add hk hk'.neg hn]; simp [area,measureReal_def,Measure.measure_neg]
  rw [←eq]
  have cv : Covers K (folded K) := by
    intro p hp
    rcases le_total 0 (p 1) with a|a
    · exact .inl (subset_convexHull ℝ _ (.inl ⟨hp,a⟩))
    · exact .inr (subset_convexHull ℝ _ (.inr ⟨by simpa using hp,by simpa using a⟩))
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (fold_comp h).measure_lt_top.ne
    (h.minimal _ (fold_comp h) (fold_cap h).conv cv)) unitA_pos.le

lemma meet (h : NormedK K) (hp : p ∈ K) (hq : q ∈ -K)
    (ap : 0 < p 1) (aq : 0 < q 1) : 0 ≤ z p q := by
  have hs := add_pos ap aq
  let w := (q 1/(p 1+q 1)) • p + (p 1/(p 1+q 1)) • (-q)
  have hw : w ∈ K := h.body.2.1 hp (Set.mem_neg.mp hq) (div_pos aq hs).le (div_pos ap hs).le
    (by field_simp; ring)
  have hu : w 1 = 0 := by simp [w]; field_simp; ring
  have hl := (abs_le.mp (horizontal h hw hu)).1
  simp only [w,PiLp.smul_apply,PiLp.add_apply,PiLp.neg_apply,smul_eq_mul] at hl
  field_simp at hl
  unfold z d
  linarith

structure Exceptional (K : Set P) (p q : P) : Prop where
  ap : 0 < p 1
  aq : 0 < q 1
  eq : z p q = 0
  upper : half K = poly [p]
  lower : half (-K) = poly [q]

lemma exceptional (h : NormedK K) :
    (∃ p q, Exceptional K p q) ∨ (∃ p q, Exceptional (-K) p q) := by
  classical
  let f := fun p => decide (p ∈ K)
  have hm (p) (hp : p ∈ extremePoints ℝ (folded K)) : p ∈ half K ∨ p ∈ half (-K) :=
    extremePoints_convexHull_subset (𝕜:=ℝ) (A:=half K ∪ half (-K)) hp
  have hc (p) (hp : p ∈ vertex (folded K)) :
      (f p = true → p ∈ half K) ∧ (f p = false → p ∈ half (-K)) := by
    simp only [f,decide_eq_true_eq,decide_eq_false_iff_not]
    exact ⟨fun he => ⟨he,hp.2.le⟩,fun he => (hm p hp.1).resolve_left (fun hx => he hx.1)⟩
  have ht : Tight (folded K) (half K) (half (-K)) f := by
    refine ⟨⟨fold_cap h,half_cap h,half_cap (symmK h),fold_comp h,half_comp h,
      half_comp (symmK h),?_,hc,?_⟩,fold_large h,half_int h,half_int (symmK h)⟩
    · intro w hw he
      rcases hm w hw with a|a
      · exact horizontal h a.1 he
      · exact horizontal (symmK h) a.1 he
    · intro x y hx hy _ hn
      cases he : f x with
      | true =>
        exact meet h ((hc x hx).1 he).1 ((hc y hy).2 (by grind)).1 hx.2 hy.2
      | false =>
        exact meet (symmK h) ((hc x hx).2 he).1
          (by rw [neg_neg]; exact ((hc y hy).1 (by grind)).1) hx.2 hy.2
  obtain ⟨p,q,a,b,t,v|v⟩ := classify ht
  · exact .inl ⟨p,q,a,b,t,v.1,v.2⟩
  · exact .inr ⟨p,q,a,b,t,v.1,by rw [neg_neg]; exact v.2⟩

end

section

-- One endpoint must be exposed. A second diameter has neither endpoint extreme.
variable {K : Set P} {p q w : P}

def cut (t : ℝ) (u : P) := u 0 + t*u 1
lemma cut_combo (a b t : ℝ) (u v : P) :
    cut t (a • u + b • v) = a * cut t u + b * cut t v := by simp [cut]; ring

lemma triangle_cut (r : ℝ) (h : |cut r p| ≤ 1) (hw : w ∈ poly [p]) : |cut r w| ≤ 1 := by
  have cv : Convex ℝ {u : P | |cut r u| ≤ 1} := by
    intro x hx y hy a b ha hb hab
    change |cut r _| ≤ 1
    rw [cut_combo]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    change |cut r x| ≤ 1 at hx
    change |cut r y| ≤ 1 at hy
    nlinarith
  apply convexHull_min _ cv hw
  rintro x (hx|rfl|rfl)
  · simp at hx
    exact hx.symm ▸ h
  · simp [cut]
  · simp [cut]

lemma directions (h : Exceptional K p q) :
    ∃ r s : ℝ, s < r ∧ cut r p = 1 ∧ cut s q = -1 := by
  have a := h.ap
  have b := h.aq
  have hz := h.eq
  unfold z d at hz
  refine ⟨(1-p 0)/p 1,(-1-q 0)/q 1,?_,?_,?_⟩
  · rw [div_lt_div_iff₀ b a]
    linarith
  · unfold cut; field_simp; ring
  · unfold cut; field_simp; ring

lemma exposed (h : Exceptional K p q) : e ∈ extremePoints ℝ K := by
  obtain ⟨r,s,hr,he,hf⟩ := directions h
  let t := (s+r)/2
  have lt : t < r := by unfold t; linarith
  have gt : s < t := by unfold t; linarith
  have bound (u : P) (hu : u ∈ K) : cut t u ≤ 1 ∧ (cut t u = 1 → u = e) := by
    have hx : cut t u ≤ 1 ∧ (cut t u = 1 → u 1 = 0) := by
      rcases le_total 0 (u 1) with h0|h0
      · have hb := (abs_le.mp (triangle_cut r (p:=p) (by simp [he]) (w:=u)
          (by rw [←h.upper]; exact ⟨hu,h0⟩))).2
        unfold cut at *
        constructor
        · nlinarith
        · intro ha
          by_contra hn
          nlinarith [mul_pos (sub_pos.mpr lt) (lt_of_le_of_ne h0 (Ne.symm hn))]
      · have hb := (abs_le.mp (triangle_cut s (p:=q) (by simp [hf]) (w:=-u)
          (by rw [←h.lower]; exact ⟨by simpa using hu,by simpa using h0⟩))).1
        simp only [cut,PiLp.neg_apply] at hb ⊢
        constructor
        · nlinarith
        · intro ha
          by_contra hn
          nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr gt) (lt_of_le_of_ne h0 hn)]
    refine ⟨hx.1,fun ht => ?_⟩
    have h0 := hx.2 ht
    simp [cut,h0] at ht
    ext i; fin_cases i <;> simp [h0,ht]
  have hu : e ∈ half K := by rw [h.upper]; exact subset_convexHull ℝ _ (by simp [pts])
  refine ⟨hu.1,?_⟩
  rintro u hu v hv ⟨a,b,ha,hb,hab,heq⟩
  have hs := cut_combo a b t u v
  rw [heq,show cut t e = 1 by simp [cut]] at hs
  apply (bound _ hu).2
  by_contra hn
  nlinarith [mul_lt_mul_of_pos_left ((bound _ hu).1.lt_of_ne hn) ha,
    mul_le_mul_of_nonneg_left (bound _ hv).1 hb.le]

lemma second (h : Exceptional K p q) :
    ∃ w : P, w ≠ 0 ∧ Diameter K w ∧ w ∉ extremePoints ℝ K ∧ w ∉ extremePoints ℝ (-K) := by
  have a := h.ap
  have b := h.aq
  have hpq := add_pos a b
  let α := p 1/(p 1+q 1)
  let β := q 1/(p 1+q 1)
  have ha : 0 < α := div_pos a hpq
  have hb : 0 < β := div_pos b hpq
  have hab : α + β = 1 := by unfold α β; field_simp
  let w := α • e + β • p
  have hw : w = β • (-e) + α • q := by
    have hz := h.eq
    unfold z d at hz
    ext i; fin_cases i <;> simp [w,α,β] <;> field_simp; linarith
  have hw1 : 0 < w 1 := by simpa [w] using mul_pos hb a
  have he : e ∈ half K := by rw [h.upper]; exact subset_convexHull ℝ _ (by simp [pts])
  have hp : p ∈ half K := by rw [h.upper]; exact subset_convexHull ℝ _ (by simp [pts])
  have he' : -e ∈ half (-K) := by rw [h.lower]; exact subset_convexHull ℝ _ (by simp [pts])
  have hq : q ∈ half (-K) := by rw [h.lower]; exact subset_convexHull ℝ _ (by simp [pts])
  have hA : w ∈ half K := by
    have hc : Convex ℝ (half K) := by rw [h.upper]; exact convex_convexHull ℝ _
    exact hc he hp ha.le hb.le hab
  have hB : w ∈ half (-K) := by
    have hc : Convex ℝ (half (-K)) := by rw [h.lower]; exact convex_convexHull ℝ _
    rw [hw]
    exact hc he' hq hb.le ha.le (by linarith)
  refine ⟨w,by intro hn; simp [hn] at hw1,⟨hA.1,hB.1,?_⟩,?_,?_⟩
  · obtain ⟨r,s,_,hr,hs⟩ := directions h
    intro t ht
    have sm (r t : ℝ) : cut r (t • w) = t * cut r w := by simp [cut]; ring
    rcases le_total 0 t with k|k
    · have ht' : t • w ∈ half K := ⟨ht,by simpa using mul_nonneg k hw1.le⟩
      rw [h.upper] at ht'
      have hx := triangle_cut r (by simp [hr]) ht'
      have hu : cut r w = 1 := by
        change cut r (α • e + β • p) = _
        rw [cut_combo,hr,show cut r e = 1 by simp [cut]]
        linarith
      simpa [sm,hu] using hx
    · have ht' : (-t) • w ∈ half (-K) :=
        ⟨by simpa using ht,by simpa using mul_nonneg (neg_nonneg.mpr k) hw1.le⟩
      rw [h.lower] at ht'
      have hx := triangle_cut s (by simp [hs]) ht'
      have hu : cut s w = -1 := by
        rw [hw,cut_combo,hs,show cut s (-e) = -1 by simp [cut]]
        linarith
      rw [sm,hu] at hx
      simpa using hx
  · intro hx
    have eq := hx.2 he.1 hp.1 ⟨α,β,ha,hb,hab,rfl⟩
    rw [←eq,e1] at hw1
    exact lt_irrefl _ hw1
  · intro hx
    have eq := hx.2 he'.1 hq.1 ⟨β,α,hb,ha,by linarith,hw.symm⟩
    simp [←eq] at hw1

end

section

-- Normalize again to rule out the equality case.
variable {K : Set P} {p q w : P}

lemma carry (g : P ≃ₗ[ℝ] P) (he : g e = w)
    (h : e ∈ extremePoints ℝ (g ⁻¹' K)) : w ∈ extremePoints ℝ K := by
  subst w
  refine ⟨h.1,?_⟩
  rintro u hu v hv ⟨a,b,ha,hb,hab,he⟩
  have ht : g.symm u = e := by
    apply h.2 (x₂:=g.symm v) (by simpa using hu) (by simpa using hv)
    exact ⟨a,b,ha,hb,hab,by apply g.injective; simpa using he⟩
  rw [←ht,g.apply_symm_apply]

lemma contradiction (h : Minimal K) (hx : Exceptional K p q) : False := by
  obtain ⟨w,hw,hd,ha,hb⟩ := second hx
  obtain ⟨g,he⟩ := rotate hw
  rcases exceptional (pull h g he hd) with ⟨u,v,hu⟩|⟨u,v,hu⟩
  · exact ha (carry g he (exposed hu))
  · apply hb
    apply carry g he
    rw [show g ⁻¹' (-K) = -(g ⁻¹' K) by ext; simp]
    exact exposed hu

lemma impossible (h : Minimal K) : False := by
  obtain ⟨w,hw,hd⟩ := first h
  obtain ⟨g,he⟩ := rotate hw
  have hk := pull h g he hd
  rcases exceptional hk with ⟨p,q,hp⟩|⟨p,q,hp⟩
  · exact contradiction hk.toMinimal hp
  · exact contradiction (symmMinimal hk.toMinimal) hp

end

end Fold
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130866.main) := by
  intro pos
  obtain ⟨K,hk,hmin⟩ := pos 2 le_rfl
  apply Fold.impossible (K := K)
  refine ⟨hk, ?_⟩
  intro H hc hv hcover
  by_contra! ha
  obtain ⟨L,hl,hlt⟩ := Fold.decrease hk hc hv hcover ha
  exact hlt.not_ge (hmin L hl)
