import OMAStatements.S_mo_488719
import Mathlib

/-!
The witness is the algebra of ordered paths on three vertices, with a product of
nonempty paths given by concatenation when the arrow indices remain increasing.
Appending one arrow is a split square-zero extension with projective kernel.
It adds one column of the Cartan matrix to another. The resulting matrix has
a negative value on an integer vector, which precludes congruence to the identity.
-/

namespace OMA.Aux_mo_488719

open CategoryTheory OMA.S_mo_488719
open scoped Matrix

noncomputable section

/-- Over a split quotient with projective kernel, a free module over the quotient has
projective dimension at most one over the original ring. -/
private theorem freeRestrictLE {A B : Type} [Ring A] [Ring B] (q : A →+* B)
    (hq : Function.Surjective q) [Module.Projective A (RingHom.ker q)] (ι : Type) :
    HasProjectiveDimensionLE ((ModuleCat.restrictScalars q).obj (ModuleCat.of B (ι →₀ B))) 1 := by
  classical
  let : Module A B := Module.compHom B q
  let g : (ι →₀ A) →ₗ[A] (ι →₀ B) := Finsupp.mapRange.linearMap
    { toFun := q, map_add' := map_add q, map_smul' := fun a x => map_mul q a x }
  let f : (ι →₀ RingHom.ker q) →ₗ[A] (ι →₀ A) := Finsupp.mapRange.linearMap
    (RingHom.ker q).subtype
  have hg (x : ι →₀ A) (i : ι) : g x i = q (x i) := rfl
  have hf (x : ι →₀ RingHom.ker q) (i : ι) : f x i = x i := rfl
  let S := ModuleCat.shortComplexOfCompEqZero f g (by
    apply LinearMap.ext
    intro x
    ext i
    exact (hg (f x) i).trans (congrArg q (hf x i)) |>.trans (x i).property)
  have hs : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (show Function.Exact f g from fun x => by
      constructor
      · intro hx
        refine ⟨Finsupp.onFinset x.support (fun i => ⟨x i, ?_⟩) ?_, ?_⟩
        · exact (hg x i).symm.trans (DFunLike.congr_fun hx i)
        · intro i hi
          exact Finsupp.mem_support_iff.mpr (fun h => hi (Subtype.ext h))
        · ext i
          rw [hf, Finsupp.onFinset_apply]
      · rintro ⟨y, rfl⟩
        ext i
        exact (hg _ _).trans (y i).property)
    (show Function.Injective f from fun x y h => by
      ext i
      exact congrFun (congrArg DFunLike.coe h) i)
    (show Function.Surjective g from Finsupp.mapRange_surjective _ (map_zero q) hq)
  have h₁ : Projective S.X₁ := by
    change Projective (ModuleCat.of A (ι →₀ RingHom.ker q))
    have : Module.Projective A (ι →₀ RingHom.ker q) := Module.Projective.of_equiv (finsuppLequivDFinsupp A :
      (ι →₀ RingHom.ker q) ≃ₗ[A] (Π₀ _ : ι, RingHom.ker q)).symm
    exact (ModuleCat.of A (ι →₀ RingHom.ker q)).projective_of_categoryTheory_projective
  have h₂ : Projective S.X₂ := by
    change Projective (ModuleCat.of A (ι →₀ A))
    exact ModuleCat.projective_of_categoryTheory_projective _
  exact (hs.hasProjectiveDimensionLT_X₃_iff 0 h₂).mpr inferInstance

private theorem restrictShortExact {A B : Type} [Ring A] [Ring B] (q : A →+* B)
    (S : ShortComplex (ModuleCat B)) (hS : S.ShortExact) :
    (S.map (ModuleCat.restrictScalars q)).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  · exact (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  · exact (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g

private theorem restrictLE {A B : Type} [Ring A] [Ring B] (q : A →+* B)
    (hq : Function.Surjective q) [Module.Projective A (RingHom.ker q)]
    (n : ℕ) (M : ModuleCat.{0} B) (hM : HasProjectiveDimensionLE M n) :
    HasProjectiveDimensionLE ((ModuleCat.restrictScalars q).obj M) (n + 1) := by
  let F := ModuleCat.restrictScalars q
  induction n generalizing M with
  | zero =>
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr hM
    have : Module.Projective B M := M.projective_of_module_projective
    obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective B M)
    let T := ModuleCat.of B (M →₀ B)
    have hret : Retract (F.obj M) (F.obj T) := by
      refine ⟨F.map (ModuleCat.ofHom s), F.map (ModuleCat.ofHom (Finsupp.linearCombination B id)), ?_⟩
      rw [← F.map_comp, ← F.map_id]
      congr 1
      ext m
      exact hs m
    have : HasProjectiveDimensionLT (F.obj T) 2 := freeRestrictLE q hq (M : Type)
    exact hret.hasProjectiveDimensionLT 2
  | succ n ih =>
    let S := M.projectiveShortComplex
    have hS : S.ShortExact := M.shortExact_projectiveShortComplex
    have h₂ : Projective S.X₂ := inferInstanceAs (Projective M.projectiveShortComplex.X₂)
    have h₁ : HasProjectiveDimensionLE S.X₁ n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n h₂).mp hM
    have h := (restrictShortExact q S hS).hasProjectiveDimensionLT_X₃ (n + 2)
      (ih S.X₁ h₁)
    apply h
    have : Projective S.X₂ := h₂
    have : HasProjectiveDimensionLT ((S.map F).X₂) (n + 2) :=
      ih S.X₂ (hasProjectiveDimensionLT_of_ge S.X₂ 1 (n + 1) (by omega))
    exact hasProjectiveDimensionLT_of_ge ((S.map F).X₂) (n + 2) _ (by omega)

private theorem annihilatedLE {A B : Type} [Ring A] [Ring B] (q : A →+* B) (p : B →+* A)
    (hqp : Function.RightInverse p q) (n : ℕ) (N : ModuleCat.{0} A)
    (hN : ∀ a : A, q a = 0 → ∀ x : N, a • x = 0)
    (h : ∀ X : ModuleCat.{0} B,
      HasProjectiveDimensionLE ((ModuleCat.restrictScalars q).obj X) n) :
    HasProjectiveDimensionLE N n := by
  let X := @ModuleCat.of B _ N _ (Module.compHom N p)
  let X' := (ModuleCat.restrictScalars q).obj X
  let e : N ≃ₗ[A] X' :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change a • x = p (q a) • x
        have hdiff := hN (a - p (q a)) (by simp [hqp (q a)]) x
        simpa only [sub_smul, sub_eq_zero] using hdiff }
  have : HasProjectiveDimensionLE X' n := h X
  exact hasProjectiveDimensionLT_of_iso e.symm.toModuleIso (n + 1)

/-- The kernel times a module and the quotient by that submodule are both modules over
the smaller ring. The bound for inflated modules therefore bounds all modules. -/
private theorem squareZeroLE {A B : Type} [Ring A] [Ring B] (q : A →+* B) (p : B →+* A)
    (hqp : Function.RightInverse p q) [Module.Projective A (RingHom.ker q)]
    (hzero : ∀ a b : A, q a = 0 → q b = 0 → a * b = 0)
    (n : ℕ) (hB : ∀ X : ModuleCat.{0} B, HasProjectiveDimensionLE X n)
    (M : ModuleCat.{0} A) : HasProjectiveDimensionLE M (n + 1) := by
  let J : Submodule A M := Submodule.span A {y | ∃ a : A, q a = 0 ∧ ∃ x : M, a • x = y}
  let S := ModuleCat.shortComplexOfCompEqZero J.subtype J.mkQ (by ext; simp)
  have hs : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (LinearMap.exact_subtype_mkQ J) J.injective_subtype J.mkQ_surjective
  have hzJ' (x : M) (hx : x ∈ J) : ∀ a : A, q a = 0 → a • x = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro a ha
      obtain ⟨b, hb, m, rfl⟩ := hy
      rw [← mul_smul, hzero a b ha hb, zero_smul]
    | zero => simp
    | add y z hy hz iy iz =>
      intro a ha
      rw [smul_add, iy a ha, iz a ha, add_zero]
    | smul b y hy iy =>
      intro a ha
      rw [← mul_smul]
      exact iy _ (by simp [ha])
  have hzJ (a : A) (ha : q a = 0) (x : J) : a • x = 0 :=
    Subtype.ext (hzJ' x x.property a ha)
  have hzQ (a : A) (ha : q a = 0) (x : M ⧸ J) : a • x = 0 := by
    obtain ⟨m, rfl⟩ := J.mkQ_surjective x
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero J).mpr (Submodule.subset_span ⟨a, ha, m, rfl⟩)
  have hr (X : ModuleCat.{0} B) := restrictLE q hqp.surjective n X (hB X)
  exact hs.hasProjectiveDimensionLT_X₂ (n + 2)
    (annihilatedLE q p hqp (n + 1) S.X₁ hzJ hr)
    (annihilatedLE q p hqp (n + 1) S.X₃ hzQ hr)

private theorem semisimpleLE {R : Type} [Ring R] [IsSemisimpleRing R] (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M 0 := by
  apply (projective_iff_hasProjectiveDimensionLE_zero M).mp
  have : Module.Projective R M := Module.Projective.of_lifting_property''
    fun f hf => IsSemisimpleModule.lifting_property f hf LinearMap.id
  exact M.projective_of_categoryTheory_projective

private def form : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 3; 2, 3, 4; 3, 4, 4]

private theorem not_standard : ¬ ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.transpose * form * P = 1 := by
  rintro ⟨P, hP⟩
  have hdet : (P.transpose * form * P).det = 1 := by rw [hP, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hp : IsUnit (P.det * (form.det * P.det)) := by rw [← mul_assoc, hdet]; exact isUnit_one
  have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_of_mul_isUnit_left hp)
  obtain ⟨U, rfl⟩ := hu
  let x : Fin 3 → ℤ := ![2, -1, 0]
  let y := (↑U⁻¹ : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ x
  have hxy : (↑U : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ y = x := by
    simp [y, Matrix.mulVec_mulVec, Matrix.one_mulVec]
  have hneg : x ⬝ᵥ (form *ᵥ x) = -1 := by decide
  have hn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have heq : y ⬝ᵥ y = x ⬝ᵥ (form *ᵥ x) := by
    calc
      y ⬝ᵥ y = y ⬝ᵥ (((↑U : Matrix (Fin 3) (Fin 3) ℤ).transpose * form * ↑U) *ᵥ y) := by
        rw [hP, Matrix.one_mulVec]
      _ = x ⬝ᵥ (form *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, hxy, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, hxy]
  omega

variable {k R : Type} [Field k] [Ring R] [Algebra k R]

private def leftPart (e : R) : Submodule R R :=
  LinearMap.ker (LinearMap.mulRight R e - LinearMap.id)

private theorem mem_leftPart (e x : R) : x ∈ leftPart e ↔ x * e = x := by
  simp [leftPart, sub_eq_zero]

/-- When an arrow from vertex `s` to vertex `t` is appended to the order, its new
paths are the old paths ending at `s` followed by that arrow. The right action
on these paths is through the augmentation at `t`. -/
private def ArrowPart (e : R) (_φ : R →ₐ[k] k) : Type := leftPart e

private def arrowVal {e : R} {φ : R →ₐ[k] k} (x : ArrowPart e φ) : R :=
  (x : leftPart e).val

private theorem arrow_ext {e : R} {φ : R →ₐ[k] k} {x y : ArrowPart e φ}
    (h : arrowVal x = arrowVal y) : x = y := Subtype.ext h

private instance (e : R) (φ : R →ₐ[k] k) : AddCommGroup (ArrowPart e φ) :=
  inferInstanceAs (AddCommGroup (leftPart e))

private instance (e : R) (φ : R →ₐ[k] k) : Module R (ArrowPart e φ) :=
  inferInstanceAs (Module R (leftPart e))

private instance (e : R) (φ : R →ₐ[k] k) : Module k (ArrowPart e φ) :=
  inferInstanceAs (Module k ((leftPart e).restrictScalars k))

private instance (e : R) (φ : R →ₐ[k] k) : IsScalarTower k R (ArrowPart e φ) :=
  inferInstanceAs (IsScalarTower k R (leftPart e))

private instance (e : R) (φ : R →ₐ[k] k) [FiniteDimensional k R] :
    FiniteDimensional k (ArrowPart e φ) :=
  inferInstanceAs (FiniteDimensional k ((leftPart e).restrictScalars k))

private def augOp (φ : R →ₐ[k] k) : Rᵐᵒᵖ →+* k :=
  { toFun := fun x => φ x.unop
    map_zero' := φ.map_zero
    map_one' := φ.map_one
    map_add' := fun x y => φ.map_add x.unop y.unop
    map_mul' := fun x y => by
      change φ (y.unop * x.unop) = φ x.unop * φ y.unop
      rw [map_mul, mul_comm] }

private instance rightAction (e : R) (φ : R →ₐ[k] k) : Module Rᵐᵒᵖ (ArrowPart e φ) :=
  Module.compHom (ArrowPart e φ) (augOp φ)

private theorem op_smul_arrow (e : R) (φ : R →ₐ[k] k) (r : R) (x : ArrowPart e φ) :
    MulOpposite.op r • x = φ r • x := rfl

private instance (e : R) (φ : R →ₐ[k] k) : SMulCommClass R Rᵐᵒᵖ (ArrowPart e φ) where
  smul_comm r b x := by
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    simp only [op_smul_arrow]
    apply arrow_ext
    change r * (φ b • arrowVal x) = φ b • (r * arrowVal x)
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc]

private instance (e : R) (φ : R →ₐ[k] k) : IsScalarTower k Rᵐᵒᵖ (ArrowPart e φ) where
  smul_assoc a b x := by
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective b
    change MulOpposite.op (a • b) • x = a • (MulOpposite.op b • x)
    rw [op_smul_arrow, op_smul_arrow, map_smul, smul_assoc]

private abbrev New (e : R) (φ : R →ₐ[k] k) := TrivSqZeroExt R (ArrowPart e φ)

private def eraseHom (e : R) (φ : R →ₐ[k] k) : New e φ →ₐ[k] R :=
  TrivSqZeroExt.fstHom k R (ArrowPart e φ)

private def keepHom (e : R) (φ : R →ₐ[k] k) : R →ₐ[k] New e φ :=
  TrivSqZeroExt.inlAlgHom k R (ArrowPart e φ)

private theorem kernel_mul (e : R) (φ : R →ₐ[k] k) (a b : New e φ)
    (ha : eraseHom e φ a = 0) (hb : eraseHom e φ b = 0) : a * b = 0 := by
  change a.fst = 0 at ha
  change b.fst = 0 at hb
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha, hb]

private theorem kernel_projective (e : R) (φ : R →ₐ[k] k)
    (he : IsIdempotentElem e) (hφ : φ e = 0) :
    Module.Projective (New e φ) (RingHom.ker (eraseHom e φ)) := by
  let A := New e φ
  let J := RingHom.ker (eraseHom e φ)
  let i : J →ₗ[A] A :=
    { toFun := fun x => TrivSqZeroExt.inl (arrowVal x.val.snd)
      map_add' := by
        intro x y
        change TrivSqZeroExt.inl (arrowVal x.val.snd + arrowVal y.val.snd) = _
        exact TrivSqZeroExt.inl_add _ _ _
      map_smul' := by
        intro a x
        have hx : x.val.fst = 0 := x.property
        apply TrivSqZeroExt.ext
        · change arrowVal (a * x.val).snd = a.fst * arrowVal x.val.snd
          rw [TrivSqZeroExt.snd_mul, hx]
          simp
          rfl
        · change (0 : ArrowPart e φ) = a.fst • 0 + MulOpposite.op (arrowVal x.val.snd) • a.snd
          have hy := (mem_leftPart e _).mp (x.val.snd : leftPart e).property
          have h : φ (arrowVal x.val.snd) = 0 := by
            change arrowVal x.val.snd * e = arrowVal x.val.snd at hy
            have := congrArg φ hy
            simpa [map_mul, hφ] using this.symm
          simp [op_smul_arrow, h] }
  let s : A →ₗ[A] J :=
    { toFun := fun a => ⟨TrivSqZeroExt.inr (show ArrowPart e φ from
        ⟨a.fst * e, (mem_leftPart e _).mpr (by rw [mul_assoc, he.eq])⟩), rfl⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        apply TrivSqZeroExt.ext
        · change (0 : R) = 0 + 0
          simp only [add_zero]
        · apply arrow_ext
          change (a.fst + b.fst) * e = a.fst * e + b.fst * e
          exact add_mul _ _ _
      map_smul' := by
        intro a b
        apply Subtype.ext
        apply TrivSqZeroExt.ext
        · change 0 = a.fst * 0
          rw [mul_zero]
        · change _ = a.fst • _ + MulOpposite.op (0 : R) • a.snd
          rw [op_smul_arrow, map_zero, zero_smul, add_zero]
          exact arrow_ext (mul_assoc _ _ _) }
  apply Module.Projective.of_split i s
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply TrivSqZeroExt.ext
  · exact (show x.val.fst = 0 from x.property).symm
  · exact arrow_ext ((mem_leftPart e _).mp (x.val.snd : leftPart e).property)

private abbrev Corner {A : Type} [Ring A] [Algebra k A] (a b : A) : Submodule k A :=
  LinearMap.range ((LinearMap.mulLeft k a).comp (LinearMap.mulRight k b))

private theorem mem_corner {A : Type} [Ring A] [Algebra k A] {a b : A}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) (x : A) :
    x ∈ Corner (k := k) a b ↔ a * x * b = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change a * (a * (y * b)) * b = a * (y * b)
    rw [← mul_assoc a a, ha.eq, mul_assoc a (y * b), mul_assoc y b, hb.eq]
  · intro h
    exact ⟨x, (mul_assoc a x b).symm.trans h⟩

private def extra (e : Fin 3 → R) (s t i j : Fin 3) : Submodule k R :=
  if j = t then Corner (e i) (e s) else ⊥

private theorem new_corner_mem (e : Fin 3 → R) (he : CompleteOrthogonalIdempotents e)
    (φ : R →ₐ[k] k) (s t i j : Fin 3) (hφ : ∀ j, φ (e j) = if j = t then 1 else 0)
    (x : New (e s) φ) :
    x ∈ Corner (k := k) (keepHom (e s) φ (e i)) (keepHom (e s) φ (e j)) ↔
      x.fst ∈ Corner (k := k) (e i) (e j) ∧ arrowVal x.snd ∈ extra (k := k) e s t i j := by
  have hkeep (l : Fin 3) : IsIdempotentElem (keepHom (e s) φ (e l)) :=
    (he.idem l).map (keepHom (e s) φ)
  rw [mem_corner (hkeep i) (hkeep j), mem_corner (he.idem i) (he.idem j)]
  have hf : ((keepHom (e s) φ (e i) * x) * keepHom (e s) φ (e j)).fst = e i * x.fst * e j := rfl
  have hs : ((keepHom (e s) φ (e i) * x) * keepHom (e s) φ (e j)).snd =
      φ (e j) • (e i • x.snd) := by
    simp [keepHom, TrivSqZeroExt.snd_mul, op_smul_arrow]
  have hfix : arrowVal x.snd * e s = arrowVal x.snd :=
    (mem_leftPart _ _).mp (x.snd : leftPart (e s)).property
  constructor
  · intro hx
    refine ⟨hf.symm.trans (congrArg TrivSqZeroExt.fst hx), ?_⟩
    have h := congrArg TrivSqZeroExt.snd hx
    rw [hs, hφ] at h
    by_cases hj : j = t
    · simp only [hj, if_pos, one_smul] at h
      rw [extra, if_pos hj, mem_corner (he.idem i) (he.idem s), mul_assoc, hfix]
      exact congrArg arrowVal h
    · simp only [if_neg hj, zero_smul] at h
      rw [extra, if_neg hj, Submodule.mem_bot]
      exact congrArg arrowVal h.symm
  · rintro ⟨hx, hy⟩
    apply TrivSqZeroExt.ext (hf.trans hx)
    rw [hs, hφ]
    by_cases hj : j = t
    · rw [if_pos hj, one_smul]
      rw [extra, if_pos hj, mem_corner (he.idem i) (he.idem s), mul_assoc, hfix] at hy
      exact arrow_ext hy
    · rw [if_neg hj, zero_smul]
      rw [extra, if_neg hj, Submodule.mem_bot] at hy
      exact arrow_ext hy.symm

private theorem extra_fixed (e : Fin 3 → R) (he : CompleteOrthogonalIdempotents e)
    (s t i j : Fin 3) (v : extra (k := k) e s t i j) : (v : R) * e s = v := by
  obtain ⟨v, hv⟩ := v
  by_cases hj : j = t
  · rw [extra, if_pos hj, mem_corner (he.idem i) (he.idem s)] at hv
    change v * e s = v
    rw [← hv, mul_assoc (e i * v) (e s) (e s), (he.idem s).eq]
  · rw [extra, if_neg hj, Submodule.mem_bot] at hv
    change v * e s = v
    rw [hv, zero_mul]

private def newCornerEquiv (e : Fin 3 → R) (he : CompleteOrthogonalIdempotents e)
    (φ : R →ₐ[k] k) (s t i j : Fin 3) (hφ : ∀ j, φ (e j) = if j = t then 1 else 0) :
    Corner (k := k) (keepHom (e s) φ (e i)) (keepHom (e s) φ (e j)) ≃ₗ[k]
    Corner (k := k) (e i) (e j) × extra (k := k) e s t i j where
  toFun x :=
    let h := (new_corner_mem e he φ s t i j hφ x.val).mp x.property
    (⟨x.val.fst, h.1⟩, ⟨arrowVal x.val.snd, h.2⟩)
  invFun x := by
    let u : ArrowPart (e s) φ := (⟨x.2.val, (mem_leftPart _ _).mpr
      (extra_fixed e he s t i j x.2)⟩ : leftPart (e s))
    let m : New (e s) φ := (x.1.val, u)
    exact ⟨m, (new_corner_mem e he φ s t i j hφ m).mpr ⟨x.1.property, x.2.property⟩⟩
  left_inv x := Subtype.ext (TrivSqZeroExt.ext rfl (arrow_ext rfl))
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_smul' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private def newProdEquiv (e : R) (φ : R →ₐ[k] k) :
    New e φ ≃ₗ[k] R × ArrowPart e φ where
  toFun x := (x.fst, x.snd)
  invFun x := x
  left_inv x := Prod.eta x
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem idem_zero_of_erase_zero (e : R) (φ : R →ₐ[k] k) (x : New e φ)
    (hx : IsIdempotentElem x) (hz : eraseHom e φ x = 0) : x = 0 :=
  hx.eq.symm.trans (kernel_mul e φ x x hz hz)

private def Realized (C : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (_ : FiniteDimensional ℂ A)
    (e : Fin 3 → A) (aug : Fin 3 → A →ₐ[ℂ] ℂ),
    HasFiniteGlobalDimension A ∧ IsBasicPrimitiveFamily e ∧
    (∀ i j, aug i (e j) = if j = i then 1 else 0) ∧ cartanMatrix ℂ e = C

private theorem basic_of_aug {A : Type} [Ring A] [Algebra ℂ A] (e : Fin 3 → A)
    (aug : Fin 3 → A →ₐ[ℂ] ℂ) (haug : ∀ i j, aug i (e j) = if j = i then 1 else 0)
    (he : CompleteOrthogonalIdempotents e)
    (hidem : ∀ i f, IsIdempotentElem f → f * e i = f → e i * f = f → f = 0 ∨ f = e i) :
    IsBasicPrimitiveFamily e := by
  refine ⟨he, fun i => ⟨?_, hidem i⟩, ?_⟩
  · intro h
    have hh := haug i i
    simp [h] at hh
  · rintro i j hij ⟨x, y, hx, _, hxy, _⟩
    have h := congrArg (aug i) hx
    have hx0 : aug i x = 0 := by simpa [map_mul, haug, Ne.symm hij] using h.symm
    have h := congrArg (aug i) hxy
    simp [map_mul, haug, hx0] at h

private def extendMatrix (C : Matrix (Fin 3) (Fin 3) ℤ) (s t : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℤ := fun i j => C i j + if j = t then C i s else 0

private theorem addArrow {C : Matrix (Fin 3) (Fin 3) ℤ} (hC : Realized C)
    (s t : Fin 3) (hst : s ≠ t) : Realized (extendMatrix C s t) := by
  obtain ⟨R, _, _, _, e, aug, hglob, hb, ha, hc⟩ := hC
  let A := New (e s) (aug t)
  let f := keepHom (e s) (aug t)
  let q := eraseHom (e s) (aug t)
  let e' : Fin 3 → A := f ∘ e
  let aug' : Fin 3 → A →ₐ[ℂ] ℂ := fun i => (aug i).comp q
  have haug : ∀ i j, aug' i (e' j) = if j = i then 1 else 0 := ha
  have he : CompleteOrthogonalIdempotents e := hb.1
  have he' : CompleteOrthogonalIdempotents e' := by
    refine ⟨⟨fun i => (he.idem i).map f, fun i j hij => ?_⟩, ?_⟩
    · change f (e i) * f (e j) = 0
      rw [← map_mul, he.ortho hij, map_zero]
    · change (∑ i, f (e i)) = 1
      rw [← map_sum, he.complete, map_one]
  have : FiniteDimensional ℂ A := Module.Finite.of_surjective
    (newProdEquiv (e s) (aug t)).symm.toLinearMap (newProdEquiv (e s) (aug t)).symm.surjective
  refine ⟨A, inferInstance, inferInstance, inferInstance, e', aug', ?_, ?_, haug, ?_⟩
  · obtain ⟨n, hn⟩ := hglob
    have : Module.Projective A (RingHom.ker q.toRingHom) :=
      kernel_projective (e s) (aug t) (he.idem s) (by rw [ha, if_neg hst])
    exact ⟨n + 1, squareZeroLE q.toRingHom f.toRingHom (fun _ => rfl)
      (kernel_mul (e s) (aug t)) n hn⟩
  · apply basic_of_aug e' aug' haug he'
    intro i x hx hxe hex
    have hqx : IsIdempotentElem (q x) := hx.map q
    have hqxe : q x * e i = q x := by
      change q x * q (e' i) = q x
      rw [← map_mul, hxe]
    have hqex : e i * q x = q x := by
      change q (e' i) * q x = q x
      rw [← map_mul, hex]
    rcases (hb.2.1 i).2 (q x) hqx hqxe hqex with hn | hn
    · exact Or.inl (idem_zero_of_erase_zero _ _ x hx hn)
    · apply Or.inr
      have hz : q (e' i - x) = 0 := by rw [map_sub, hn]; exact sub_self _
      have hid : IsIdempotentElem (e' i - x) := by
        change (e' i - x) * (e' i - x) = e' i - x
        simp only [sub_mul, mul_sub, (he'.idem i).eq, hx.eq, hxe, hex, sub_self, sub_zero]
      exact (sub_eq_zero.mp (idem_zero_of_erase_zero _ _ _ hid hz)).symm
  · ext i j
    have h := (newCornerEquiv e he (aug t) s t i j (ha t)).finrank_eq
    rw [Module.finrank_prod] at h
    have hc' (i j : Fin 3) : (Module.finrank ℂ (Corner (k := ℂ) (e i) (e j)) : ℤ) = C i j :=
      congrFun (congrFun hc i) j
    change (Module.finrank ℂ (Corner (k := ℂ) (e' i) (e' j)) : ℤ) = _
    change Module.finrank ℂ (Corner (k := ℂ) (e' i) (e' j)) = _ at h
    rw [h, Nat.cast_add, hc']
    change C i j + (Module.finrank ℂ (extra (k := ℂ) e s t i j) : ℤ) =
      C i j + (if j = t then C i s else 0)
    congr 1
    by_cases hj : j = t
    · have hh : extra (k := ℂ) e s t i j = Corner (k := ℂ) (e i) (e s) := if_pos hj
      rw [if_pos hj]
      exact (congrArg (fun p : Submodule ℂ R => (Module.finrank ℂ p : ℤ)) hh).trans (hc' i s)
    · have hh : extra (k := ℂ) e s t i j = ⊥ := if_neg hj
      rw [if_neg hj]
      exact (congrArg (fun p : Submodule ℂ R => (Module.finrank ℂ p : ℤ)) hh).trans (by simp)

private def baseIdem (i : Fin 3) : Fin 3 → ℂ := Pi.single i 1

private theorem baseComplete : CompleteOrthogonalIdempotents baseIdem := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    change baseIdem i * baseIdem i = baseIdem i
    ext j
    change baseIdem i j * baseIdem i j = baseIdem i j
    by_cases h : j = i <;> simp [baseIdem, h]
  · intro i j hij
    ext l
    change baseIdem i l * baseIdem j l = 0
    by_cases h : l = i
    · subst l
      simp [baseIdem, hij]
    · simp [baseIdem, Pi.single_apply, h]
  · ext j
    simp [baseIdem, Pi.single_apply, Finset.sum_apply]

private theorem baseCorner (i j : Fin 3) :
    Corner (k := ℂ) (baseIdem i) (baseIdem j) =
      if j = i then ℂ ∙ baseIdem i else ⊥ := by
  apply Submodule.ext
  intro x
  rw [mem_corner (baseComplete.idem i) (baseComplete.idem j)]
  by_cases hji : j = i
  · subst j
    change baseIdem i * x * baseIdem i = x ↔ x ∈ (if i = i then ℂ ∙ baseIdem i else ⊥)
    rw [if_pos rfl, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x i, ?_⟩
      ext l
      have hh := congrFun hx l
      change baseIdem i l * x l * baseIdem i l = x l at hh
      change x i * baseIdem i l = x l
      by_cases hl : l = i
      · subst l; simp [baseIdem]
      · simpa [baseIdem, Pi.single_apply, hl] using hh
    · rintro ⟨a, rfl⟩
      ext l
      change baseIdem i l * (a * baseIdem i l) * baseIdem i l = a * baseIdem i l
      by_cases hl : l = i <;> simp [baseIdem, hl]
  · rw [if_neg hji, Submodule.mem_bot]
    constructor
    · intro hx
      ext l
      have hh := congrFun hx l
      change baseIdem i l * x l * baseIdem j l = x l at hh
      by_cases hl : l = j
      · subst l
        simpa [baseIdem, Pi.single_apply, hji] using hh.symm
      · simpa [baseIdem, Pi.single_apply, hl] using hh.symm
    · rintro rfl
      simp

private theorem baseRealized : Realized (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  let aug : Fin 3 → (Fin 3 → ℂ) →ₐ[ℂ] ℂ := fun i => Pi.evalAlgHom ℂ (fun _ => ℂ) i
  have haug (i j : Fin 3) : aug i (baseIdem j) = if j = i then 1 else 0 := by
    change baseIdem j i = _
    unfold baseIdem
    simp [Pi.single_apply, eq_comm]
  have hne (i : Fin 3) : baseIdem i ≠ 0 := by
    intro h
    have hh := congrFun h i
    simp [baseIdem] at hh
  refine ⟨Fin 3 → ℂ, inferInstance, inferInstance, inferInstance, baseIdem, aug,
    ⟨0, semisimpleLE⟩, basic_of_aug _ _ haug baseComplete ?_, haug, ?_⟩
  · intro i x hx hxe hex
    have h_i := congrArg (aug i) hx.eq
    rw [map_mul] at h_i
    rcases (IsIdempotentElem.iff_eq_zero_or_one).mp h_i with hz | ho
    · left
      ext l
      by_cases hl : l = i
      · subst l; exact hz
      · have hh := congrFun hxe l
        change x l * baseIdem i l = x l at hh
        simpa [baseIdem, Pi.single_apply, hl] using hh.symm
    · right
      ext l
      by_cases hl : l = i
      · subst l
        change x i = 1 at ho
        simpa [baseIdem] using ho
      · have hh := congrFun hxe l
        change x l * baseIdem i l = x l at hh
        simpa [baseIdem, Pi.single_apply, hl] using hh.symm
  · ext i j
    change (Module.finrank ℂ (Corner (k := ℂ) (baseIdem i) (baseIdem j)) : ℤ) = _
    by_cases hji : j = i
    · have hh := (baseCorner i j).trans (if_pos hji)
      rw [congrArg (fun p : Submodule ℂ (Fin 3 → ℂ) => (Module.finrank ℂ p : ℤ)) hh,
        finrank_span_singleton (hne i)]
      simp [Matrix.one_apply, hji]
    · have hh := (baseCorner i j).trans (if_neg hji)
      rw [congrArg (fun p : Submodule ℂ (Fin 3 → ℂ) => (Module.finrank ℂ p : ℤ)) hh,
        finrank_bot]
      simp [Ne.symm hji]

/-- In order of increasing index, the arrows used in the witness. -/
private def edges : List (Fin 3 × Fin 3) :=
  [(1, 0), (2, 1), (2, 1), (2, 1), (0, 2), (0, 2), (1, 0), (2, 1), (0, 2)]

private theorem chainRealized (l : List (Fin 3 × Fin 3)) (h : ∀ a ∈ l, a.1 ≠ a.2) :
    Realized (l.foldl (fun C a => extendMatrix C a.1 a.2) 1) := by
  have go (l : List (Fin 3 × Fin 3)) (C : Matrix (Fin 3) (Fin 3) ℤ)
      (h : ∀ a ∈ l, a.1 ≠ a.2) (hC : Realized C) :
      Realized (l.foldl (fun C a => extendMatrix C a.1 a.2) C) := by
    induction l generalizing C with
    | nil => exact hC
    | cons a l ih =>
      exact ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))
        (addArrow hC _ _ (h a List.mem_cons_self))
  exact go l _ h baseRealized

private theorem formRealized : Realized form := by
  have h := chainRealized edges (by decide)
  have hm : edges.foldl (fun C a => extendMatrix C a.1 a.2) 1 = form := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  exact hm ▸ h

private theorem exampleExists : type_of% @OMA.S_mo_488719.main := by
  obtain ⟨A, _, _, _, e, _, hglob, hbasic, _, hC⟩ := formRealized
  refine ⟨ℂ, inferInstance, inferInstance, A, inferInstance, inferInstance, inferInstance,
    3, e, hglob, hbasic, ?_⟩
  rw [hC]
  refine ⟨?_, not_standard⟩
  change form.transpose = form
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end

end OMA.Aux_mo_488719

theorem OMA.solution : type_of% @OMA.S_mo_488719.main := by
  exact OMA.Aux_mo_488719.exampleExists
