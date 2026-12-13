/-
SPDX-License-Identifier: Apache-2.0
Formal statement by AIagentPRO78 (upstream commit 25b1add14acf3a8cfd229e20bad2497af49d4d55).
Proof from @asieke (PR #261221, commit d16d58b7df035673e16749a7501e6a20c3d95ec4).
Source: https://github.com/lefttosolve2/open-math-agents/blob/d16d58b7df035673e16749a7501e6a20c3d95ec4/proofs/mo-497189.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_497189

/-!
Use the line of rational numbers with downward open rays. For any cosheaf P,
take a free module on all pairs (V, x) with x in P(V), but include a generator
in the value on U only when V is strictly below U. This delay is compatible
with covers because the opens are totally ordered. The resulting cosheaf maps
epimorphically to P because each open is covered by strictly smaller ones.

A splitting would give an idempotent on the free modules which strictly lowers
the open indexing each generator. A maximal open in the finite support of a
nonzero fixed vector rules this out.
-/

open CategoryTheory TopologicalSpace Opposite
open OMA.S_mo_497189

universe u

namespace Delayed

abbrev lower : TopologicalSpace (ULift.{u} ℚ) where
  IsOpen s := ∀ x ∈ s, ∃ b : ℚ, x.down < b ∧ ∀ y : ULift ℚ, y.down < b → y ∈ s
  isOpen_univ := fun x _ => ⟨x.down + 1, by linarith, fun _ _ => trivial⟩
  isOpen_inter := by
    intro s t hs ht x hx
    obtain ⟨a,ha,sa⟩ := hs x hx.1
    obtain ⟨b,hb,tb⟩ := ht x hx.2
    exact ⟨min a b, lt_min ha hb, fun y h =>
      ⟨sa y (lt_of_lt_of_le h (min_le_left _ _)), tb y (lt_of_lt_of_le h (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    rintro s hs x ⟨t,ht,hx⟩
    obtain ⟨a,ha,ta⟩ := hs t ht x hx
    exact ⟨a,ha,fun y hy => ⟨t,ht,ta y hy⟩⟩

section Line

local instance : TopologicalSpace (ULift.{u} ℚ) := lower

lemma downward (U : Opens (ULift.{u} ℚ)) {x y : ULift ℚ} (hx : x ∈ U) (hy : y.down ≤ x.down) :
    y ∈ U := by
  obtain ⟨b,hb,h⟩ := U.isOpen x hx
  exact h y (hy.trans_lt hb)

lemma line_total (U V : Opens (ULift.{u} ℚ)) : U ≤ V ∨ V ≤ U := by
  by_cases h : ∀ x ∈ U, x ∈ V
  · exact Or.inl h
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  right
  intro y hy
  apply downward U hx
  exact le_of_not_gt fun lt => hx' (downward V hy lt.le)

lemma line_smaller (U : Opens (ULift.{u} ℚ)) (x : ULift ℚ) (hx : x ∈ U) :
    ∃ V : Opens (ULift ℚ), V < U ∧ x ∈ V := by
  obtain ⟨b,hb,h⟩ := U.isOpen x hx
  obtain ⟨a,ha,hab⟩ := exists_between hb
  let V : Opens (ULift.{u} ℚ) := ⟨{y | y.down < a}, fun y hy => ⟨a,hy,fun _ h' => h'⟩⟩
  refine ⟨V, ⟨?_, ?_⟩, ha⟩
  · intro y hy
    exact h y (lt_trans hy hab)
  · intro ge
    exact lt_irrefl a (ge (h ⟨a⟩ hab))

end Line

variable {X : Type u} [TopologicalSpace X] {I : Type u}
variable (R : Type u) [Ring R]

abbrev Gen (b : I → Opens X) (U : Opens X) := {i : I // b i < U}

noncomputable abbrev FreeAt (b : I → Opens X) (U : Opens X) :=
  ModuleCat.of R (Gen b U →₀ R)

variable {R}

lemma on_basis {α : Type u} {M : ModuleCat.{u} R}
    {f g : ModuleCat.of R (α →₀ R) ⟶ M}
    (h : ∀ i : α, f (Finsupp.single i 1) = g (Finsupp.single i 1)) : f = g := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro i r
  have he : Finsupp.single i r = r • Finsupp.single i (1 : R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul]
  exact congrArg (r • ·) (h i)

variable (R)

noncomputable def extend (b : I → Opens X) {U V : Opens X} (f : U ⟶ V) :
    FreeAt R b U ⟶ FreeAt R b V :=
  ModuleCat.ofHom (Finsupp.linearCombination R (fun i : Gen b U =>
    Finsupp.single (⟨i.1, i.2.trans_le (leOfHom f)⟩ : Gen b V) (1 : R)))

lemma extend_single (b : I → Opens X) {U V : Opens X} (f : U ⟶ V) (i : Gen b U) :
    extend R b f (Finsupp.single i 1) =
      Finsupp.single (⟨i.1, i.2.trans_le (leOfHom f)⟩ : Gen b V) (1 : R) := by
  simp [extend, Finsupp.linearCombination_single]

noncomputable def free (b : I → Opens X) : Opens X ⥤ ModuleCat.{u} R where
  obj U := FreeAt R b U
  map f := extend R b f
  map_id := by
    intro U
    apply on_basis
    intro i
    rw [extend_single]
    rfl
  map_comp := by
    intro U V W f g
    apply on_basis
    intro i
    rw [ModuleCat.comp_apply, extend_single, extend_single, extend_single]

def Ordered (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ V W : Opens X, V ≤ W ∨ W ≤ V

def Smaller (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : Opens X, ∀ x ∈ U, ∃ V : Opens X, V < U ∧ x ∈ V

variable {R}

lemma catch_gen (tot : Ordered X) {U : Opens X} (S : Sieve U)
    (hS : S ∈ Opens.grothendieckTopology X U) {V : Opens X} (hv : V < U) :
    ∃ (W : Opens X) (f : W ⟶ U), S f ∧ V < W := by
  have h : ¬ ∀ x ∈ U, x ∈ V := hv.not_ge
  push Not at h
  obtain ⟨x,hx,hv'⟩ := h
  obtain ⟨W,f,hf,hx'⟩ := hS x hx
  have hn : ¬ W ≤ V := fun le => hv' (le hx')
  exact ⟨W,f,hf,lt_of_le_not_ge ((tot V W).resolve_right hn) hn⟩

lemma glue (tot : Ordered X) (b : I → Opens X) {U : Opens X} (S : Sieve U)
    (hS : S ∈ Opens.grothendieckTopology X U) (E : ModuleCat.{u} R)
    (l : ∀ {V : Opens X} (f : V ⟶ U), S f → (FreeAt R b V ⟶ E))
    (hl : ∀ {V W : Opens X} (g : V ⟶ W) (f : V ⟶ U) (k : W ⟶ U) (hf : S f) (hk : S k),
      extend R b g ≫ l k hk = l f hf) :
    ∃! m : FreeAt R b U ⟶ E, ∀ {V : Opens X} (f : V ⟶ U) (hf : S f),
      extend R b f ≫ m = l f hf := by
  choose W k hk hw using fun i : Gen b U => catch_gen tot S hS i.2
  let z : Gen b U → E := fun i => l (k i) (hk i) (Finsupp.single ⟨i.1,hw i⟩ 1)
  let m : FreeAt R b U ⟶ E := ModuleCat.ofHom (Finsupp.linearCombination R z)
  have value (i : Gen b U) : m (Finsupp.single i 1) = z i := by
    simp [m, Finsupp.linearCombination_single]
  refine ⟨m, ?_, ?_⟩
  · intro V f hf
    apply on_basis
    intro j
    let i : Gen b U := ⟨j.1, j.2.trans_le (leOfHom f)⟩
    rw [ModuleCat.comp_apply, extend_single, value]
    change l (k i) (hk i) (Finsupp.single ⟨i.1,hw i⟩ 1) = l f hf (Finsupp.single j 1)
    rcases tot V (W i) with le | le
    · rw [← hl (homOfLE le) f (k i) hf (hk i), ModuleCat.comp_apply, extend_single]
    · rw [← hl (homOfLE le) (k i) f (hk i) hf, ModuleCat.comp_apply, extend_single]
  · intro m' hm'
    apply on_basis
    intro i
    rw [value]
    have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hm' (k i) (hk i)))
      (Finsupp.single (⟨i.1,hw i⟩ : Gen b (W i)) (1 : R))
    change (extend R b (k i) ≫ m') _ = _ at e
    rw [ModuleCat.comp_apply, extend_single] at e
    exact e

lemma free_isCosheaf (tot : Ordered X) (b : I → Opens X) : IsCosheaf (free R b) := by
  intro E U S hS x hx
  let l : ∀ {V : Opens X} (f : V ⟶ U), S f → (FreeAt R b V ⟶ E.unop) :=
    fun f hf => (x f hf).unop
  have hl : ∀ {V W : Opens X} (g : V ⟶ W) (f : V ⟶ U) (k : W ⟶ U) (hf : S f) (hk : S k),
      extend R b g ≫ l k hk = l f hf := by
    intro V W g f k hf hk
    have e := hx g (𝟙 V) hk hf (Subsingleton.elim _ _)
    change x k hk ≫ ((free R b).map g).op = x f hf ≫ ((free R b).map (𝟙 V)).op at e
    have e' := congrArg Quiver.Hom.unop e
    change extend R b g ≫ l k hk = (free R b).map (𝟙 V) ≫ l f hf at e'
    rwa [(free R b).map_id V, Category.id_comp] at e'
  obtain ⟨m,hm,hu⟩ := glue tot b S hS E.unop l hl
  refine ⟨m.op, ?_, ?_⟩
  · intro V f hf
    exact congrArg Quiver.Hom.op (hm f hf)
  · intro t ht
    have h : t.unop = m := hu t.unop (fun f hf => congrArg Quiver.Hom.unop (ht f hf))
    exact congrArg Quiver.Hom.op h

def proper (U : Opens X) : Sieve U where
  arrows := fun {V} _ => V < U
  downward_closed := fun h g => (leOfHom g).trans_lt h

lemma proper_cover (sm : Smaller X) (U : Opens X) : proper U ∈ Opens.grothendieckTopology X U := by
  intro x hx
  obtain ⟨V,hv,h⟩ := sm U x hx
  exact ⟨V,homOfLE hv.le,hv,h⟩

lemma cosheaf_ext (sm : Smaller X) (P : CosheafCat X R) {U : Opens X} {E : ModuleCat.{u} R}
    {f g : P.obj.obj U ⟶ E}
    (h : ∀ {V : Opens X} (i : V ⟶ U), V < U → P.obj.map i ≫ f = P.obj.map i ≫ g) :
    f = g := by
  have sep := (P.property (op E) (proper U) (proper_cover sm U)).isSeparatedFor
  have he : f.op = g.op :=
    sep.ext (t₁ := f.op) (t₂ := g.op) (by
      intro V i hi
      exact congrArg Quiver.Hom.op (h i hi))
  exact congrArg Quiver.Hom.unop he

noncomputable def coverObj (tot : Ordered X) (b : I → Opens X) (R : Type u) [Ring R] :
    CosheafCat X R := ⟨free R b, free_isCosheaf tot b⟩

abbrev Index (P : CosheafCat X R) := Σ V : Opens X, P.obj.obj V
abbrev birth (P : CosheafCat X R) (i : Index P) : Opens X := i.1

noncomputable def ontoAt (P : CosheafCat X R) (U : Opens X) :
    FreeAt R (birth P) U ⟶ P.obj.obj U :=
  ModuleCat.ofHom (Finsupp.linearCombination R (fun i : Gen (birth P) U =>
    P.obj.map (homOfLE i.2.le) i.val.2))

lemma onto_single (P : CosheafCat X R) (U : Opens X) (i : Gen (birth P) U) :
    ontoAt P U (Finsupp.single i 1) = P.obj.map (homOfLE i.2.le) i.val.2 := by
  simp [ontoAt, Finsupp.linearCombination_single]

noncomputable def onto (tot : Ordered X) (P : CosheafCat X R) :
    coverObj tot (birth P) R ⟶ P :=
  ObjectProperty.homMk {
    app := ontoAt P
    naturality := by
      intro U V f
      change extend R (birth P) f ≫ ontoAt P V = ontoAt P U ≫ P.obj.map f
      apply on_basis
      intro i
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, extend_single, onto_single, onto_single]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (P.obj.map_comp (homOfLE i.2.le) f)) i.val.2 }

lemma onto_epi (tot : Ordered X) (sm : Smaller X) (P : CosheafCat X R) :
    Epi (onto tot P) where
  left_cancellation := by
    intro Q f g e
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply cosheaf_ext sm P
    intro V i hv
    have he : ontoAt P U ≫ f.hom.app U = ontoAt P U ≫ g.hom.app U :=
      congrArg (fun k : coverObj tot (birth P) R ⟶ Q => k.hom.app U) e
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let j : Gen (birth P) U := ⟨⟨V,x⟩,hv⟩
    have hj := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) (Finsupp.single j 1)
    change (ontoAt P U ≫ f.hom.app U) _ = (ontoAt P U ≫ g.hom.app U) _ at hj
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, onto_single] at hj
    exact hj

lemma coord_zero {α β : Type u} (A : (α →₀ R) →ₗ[R] (β →₀ R)) (y : α →₀ R) (k : β)
    (h : ∀ i ∈ y.support, A (Finsupp.single i 1) k = 0) : A y k = 0 := by
  have hy : y = ∑ i ∈ y.support, y i • Finsupp.single i (1 : R) := by
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (Finsupp.sum_single y).symm
  rw [hy, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_smul, Finsupp.smul_apply, h i hi, smul_zero]

lemma extend_zero {b : I → Opens X} {V U : Opens X} (i : V ⟶ U)
    (y : Gen b V →₀ R) (k : Gen b U) (h : ¬ b k.1 < V) : extend R b i y k = 0 := by
  apply coord_zero (extend R b i).hom y k
  intro j _
  change extend R b i (Finsupp.single j 1) k = 0
  rw [extend_single]
  apply Finsupp.single_eq_of_ne
  intro e
  rw [e] at h
  exact h j.2

noncomputable abbrev back {tot : Ordered X} {P : CosheafCat X R}
    (s : P ⟶ coverObj tot (birth P) R) (U : Opens X) : P.obj.obj U ⟶ FreeAt R (birth P) U :=
  s.hom.app U

lemma lowers (tot : Ordered X) (P : CosheafCat X R) (s : P ⟶ coverObj tot (birth P) R)
    (U : Opens X) (i k : Gen (birth P) U) (h : ¬ k.val.1 < i.val.1) :
    (ontoAt P U ≫ back s U) (Finsupp.single i 1) k = 0 := by
  rw [ModuleCat.comp_apply, onto_single]
  let j : i.val.1 ⟶ U := homOfLE i.2.le
  have nat : P.obj.map j ≫ back s U = back s i.val.1 ≫ extend R (birth P) j :=
    s.hom.naturality j
  have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom nat) i.val.2
  change back s U (P.obj.map j i.val.2) =
    extend R (birth P) j (back s i.val.1 i.val.2) at e
  rw [e]
  exact extend_zero j _ k h

lemma fixed_zero (tot : Ordered X) (P : CosheafCat X R) (s : P ⟶ coverObj tot (birth P) R)
    (U : Opens X) (y : Gen (birth P) U →₀ R)
    (hy : (ontoAt P U ≫ back s U) y = y) : y = 0 := by
  by_contra hn
  obtain ⟨k,hk,hmax⟩ := Finset.exists_maximalFor (fun i : Gen (birth P) U => i.val.1)
    y.support (Finsupp.support_nonempty_iff.mpr hn)
  apply Finsupp.mem_support_iff.mp hk
  have hz := coord_zero (ontoAt P U ≫ back s U).hom y k (by
    intro i hi
    exact lowers tot P s U i k (fun hlt => hlt.not_ge (hmax hi hlt.le)))
  change (ontoAt P U ≫ back s U) y k = 0 at hz
  rwa [hy] at hz

lemma projective_zero (tot : Ordered X) (sm : Smaller X) (P : CosheafCat X R)
    [Projective P] (U : Opens X) (x : P.obj.obj U) : x = 0 := by
  have := onto_epi tot sm P
  let s := Projective.factorThru (𝟙 P) (onto tot P)
  have h : s ≫ onto tot P = 𝟙 P := Projective.factorThru_comp _ _
  have he : back s U ≫ ontoAt P U = 𝟙 (P.obj.obj U) :=
    congrArg (fun f : P ⟶ P => f.hom.app U) h
  have hx : ontoAt P U (back s U x) = x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x
  have hz := fixed_zero tot P s U (back s U x) (by
    rw [ModuleCat.comp_apply, hx])
  rw [hz, map_zero] at hx
  exact hx.symm

lemma impossible (R : Type u) [Ring R] [Nontrivial R] [Nonempty X]
    (tot : Ordered X) (sm : Smaller X) : ¬ EnoughProjectives (CosheafCat X R) := by
  intro h
  let b : R → Opens X := fun _ => ⊥
  let F := coverObj tot b R
  obtain ⟨p⟩ := h.presentation F
  let z : F ⟶ F := ObjectProperty.homMk (0 : F.obj ⟶ F.obj)
  have he : 𝟙 F = z := by
    apply (cancel_epi p.f).mp
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [projective_zero tot sm p.p U x, map_zero, map_zero]
  have hf : 𝟙 (FreeAt R b ⊤) = (0 : FreeAt R b ⊤ ⟶ FreeAt R b ⊤) :=
    congrArg (fun f : F ⟶ F => f.hom.app ⊤) he
  let k : Gen b ⊤ := ⟨0, bot_lt_top⟩
  have eq := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hf) (Finsupp.single k (1 : R))
  change Finsupp.single k (1 : R) = 0 at eq
  exact (one_ne_zero : (1 : R) ≠ 0) (by simpa using DFunLike.congr_fun eq k)

lemma failure : ¬ (∀ (Y : Type u) [TopologicalSpace Y] (A : Type u) [Ring A],
    EnoughProjectives (CosheafCat Y A)) := by
  intro h
  let _ : TopologicalSpace (ULift.{u} ℚ) := lower
  exact impossible (ULift.{u} ℤ) line_total line_smaller (h (ULift.{u} ℚ) (ULift.{u} ℤ))

end Delayed

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497189.main) := by
  exact Delayed.failure
