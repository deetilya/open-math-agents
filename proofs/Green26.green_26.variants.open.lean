import FormalConjectures.GreensOpenProblems.«26»
/-!
# The additive basis conjecture over every prime field

For each prime p, any 2p−2 linear images of the Boolean cube under
automorphisms of the n-dimensional vector space over F_p add up to the
whole space. There is no restriction on n. The explicit bound is recorded
in CubeBasis.all_primes. The proof does not require the optimal bound.

## Main invariant

Use commuting square-zero variables indexed by a finite set Z. Write
u_i for the linear form with coefficient row B_i. For a subspace of row
combinations of dimension m, suppose the number of Boolean coordinates
occurring in those combinations is at least (2p−2)m−δ. In the application
δ=0, by independence within each of the 2p−2 blocks. Allowing a nonzero
defect δ is important for the induction.

Over an algebraically closed coefficient field in characteristic p, tensor
the square-zero algebra with the exterior space on the rows and the
polynomial ring in one parameter t_i per row. If L_i denotes exterior
creation and Q_i contraction, use the differential

    D = Σ_i u_i Q_i + t_i u_i^(p−1) L_i.

The square is zero by Frobenius. Its degree in the grading
J = 2 Boolean degree − (p−2) exterior degree is p.
The key theorem, vanishing, proves exactness for J < p n − δ,
where n is the number of rows. The main steps are as follows.

* At a parameter point with a nonzero coordinate, shear the rows to
  align that point with a single coordinate. The two elementary
  conjugacies are proved in single_shear. Translate to the origin.
* Separate the support S of the distinguished row. On the other
  coordinates use the remaining rows, whose support defect is now at
  most δ + |S| − (2p−2), by adjoining the distinguished direction.
  In the local weight of localWeight, the leading differential is
  the tensor sum of this smaller system and a rank-one system on S.
  Their exactness thresholds add to p n − δ. Lift one weight at a
  time and apply Krull intersection to the quotient by the boundaries.
* The Nullstellensatz now puts any lowest nonzero homology below the
  claimed bound at the parameter origin. Multiply by parameters to get
  a nonzero class killed by each one. Use a second degree, exterior
  degree minus twice parameter degree. It is at most n, and D drops it
  by one. Successive connecting maps at the n parameter hyperplanes
  would give a nonzero class with negative J and nonpositive exterior
  degree, which is impossible. See step_down, descent and no_origin.
* When δ=0, a maximal nonzero subproduct of the u_i^(p−1) produces
  a cycle in highest exterior degree. Such a class cannot bound if it
  has parameter degree zero. Thus the full product is nonzero. Boolean
  finite differences applied to affine factors, one per excluded
  residue, give the desired sum representation.

The squarefree product approach is due to Alon, Linial and Meshulam,
Additive bases of vector spaces over prime fields (1991), and the
generalized support formulation and four-base theorem in characteristic
three are due to Yang Yu, Note on the Additive Basis Conjecture,
arXiv:2510.01300. The argument here uses a family of periodic
differentials and a support defect to treat arbitrary primes.
-/

/- The square-zero algebra, with characteristic generalized from 3. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Green26.green_26.variants.yu25.lean#L10-L264 (via LTS Wiki)
namespace CubeBasis
variable {ι K : Type*}

structure SqFreeAlg (ι K : Type*) where
  coeff : Finset ι → K

namespace SqFreeAlg

lemma ext {f g : SqFreeAlg ι K} (h : ∀ S, f.coeff S = g.coeff S) : f = g := by
  cases f; cases g; congr 1; exact funext h

section RingOps

variable [DecidableEq ι] [CommRing K]

private def mulSq (f g : SqFreeAlg ι K) : SqFreeAlg ι K :=
  ⟨fun S => ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T)⟩

private lemma mulSq_comm (f g : SqFreeAlg ι K) : mulSq f g = mulSq g f := by
  apply ext
  intro S
  dsimp [mulSq]
  refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    exact Finset.sdiff_subset
  · intro T₁ hT₁ T₂ hT₂ h
    rw [Finset.mem_powerset] at hT₁ hT₂
    have := congrArg (fun X => S \ X) h
    simpa [Finset.sdiff_sdiff_eq_self hT₁, Finset.sdiff_sdiff_eq_self hT₂] using this
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact ⟨S \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self hT⟩
  · intro T hT
    rw [Finset.mem_powerset] at hT
    rw [Finset.sdiff_sdiff_eq_self hT, mul_comm]

private lemma mulSq_assoc (f g h : SqFreeAlg ι K) : mulSq (mulSq f g) h = mulSq f (mulSq g h) := by
  apply ext
  intro S
  dsimp [mulSq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have lhs_eq : ∑ U ∈ S.powerset, ∑ T ∈ U.powerset, f.coeff T * g.coeff (U \ T) * h.coeff (S \ U) =
      ∑ p ∈ S.powerset.sigma (fun U => U.powerset),
        f.coeff p.2 * g.coeff (p.1 \ p.2) * h.coeff (S \ p.1) :=
    (Finset.sum_sigma (S.powerset) (fun U => U.powerset)
      (fun p => f.coeff p.2 * g.coeff (p.1 \ p.2) * h.coeff (S \ p.1))).symm
  have rhs_eq : ∑ T ∈ S.powerset, ∑ V ∈ (S \ T).powerset,
      f.coeff T * (g.coeff V * h.coeff ((S \ T) \ V)) =
      ∑ p ∈ S.powerset.sigma (fun T => (S \ T).powerset),
        f.coeff p.1 * (g.coeff p.2 * h.coeff ((S \ p.1) \ p.2)) :=
    (Finset.sum_sigma (S.powerset) (fun T => (S \ T).powerset)
      (fun p => f.coeff p.1 * (g.coeff p.2 * h.coeff ((S \ p.1) \ p.2)))).symm
  rw [lhs_eq, rhs_eq]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 \ p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨U, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 le_rfl⟩
  · rintro ⟨U₁, T₁⟩ hp₁ ⟨U₂, T₂⟩ hp₂ hEq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
    have hT : T₁ = T₂ := congrArg Sigma.fst hEq
    subst hT
    have hD : U₁ \ T₁ = U₂ \ T₁ := by
      simpa using congrArg Sigma.snd hEq
    have hU : U₁ = U₂ := by
      rw [← Finset.union_sdiff_of_subset hp₁.2, ← Finset.union_sdiff_of_subset hp₂.2, hD]
    cases hU; rfl
  · rintro ⟨T, V⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    refine ⟨⟨T ∪ V, T⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨Finset.union_subset hp.1 (hp.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · have hdisj : Disjoint T V := disjoint_sdiff_self_right.mono_right hp.2
      simp [Finset.union_sdiff_cancel_left hdisj]
  · rintro ⟨U, T⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    dsimp only
    have hs : (S \ T) \ (U \ T) = S \ U := by
      ext x
      simp only [Finset.mem_sdiff]
      have hsub := hp.2
      constructor
      · rintro ⟨⟨hxS, hxT⟩, hxUT⟩
        refine ⟨hxS, fun hxU => hxUT ⟨hxU, hxT⟩⟩
      · rintro ⟨hxS, hxU⟩
        refine ⟨⟨hxS, fun hxT => hxU (hsub hxT)⟩, fun ⟨hxU', _⟩ => hxU hxU'⟩
    rw [hs, mul_assoc]

instance : Zero (SqFreeAlg ι K) := ⟨⟨fun _ => 0⟩⟩
instance : Add (SqFreeAlg ι K) := ⟨fun f g => ⟨fun S => f.coeff S + g.coeff S⟩⟩
instance : Neg (SqFreeAlg ι K) := ⟨fun f => ⟨fun S => - f.coeff S⟩⟩
instance : Sub (SqFreeAlg ι K) := ⟨fun f g => ⟨fun S => f.coeff S - g.coeff S⟩⟩

instance : AddCommGroup (SqFreeAlg ι K) where
  add_assoc a b c := by apply ext; intro S; exact add_assoc _ _ _
  zero_add a := by apply ext; intro S; exact zero_add _
  add_zero a := by apply ext; intro S; exact add_zero _
  nsmul := nsmulRec
  neg_add_cancel a := by apply ext; intro S; exact neg_add_cancel _
  sub_eq_add_neg a b := by apply ext; intro S; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  add_comm a b := by apply ext; intro S; exact add_comm _ _

instance : CommRing (SqFreeAlg ι K) where
  one := ⟨fun S => if S = ∅ then 1 else 0⟩
  natCast n := ⟨fun S => if S = ∅ then (n : K) else 0⟩
  intCast z := ⟨fun S => if S = ∅ then (z : K) else 0⟩
  mul := mulSq
  left_distrib a b c := by
    apply ext; intro S
    change ∑ T ∈ S.powerset, a.coeff T * (b.coeff (S \ T) + c.coeff (S \ T)) =
      (∑ T ∈ S.powerset, a.coeff T * b.coeff (S \ T)) +
      (∑ T ∈ S.powerset, a.coeff T * c.coeff (S \ T))
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    apply ext; intro S
    change ∑ T ∈ S.powerset, (a.coeff T + b.coeff T) * c.coeff (S \ T) =
      (∑ T ∈ S.powerset, a.coeff T * c.coeff (S \ T)) +
      (∑ T ∈ S.powerset, b.coeff T * c.coeff (S \ T))
    simp only [add_mul, Finset.sum_add_distrib]
  zero_mul a := by
    apply ext; intro S
    change ∑ T ∈ S.powerset, (0 : K) * a.coeff (S \ T) = 0
    simp
  mul_zero a := by
    apply ext; intro S
    change ∑ T ∈ S.powerset, a.coeff T * (0 : K) = 0
    simp
  mul_assoc := mulSq_assoc
  one_mul a := by
    apply ext; intro S
    change ∑ T ∈ S.powerset, (if T = ∅ then (1 : K) else 0) * a.coeff (S \ T) = a.coeff S
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro T _ hT; simp [hT]
    · intro h; exact (h (Finset.empty_mem_powerset S)).elim
  mul_one a := by
    change mulSq a ⟨fun S => if S = ∅ then 1 else 0⟩ = a
    rw [mulSq_comm]
    apply ext; intro S
    change ∑ T ∈ S.powerset, (if T = ∅ then (1 : K) else 0) * a.coeff (S \ T) = a.coeff S
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro T _ hT; simp [hT]
    · intro h; exact (h (Finset.empty_mem_powerset S)).elim
  natCast_zero := by
    apply ext; intro S
    change (if S = ∅ then ((0 : ℕ) : K) else 0) = 0
    simp
  natCast_succ n := by
    apply ext; intro S
    change (if S = ∅ then ((n + 1 : ℕ) : K) else 0) =
      (if S = ∅ then (n : K) else 0) + (if S = ∅ then (1 : K) else 0)
    by_cases hS : S = ∅ <;> simp [hS]
  intCast_ofNat n := by
    apply ext; intro S
    change (if S = ∅ then ((n : ℤ) : K) else 0) = if S = ∅ then (n : K) else 0
    by_cases hS : S = ∅ <;> simp [hS]
  intCast_negSucc n := by
    apply ext; intro S
    change (if S = ∅ then ((Int.negSucc n : ℤ) : K) else 0) =
      -(if S = ∅ then ((n + 1 : ℕ) : K) else 0)
    by_cases hS : S = ∅ <;> simp [hS, Int.negSucc_eq]
  mul_comm := mulSq_comm

omit [DecidableEq ι] in
@[simp] lemma zero_coeff (S : Finset ι) : (0 : SqFreeAlg ι K).coeff S = 0 := rfl
@[simp] lemma one_coeff (S : Finset ι) :
    (1 : SqFreeAlg ι K).coeff S = if S = ∅ then 1 else 0 := rfl
omit [DecidableEq ι] in
@[simp] lemma add_coeff (f g : SqFreeAlg ι K) (S : Finset ι) :
    (f + g).coeff S = f.coeff S + g.coeff S := rfl
omit [DecidableEq ι] in
@[simp] lemma neg_coeff (f : SqFreeAlg ι K) (S : Finset ι) :
    (-f).coeff S = - f.coeff S := rfl
omit [DecidableEq ι] in
@[simp] lemma sub_coeff (f g : SqFreeAlg ι K) (S : Finset ι) :
    (f - g).coeff S = f.coeff S - g.coeff S := rfl
@[simp] lemma natCast_coeff (n : ℕ) (S : Finset ι) :
    (n : SqFreeAlg ι K).coeff S = if S = ∅ then (n : K) else 0 := rfl
@[simp] lemma intCast_coeff (z : ℤ) (S : Finset ι) :
    (z : SqFreeAlg ι K).coeff S = if S = ∅ then (z : K) else 0 := rfl
lemma mul_coeff (f g : SqFreeAlg ι K) (S : Finset ι) :
    (f * g).coeff S = ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T) := rfl

instance : SMul K (SqFreeAlg ι K) := ⟨fun c f => ⟨fun S => c * f.coeff S⟩⟩

omit [DecidableEq ι] in
@[simp] lemma smul_coeff (c : K) (f : SqFreeAlg ι K) (S : Finset ι) :
    (c • f).coeff S = c * f.coeff S := rfl

instance : Module K (SqFreeAlg ι K) where
  one_smul f := by apply ext; intro S; simp
  mul_smul c₁ c₂ f := by apply ext; intro S; simp [mul_assoc]
  smul_zero c := by apply ext; intro S; simp
  smul_add c f g := by apply ext; intro S; simp [mul_add]
  add_smul c₁ c₂ f := by apply ext; intro S; simp [add_mul]
  zero_smul f := by apply ext; intro S; simp

instance : Algebra K (SqFreeAlg ι K) :=
  Algebra.ofModule
    (fun c f g => by
      apply ext; intro S
      simp only [smul_coeff, mul_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring)
    (fun c f g => by
      apply ext; intro S
      simp only [smul_coeff, mul_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring)

@[simp] lemma algebraMap_coeff (c : K) (S : Finset ι) :
    (algebraMap K (SqFreeAlg ι K) c).coeff S = if S = ∅ then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  by_cases hS : S = ∅ <;> simp [hS]

instance charP_of_base (p : ℕ) [CharP K p] : CharP (SqFreeAlg ι K) p := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff K p n]
  constructor
  · intro h
    have := congrArg (fun x : SqFreeAlg ι K => x.coeff ∅) h
    simpa using this
  · intro h
    apply ext; intro S
    by_cases hS : S = ∅ <;> simp [hS, h]

def sqFreeAlgEquiv : SqFreeAlg ι K ≃ₗ[K] (Finset ι → K) where
  toFun f := f.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype ι] : Module.Finite K (SqFreeAlg ι K) :=
  Module.Finite.equiv sqFreeAlgEquiv.symm

def X (i : ι) : SqFreeAlg ι K := ⟨fun S => if S = {i} then 1 else 0⟩

@[simp] lemma X_coeff (i : ι) (S : Finset ι) :
    (X (K := K) i).coeff S = if S = {i} then 1 else 0 := rfl

lemma X_mul_X (i : ι) : X (K := K) i * X i = 0 := by
  apply ext; intro S
  simp only [mul_coeff, X_coeff, zero_coeff]
  apply Finset.sum_eq_zero
  intro T hT
  by_cases h1 : T = {i}
  · subst h1
    have : S \ {i} ≠ {i} := by
      intro h2
      have hi : i ∈ S \ {i} := by rw [h2]; exact Finset.mem_singleton_self i
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton_self i)
    simp [this]
  · simp [h1]

lemma X_sq (i : ι) : (X (K := K) i) ^ 2 = 0 := by
  rw [sq, X_mul_X]

lemma coeff_X_mul (i : ι) (f : SqFreeAlg ι K) (S : Finset ι) :
    (X i * f).coeff S = if i ∈ S then f.coeff (S.erase i) else 0 := by
  rw [mul_coeff]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single {i}]
    · simp [hi, Finset.sdiff_singleton_eq_erase]
    · intro T _ hT
      simp [hT]
    · simp [hi]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro T hT
    have ht : T ≠ {i} := fun e => hi ((Finset.mem_powerset.mp hT) (by simp [e]))
    simp [ht]

end RingOps
end SqFreeAlg

open SqFreeAlg
noncomputable section

variable {I X K : Type} [Field K] [LinearOrder I] [DecidableEq X]

abbrev Params (I K : Type) [Field K] := MvPolynomial I K
abbrev BoolAlg (I X K : Type) [Field K] := SqFreeAlg X (Params I K)
abbrev Space (I X K : Type) [Field K] := Finset I → BoolAlg I X K

def cn (a : K) : BoolAlg I X K :=
  algebraMap (Params I K) _ (MvPolynomial.C a)

def par (i : I) : BoolAlg I X K :=
  algebraMap (Params I K) _ (MvPolynomial.X i)

def form (Z : Finset X) (b : X → K) : BoolAlg I X K :=
  ∑ x ∈ Z, cn (b x) * SqFreeAlg.X x

omit [LinearOrder I] in
@[simp] theorem cn_zero : cn (0:K) = (0:BoolAlg I X K) := by simp [cn]
omit [LinearOrder I] in
@[simp] theorem cn_one : cn (1:K) = (1:BoolAlg I X K) := by simp [cn]
omit [LinearOrder I] in
theorem cn_add (a b : K) : cn (a+b) = (cn a + cn b : BoolAlg I X K) := by simp [cn]
omit [LinearOrder I] in
theorem cn_sub (a b : K) : cn (a-b) = (cn a - cn b : BoolAlg I X K) := by simp [cn]
omit [LinearOrder I] in
theorem cn_mul (a b : K) : cn (a*b) = (cn a * cn b : BoolAlg I X K) := by simp [cn]
omit [LinearOrder I] in
theorem cn_pow (a : K) (k : ℕ) : cn (a^k) = (cn a ^ k : BoolAlg I X K) := by simp [cn]

omit [LinearOrder I] in
theorem form_add (Z : Finset X) (a b : X → K) :
    form Z (a+b) = (form Z a + form Z b : BoolAlg I X K) := by
  simp [form, cn_add, add_mul, Finset.sum_add_distrib]

omit [LinearOrder I] in
theorem form_smul (Z : Finset X) (c : K) (a : X → K) :
    form Z (c • a) = (cn c * form Z a : BoolAlg I X K) := by
  simp [form, cn_mul, mul_assoc, Finset.mul_sum]

lemma sqsum_pow {A : Type} [CommRing A] (Z : Finset X) (b : X → SqFreeAlg X A)
    (p : ℕ) [Fact p.Prime] [CharP A p] :
    (∑ x ∈ Z, b x * SqFreeAlg.X x)^p = 0 := by
  have hx (x : X) : (SqFreeAlg.X x : SqFreeAlg X A)^p = 0 :=
    pow_eq_zero_of_le (Fact.out : p.Prime).two_le (X_sq (K:=A) x)
  exact (sum_pow_char p Z (fun x => b x * SqFreeAlg.X x)).trans
    (Finset.sum_eq_zero fun x _ => by rw [mul_pow, hx, mul_zero])

omit [LinearOrder I] in
theorem form_pow (Z : Finset X) (b : X → K) (p : ℕ) [Fact p.Prime] [CharP K p] :
    (form Z b : BoolAlg I X K) ^ p = 0 :=
  sqsum_pow (A := Params I K) Z (fun x => cn (b x)) p

end
end CubeBasis

/- Joint Boolean support of a collection of linear combinations. -/
namespace CubeBasis
noncomputable section

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]

def combine (R : Finset I) (B : I → X → K) (u : I → K) : X → K :=
  fun x => ∑ i ∈ R, u i * B i x

def joints (R : Finset I) (Z : Finset X) (B : I → X → K) {m : ℕ}
    (c : Fin m → I → K) : Finset X := by
  classical
  exact Z.filter fun x => ∃ j, combine R B (c j) x ≠ 0

def Cover (p : ℕ) (R : Finset I) (Z : Finset X) (B : I → X → K) (δ : ℤ) : Prop :=
  ∀ (m : ℕ) (c : Fin m → I → K), LinearIndependent K c →
    (∀ j i, i ∉ R → c j i = 0) →
    (2*(p:ℤ)-2)*m ≤ ((joints R Z B c).card:ℤ) + δ

def TopTheorem : Prop :=
  ∀ (I X K : Type) [LinearOrder I] [DecidableEq X] [Fintype I] [Fintype X]
    [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (B : I → X → K),
    Cover p Finset.univ Finset.univ B 0 →
      (∏ i, (form Finset.univ (B i) : BoolAlg I X K) ^ (p-1)) ≠ 0

end
end CubeBasis

/- Loss of support when a nonzero direction is removed. -/
namespace CubeBasis
noncomputable section

def RankDrop : Prop :=
  ∀ (I X K : Type) [LinearOrder I] [DecidableEq X] [Fintype I] [Fintype X]
    [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (R : Finset I) (Z : Finset X) (B : I → X → K) (δ : ℤ),
    Cover p R Z B δ →
    0 ≤ δ ∧ ∀ (i : I), i ∈ R → ∀ (c : I → K) (S : Finset X),
      S ⊆ Z →
      (∀ x ∈ Z \ S, (B i + ∑ j ∈ R.erase i, c j • B j) x = 0) →
      Cover p (R.erase i) (Z \ S) B (δ + S.card - (2*(p:ℤ)-2))

end
end CubeBasis

/- Exterior creation and contraction over any commutative coefficient ring. -/
namespace CubeBasis
noncomputable section
open Finset

variable {I A : Type} [LinearOrder I] [CommRing A]
abbrev ExtEnd (I A : Type) [CommRing A] := Module.End A (Finset I → A)

def sg (i : I) (S : Finset I) : A :=
  (-1)^((S.filter fun j => j < i).card)

theorem sg_sq (i : I) (S : Finset I) : sg i S * sg i S = (1:A) := by
  unfold sg
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem sg_insert {i j : I} {S : Finset I} (h : j ∉ S) :
    sg i (insert j S) = if j < i then -(sg i S : A) else sg i S := by
  unfold sg
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h' => h (mem_filter.mp h').1), pow_succ]
    simp
  · rfl

theorem sg_erase {i j : I} {S : Finset I} (h : j ∈ S) :
    sg i (S.erase j) = if j < i then -(sg i S : A) else sg i S := by
  have hh := sg_insert (A:=A) (i:=i) (notMem_erase j S)
  rw [insert_erase h] at hh
  split_ifs at hh ⊢ <;> simp [hh]

def L (i : I) : ExtEnd I A where
  toFun f S := if i ∈ S then sg i S * f (S.erase i) else 0
  map_add' := by intros; funext S; simp [mul_add]; split <;> simp
  map_smul' := by intros; funext S; simp; split <;> ring

def Q (i : I) : ExtEnd I A where
  toFun f S := if i ∈ S then 0 else sg i S * f (insert i S)
  map_add' := by intros; funext S; simp [mul_add]; split <;> simp
  map_smul' := by intros; funext S; simp; split <;> ring

theorem L_apply (i : I) (f : Finset I → A) (S : Finset I) :
    L i f S = if i ∈ S then sg i S * f (S.erase i) else 0 := rfl

theorem Q_apply (i : I) (f : Finset I → A) (S : Finset I) :
    Q i f S = if i ∈ S then 0 else sg i S * f (insert i S) := rfl

theorem LL (i : I) : L i * L i = (0:ExtEnd I A) := by
  apply LinearMap.ext; intro f; funext S
  simp [Module.End.mul_apply, L_apply]

theorem QQ (i : I) : Q i * Q i = (0:ExtEnd I A) := by
  apply LinearMap.ext; intro f; funext S
  simp [Module.End.mul_apply, Q_apply]

theorem LQ (i : I) : L i * Q i + Q i * L i = (1:ExtEnd I A) := by
  apply LinearMap.ext; intro f; funext S
  by_cases h : i ∈ S
  · simp [Module.End.mul_apply, L_apply, Q_apply, h, sg_erase h,
      insert_erase h, ← mul_assoc, sg_sq]
  · simp [Module.End.mul_apply, L_apply, Q_apply, h, sg_insert h,
      erase_insert h, ← mul_assoc, sg_sq]

theorem LL' {i j : I} (h : i ≠ j) :
    L i * L j + L j * L i = (0:ExtEnd I A) := by
  apply LinearMap.ext; intro f; funext S
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [Module.End.mul_apply, L_apply, hi, hj, h, h.symm]
  rw [sg_erase hi, sg_erase hj, erase_right_comm]
  rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', not_lt.mpr h'.le] <;> ring

theorem QQ' {i j : I} (h : i ≠ j) :
    Q i * Q j + Q j * Q i = (0:ExtEnd I A) := by
  apply LinearMap.ext; intro f; funext S
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [Module.End.mul_apply, Q_apply, hi, hj, h, h.symm]
  rw [sg_insert hi, sg_insert hj, insert_comm]
  rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', not_lt.mpr h'.le] <;> ring

theorem LQ' {i j : I} (h : i ≠ j) :
    L i * Q j + Q j * L i = (0:ExtEnd I A) := by
  apply LinearMap.ext; intro f; funext S
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [Module.End.mul_apply, L_apply, Q_apply, hi, hj, h, h.symm]
  rw [sg_erase hi, sg_insert hj, erase_insert_of_ne h.symm]
  rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', not_lt.mpr h'.le] <;> ring

end
end CubeBasis

/- Universal differential and elementary conjugacies. -/
namespace CubeBasis
noncomputable section

variable {I A : Type} [LinearOrder I] [CommRing A]

def block (i : I) (a b : A) : ExtEnd I A := a • Q i + b • L i
def op (R : Finset I) (u w : I → A) : ExtEnd I A :=
  ∑ i ∈ R, block i (u i) (w i)

theorem op_L (R : Finset I) (u w : I → A) (i : I) :
    op R u w * L i + L i * op R u w =
      if i ∈ R then (u i) • (1:ExtEnd I A) else 0 := by
  unfold op
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h (j : I) :
      block j (u j) (w j) * L i + L i * block j (u j) (w j) =
        if j = i then u j • (1:ExtEnd I A) else 0 := by
    unfold block
    rw [add_mul, mul_add, add_add_add_comm, smul_mul_assoc, mul_smul_comm, ← smul_add,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
    split
    · subst j
      rw [add_comm, add_comm (Q i * L i), LQ, LL, add_zero, smul_zero, zero_add]
    · rename_i hji
      rw [add_comm (Q j * L i), LQ' (Ne.symm hji), LL' hji, smul_zero, smul_zero, add_zero]
  simp_rw [h]
  simp

theorem op_Q (R : Finset I) (u w : I → A) (i : I) :
    op R u w * Q i + Q i * op R u w =
      if i ∈ R then (w i) • (1:ExtEnd I A) else 0 := by
  unfold op
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have h (j : I) :
      block j (u j) (w j) * Q i + Q i * block j (u j) (w j) =
        if j = i then w j • (1:ExtEnd I A) else 0 := by
    unfold block
    rw [add_mul, mul_add, add_add_add_comm, smul_mul_assoc, mul_smul_comm, ← smul_add,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
    split
    · subst j
      rw [QQ, add_zero, LQ, smul_zero, zero_add]
    · rename_i hji
      rw [QQ' hji, LQ' hji, smul_zero, smul_zero, add_zero]
  simp_rw [h]
  simp

theorem block_square (i : I) (a b : A) (h : a * b = 0) :
    block i a b * block i a b = 0 := by
  unfold block
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, LL, QQ, h,
    show b * a = 0 by rw [mul_comm,h], zero_smul, smul_zero, add_zero, zero_add]

theorem op_square (R : Finset I) (u w : I → A) (h : ∀ i, u i * w i = 0) :
    op R u w * op R u w = 0 := by
  induction R using Finset.induction_on with
  | empty => simp [op]
  | @insert i R hi ih =>
    have hL := op_L R u w i
    have hQ := op_Q R u w i
    rw [if_neg hi] at hL hQ
    have hb : op R u w * block i (u i) (w i) + block i (u i) (w i) * op R u w = 0 := by
      unfold block
      rw [mul_add, add_mul, add_add_add_comm, mul_smul_comm, smul_mul_assoc, ← smul_add,
        mul_smul_comm, smul_mul_assoc, ← smul_add, hL, hQ, smul_zero, smul_zero, add_zero]
    rw [show op (insert i R) u w = block i (u i) (w i) + op R u w by
      simp [op, Finset.sum_insert hi]]
    rw [add_mul, mul_add, mul_add, block_square _ _ _ (h i), ih, zero_add, add_zero,
      add_comm, hb]

def twist (a b : ExtEnd I A) (c : A) := 1 - c • (a*b)

omit [LinearOrder I] in
theorem twist_inv (a b : ExtEnd I A) (c : A) (haa : a*a=0)
    (hab : a*b+b*a=0) : twist a b (-c) * twist a b c = 1 := by
  have hb : b*a= -(a*b) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hab)
  have h : a*b*(a*b) = 0 := by
    rw [← mul_assoc, mul_assoc a b a, hb]
    calc
      _ = -(a*a)*(b*b) := by
        apply LinearMap.ext; intro f
        simp [Module.End.mul_apply]
      _ = 0 := by rw [haa]; simp
  have hs : (c • (a*b)) * (c • (a*b)) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]
  have ht : (-c) • (a*b) = -(c • (a*b)) := by
    apply LinearMap.ext; intro f; funext S; simp
  unfold twist
  rw [ht]
  calc
    _ = 1 - (c • (a*b))*(c • (a*b)) := by
      generalize c • (a*b) = e
      apply LinearMap.ext; intro f
      simp [Module.End.mul_apply, map_sub]
      abel
    _ = 1 := by rw [hs, sub_zero]

omit [LinearOrder I] in
theorem intertwine {a b d : ExtEnd I A} {α β : A} (c : A)
    (ha : d*a+a*d=α • 1) (hb : d*b+b*d=β • 1)
    (haa : a*a=0) (hbb : b*b=0) (hab : a*b+b*a=0) :
    twist a b c * d = (d + (c*α) • b - (c*β) • a) * twist a b c := by
  have hb' : b*a= -(a*b) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hab)
  have h₁ : b * (a*b) = 0 := by
    rw [← mul_assoc, hb']
    calc
      _ = -(a*(b*b)) := by
        apply LinearMap.ext; intro f
        simp [Module.End.mul_apply]
      _ = 0 := by rw [hbb]; simp
  have h₂ : a * (a*b) = 0 := by rw [← mul_assoc, haa, zero_mul]
  have h₃ : d*(a*b) = α • b - β • a + (a*b)*d := by
    rw [← mul_assoc, eq_sub_of_add_eq ha, sub_mul, smul_mul_assoc, one_mul,
      mul_assoc, eq_sub_of_add_eq hb, mul_sub, mul_smul_comm, mul_one, ← mul_assoc]
    abel
  simp only [twist, mul_sub, mul_one, sub_mul, one_mul, add_mul, smul_mul_assoc,
    mul_smul_comm, h₁, h₂, h₃, smul_zero, smul_add, smul_sub, smul_smul]
  abel

end
end CubeBasis

/- Integer gradings on the ambient space. -/
namespace CubeBasis
noncomputable section

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]

abbrev Weight (I X : Type) := Finset I → Finset X → (I →₀ ℕ) → ℤ
abbrev Oper (I X K : Type) [Field K] [DecidableEq X] := ExtEnd I (BoolAlg I X K)

def valAt (f : Space I X K) (S : Finset I) (T : Finset X) (m : I →₀ ℕ) : K :=
  MvPolynomial.coeff m ((f S).coeff T)

omit [LinearOrder I] [DecidableEq X] in
theorem by_val {f g : Space I X K} (h : ∀ S T m, valAt f S T m = valAt g S T m) :
    f = g := funext fun S => SqFreeAlg.ext fun T => MvPolynomial.ext _ _ (h S T)

omit [LinearOrder I] [DecidableEq X] in
@[simp] theorem val_zero (S : Finset I) (T : Finset X) (m : I →₀ ℕ) :
    valAt (0:Space I X K) S T m = 0 := by simp [valAt]

omit [LinearOrder I] [DecidableEq X] in
@[simp] theorem val_add (f g : Space I X K) (S T m) :
    valAt (f+g) S T m = valAt f S T m + valAt g S T m := by simp [valAt]

omit [LinearOrder I] [DecidableEq X] in
@[simp] theorem val_neg (f : Space I X K) (S T m) :
    valAt (-f) S T m = -valAt f S T m := by simp [valAt]

omit [LinearOrder I] [DecidableEq X] in
@[simp] theorem val_sub (f g : Space I X K) (S T m) :
    valAt (f-g) S T m = valAt f S T m - valAt g S T m := by simp [valAt]

omit [LinearOrder I] in
theorem val_sum {α : Type} (s : Finset α) (f : α → Space I X K) (S T m) :
    valAt (∑ a ∈ s, f a) S T m = ∑ a ∈ s, valAt (f a) S T m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, val_add, ih]

def Layer (w : Weight I X) (j : ℤ) (f : Space I X K) : Prop :=
  ∀ S T m, valAt f S T m ≠ 0 → w S T m = j

def Shift (w : Weight I X) (a : ℤ) (D : Oper I X K) : Prop :=
  ∀ ⦃j f⦄, Layer w j f → Layer w (j+a) (D f)

def ExactAt (w : Weight I X) (j : ℤ) (D : Oper I X K) : Prop :=
  ∀ f, Layer w j f → D f = 0 → ∃ g, D g = f

def ExactLow (w : Weight I X) (b : ℤ) (D : Oper I X K) : Prop :=
  ∀ j < b, ExactAt w j D

variable {w : Weight I X} {j k a b : ℤ} {f g : Space I X K} {D E : Oper I X K}

omit [LinearOrder I] [DecidableEq X] in
theorem Layer.zero (w : Weight I X) (j : ℤ) : Layer w j (0:Space I X K) := by simp [Layer]

omit [LinearOrder I] [DecidableEq X] in
theorem Layer.add (hf : Layer w j f) (hg : Layer w j g) : Layer w j (f+g) := by
  intro S T m h
  by_cases h0 : valAt f S T m = 0
  · exact hg S T m (by simpa [h0] using h)
  exact hf S T m h0

omit [LinearOrder I] [DecidableEq X] in
theorem Layer.neg (hf : Layer w j f) : Layer w j (-f) :=
  fun S T m h => hf S T m (by simpa using h)

omit [LinearOrder I] in
theorem Layer.sub (hf : Layer w j f) (hg : Layer w j g) : Layer w j (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

omit [LinearOrder I] in
theorem Layer.sum {α : Type} {s : Finset α} {F : α → Space I X K}
    (hF : ∀ i ∈ s, Layer w j (F i)) : Layer w j (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Layer.zero (K:=K) w j)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (by simp)).add (ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)))

omit [LinearOrder I] in
theorem Shift.zero (w : Weight I X) (a : ℤ) : Shift w a (0:Oper I X K) :=
  fun {_ _} _ => Layer.zero _ _

omit [LinearOrder I] in
theorem Shift.one (w : Weight I X) : Shift w 0 (1:Oper I X K) := by
  intro j f hf
  simpa using hf

omit [LinearOrder I] in
theorem Shift.add (hD : Shift w a D) (hE : Shift w a E) : Shift w a (D+E) :=
  fun {_ _} hf => (hD hf).add (hE hf)

omit [LinearOrder I] in
theorem Shift.sub (hD : Shift w a D) (hE : Shift w a E) : Shift w a (D-E) :=
  fun {_ _} hf => (hD hf).sub (hE hf)

omit [LinearOrder I] in
theorem Shift.mul (hD : Shift w a D) (hE : Shift w b E) : Shift w (a+b) (D*E) := by
  intro j f hf
  rw [add_comm a, ← add_assoc]
  exact hD (hE hf)

omit [LinearOrder I] in
theorem Shift.sum {α : Type} {s : Finset α} {F : α → Oper I X K}
    (h : ∀ i ∈ s, Shift w a (F i)) : Shift w a (∑ i ∈ s, F i) := by
  intro j f hf
  rw [LinearMap.sum_apply]
  exact Layer.sum (fun i hi => h i hi hf)

def piece (w : Weight I X) (j : ℤ) (f : Space I X K) : Space I X K := fun S =>
  ⟨fun T => ∑ m ∈ (f S).coeff T |>.support,
    if w S T m = j then MvPolynomial.monomial m (valAt f S T m) else 0⟩

omit [DecidableEq X] in
theorem val_piece (w : Weight I X) (j : ℤ) (f : Space I X K) (S T m) :
    valAt (piece w j f) S T m = if w S T m = j then valAt f S T m else 0 := by
  unfold valAt piece
  dsimp
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
  · split <;> simp [valAt]
  · intro n _ hn
    split <;> simp [hn]
  · intro hm
    have h : MvPolynomial.coeff m ((f S).coeff T) = 0 := by
      simpa [MvPolynomial.mem_support_iff] using hm
    split <;> simp [valAt,h]

omit [DecidableEq X] in
theorem piece_layer (w : Weight I X) (j : ℤ) (f : Space I X K) :
    Layer w j (piece w j f) := by
  intro S T m h
  by_contra hn
  simp [val_piece,hn] at h

omit [DecidableEq X] in
theorem Layer.piece (hf : Layer w j f) (k : ℤ) :
    CubeBasis.piece w k f = if j = k then f else 0 := by
  apply by_val; intro S T m
  by_cases h : valAt f S T m = 0
  · split <;> simp [val_piece,h]
  · split <;> simp_all only [val_piece,val_zero,hf S T m h, if_true, if_false]

omit [DecidableEq X] in
theorem Layer.keep (hf : Layer w j f) (k : ℤ) (v : Weight I X) :
    Layer w j (CubeBasis.piece v k f) := by
  intro S T m h
  rw [val_piece] at h
  split at h
  · exact hf S T m h
  · contradiction

omit [DecidableEq X] in
@[simp] theorem piece_zero (w : Weight I X) (j : ℤ) :
    piece w j (0:Space I X K) = 0 := by
  apply by_val; intros; simp [val_piece]

omit [DecidableEq X] in
theorem piece_add (w : Weight I X) (j : ℤ) (f g : Space I X K) :
    piece w j (f+g) = piece w j f + piece w j g := by
  apply by_val; intros; simp [val_piece]; split <;> simp

omit [DecidableEq X] in
theorem piece_sub (w : Weight I X) (j : ℤ) (f g : Space I X K) :
    piece w j (f-g) = piece w j f - piece w j g := by
  apply by_val; intros; simp [val_piece]; split <;> simp

omit [DecidableEq X] in
theorem piece_comm (w v : Weight I X) (j k : ℤ) (f : Space I X K) :
    piece w j (piece v k f) = piece v k (piece w j f) := by
  apply by_val; intros; simp [val_piece]; split_ifs <;> rfl

variable [Fintype I] [Fintype X]

theorem finite_pieces (w : Weight I X) (f : Space I X K) :
    ∃ s : Finset ℤ, f = ∑ j ∈ s, piece w j f := by
  let s := (Finset.univ : Finset (Finset I)).biUnion fun S =>
    (Finset.univ : Finset (Finset X)).biUnion fun T =>
      (((f S).coeff T).support.image (w S T))
  refine ⟨s, ?_⟩
  apply by_val; intro S T m
  rw [val_sum, Finset.sum_eq_single (w S T m)]
  · simp [val_piece]
  · intro j _ hj
    simp [val_piece,Ne.symm hj]
  · intro h
    have hz : valAt f S T m = 0 := by
      by_contra hn
      apply h
      exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨T, Finset.mem_univ _, Finset.mem_image_of_mem _
          (MvPolynomial.mem_support_iff.mpr hn)⟩⟩
    simp [val_piece,hz]

omit [Fintype I] [Fintype X] in
theorem piece_sum {α : Type} (w : Weight I X) (j : ℤ) (s : Finset α)
    (F : α → Space I X K) : piece w j (∑ a ∈ s, F a) = ∑ a ∈ s, piece w j (F a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, piece_add, ih]

theorem Shift.project (hD : Shift w a D) (j : ℤ) (f : Space I X K) :
    piece w (j+a) (D f) = D (piece w j f) := by
  obtain ⟨s,hs⟩ := finite_pieces w f
  rw [hs, map_sum, piece_sum, piece_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [(hD (piece_layer w k f)).piece, (piece_layer w k f).piece j]
  simp only [add_left_inj]
  split <;> simp

theorem Shift.cycle (hD : Shift w a D) (h : D f = 0) (j : ℤ) :
    D (piece w j f) = 0 := by rw [← hD.project,h,piece_zero]

theorem Shift.lift (hD : Shift w a D) (hf : Layer w j f)
    (h : ∃ g, D g = f) : ∃ g, Layer w (j-a) g ∧ D g = f := by
  obtain ⟨g,rfl⟩ := h
  refine ⟨piece w (j-a) g, piece_layer _ _ _, ?_⟩
  rw [← hD.project, sub_add_cancel, hf.piece, if_pos rfl]

end
end CubeBasis

/- Component shifts under multiplication, creation and contraction. -/
namespace CubeBasis
noncomputable section

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
variable {w : Weight I X} {a b j : ℤ} {D : Oper I X K}

def ScalarShift (w : Weight I X) (a : ℤ) (v : BoolAlg I X K) : Prop :=
  ∀ ⦃j⦄ ⦃f : Space I X K⦄, Layer w j f → Layer w (j+a) (v • f)

variable {u v : BoolAlg I X K}

omit [LinearOrder I] in
theorem ScalarShift.add (hu : ScalarShift w a u) (hv : ScalarShift w a v) :
    ScalarShift w a (u+v) := by
  intro j f h; rw [add_smul]; exact (hu h).add (hv h)

omit [LinearOrder I] in
theorem ScalarShift.neg (hu : ScalarShift w a u) : ScalarShift w a (-u) := by
  intro j f h; rw [neg_smul]; exact (hu h).neg

omit [LinearOrder I] in
theorem ScalarShift.mul (hu : ScalarShift w a u) (hv : ScalarShift w b v) :
    ScalarShift w (a+b) (u*v) := by
  intro j f h
  rw [mul_smul, add_comm a b, ← add_assoc]
  exact hu (hv h)

omit [LinearOrder I] in
theorem ScalarShift.pow (hu : ScalarShift w a u) (k : ℕ) :
    ScalarShift w (k*a) (u^k) := by
  induction k with
  | zero =>
    intro j f h
    simpa using h
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hu

omit [LinearOrder I] in
theorem ScalarShift.act (hu : ScalarShift w a u) (hD : Shift w b D) :
    Shift w (a+b) (u • D) := by
  intro j f h
  rw [add_comm a b, ← add_assoc]
  exact hu (hD h)

omit [LinearOrder I] in
theorem ScalarShift.sum {α : Type} {s : Finset α} {F : α → BoolAlg I X K}
    (hF : ∀ i ∈ s, ScalarShift w a (F i)) : ScalarShift w a (∑ i ∈ s, F i) := by
  intro j f h
  rw [Finset.sum_smul]
  exact Layer.sum (fun i hi => hF i hi h)

omit [LinearOrder I] in
theorem val_cn (v : K) (f : Space I X K) (S T m) :
    valAt ((cn v : BoolAlg I X K) • f) S T m = v * valAt f S T m := by
  unfold valAt cn
  rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, SqFreeAlg.smul_coeff,
    MvPolynomial.coeff_C_mul]

omit [LinearOrder I] in
theorem shift_cn (w : Weight I X) (c : K) :
    ScalarShift w 0 (cn c) := by
  intro j f h S T m hm
  rw [val_cn] at hm
  rw [add_zero]
  exact h S T m (right_ne_zero_of_mul hm)

theorem val_par (i : I) (f : Space I X K) (S T m) :
    valAt ((par i : BoolAlg I X K) • f) S T m =
      if i ∈ m.support then valAt f S T (m-Finsupp.single i 1) else 0 := by
  unfold valAt par
  rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, SqFreeAlg.smul_coeff,
    MvPolynomial.coeff_X_mul']

theorem val_L_nonzero {S : Finset I} {T : Finset X} {m : I →₀ ℕ} {i : I}
    {f : Space I X K} (h : valAt (L i f) S T m ≠ 0) :
    i ∈ S ∧ valAt f (S.erase i) T m ≠ 0 := by
  unfold valAt at *
  rw [L_apply] at h
  split at h
  · rename_i hi
    refine ⟨hi, ?_⟩
    unfold sg at h
    rw [neg_one_pow_eq_ite] at h
    split at h <;> simpa using h
  · simp at h

theorem val_Q_nonzero {S : Finset I} {T : Finset X} {m : I →₀ ℕ} {i : I}
    {f : Space I X K} (h : valAt (Q i f) S T m ≠ 0) :
    i ∉ S ∧ valAt f (insert i S) T m ≠ 0 := by
  unfold valAt at *
  rw [Q_apply] at h
  split at h
  · simp at h
  · rename_i hi
    refine ⟨hi, ?_⟩
    unfold sg at h
    rw [neg_one_pow_eq_ite] at h
    split at h <;> simpa using h

variable [Fintype I]
def wt (e : I → ℤ) (b : X → ℤ) (t : I → ℤ) : Weight I X :=
  fun S T m => (∑ i ∈ S, e i) + (∑ x ∈ T, b x) + ∑ i, (m i:ℤ)*t i

variable (e : I → ℤ) (d : X → ℤ) (t : I → ℤ)

theorem shift_L (i : I) :
    Shift (wt e d t) (e i) (L i : Oper I X K) := by
  intro j f h S T m hm
  obtain ⟨hi,hv⟩ := val_L_nonzero hm
  rw [← h _ _ _ hv]
  unfold wt
  rw [← Finset.sum_erase_add _ _ hi]
  ring

theorem shift_Q (i : I) :
    Shift (wt e d t) (-e i) (Q i : Oper I X K) := by
  intro j f h S T m hm
  obtain ⟨hi,hv⟩ := val_Q_nonzero hm
  rw [← h _ _ _ hv]
  unfold wt
  rw [Finset.sum_insert hi]
  ring

omit [LinearOrder I] in
theorem shift_X (x : X) :
    ScalarShift (wt e d t) (d x) (SqFreeAlg.X x : BoolAlg I X K) := by
  intro j f h S T m hm
  unfold valAt at hm
  rw [Pi.smul_apply, smul_eq_mul, SqFreeAlg.coeff_X_mul] at hm
  split at hm
  · rename_i hx
    rw [← h S (T.erase x) m hm]
    unfold wt
    rw [← Finset.sum_erase_add _ _ hx]
    ring
  · simp at hm

omit [LinearOrder I] in
theorem shift_form {Z : Finset X} (u : X → K) (hd : ∀ x ∈ Z, d x = a) :
    ScalarShift (wt e d t) a (form Z u) := by
  apply ScalarShift.sum
  intro x hx
  rw [← hd x hx, ← zero_add (d x)]
  exact (shift_cn _ _).mul (shift_X _ _ _ _)

omit [DecidableEq X] in
theorem wt_single (S : Finset I) (T : Finset X) (m : I →₀ ℕ) (i : I) :
    wt e d t S T (m + Finsupp.single i 1) = wt e d t S T m + t i := by
  unfold wt
  simp [Finsupp.single_apply, add_mul, Finset.sum_add_distrib, ite_mul, add_assoc]

theorem shift_par (i : I) :
    ScalarShift (wt e d t) (t i) (par i : BoolAlg I X K) := by
  intro j f h S T m hm
  rw [val_par] at hm
  split at hm
  · rename_i hi
    have hle : Finsupp.single i 1 ≤ m := by
      simpa [Finsupp.single_le_iff, Nat.succ_le_iff] using
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    rw [← h S T _ hm, ← wt_single, tsub_add_cancel_of_le hle]
  · contradiction

theorem op_shift {R : Finset I} {u z : I → BoolAlg I X K}
    (hu : ∀ i ∈ R, ScalarShift (wt e d t) (a+e i) (u i))
    (hz : ∀ i ∈ R, ScalarShift (wt e d t) (a-e i) (z i)) :
    Shift (wt e d t) a (op R u z) := by
  apply Shift.sum
  intro i hi
  apply Shift.add
  · have h := (hu i hi).act (shift_Q e d t i)
    rwa [add_neg_cancel_right] at h
  · have h := (hz i hi).act (shift_L e d t i)
    rwa [sub_add_cancel] at h

end
end CubeBasis

/- Two compatible gradings for the periodic resolution. -/
namespace CubeBasis
noncomputable section
open Finset

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]

def diff (p : ℕ) (R : Finset I) (Z : Finset X) (B : I → X → K) (t : I → BoolAlg I X K) :
    Oper I X K :=
  op R (fun i => form Z (B i)) (fun i => t i * (form Z (B i))^(p-1))

def mask (H : Finset I) (i : I) : BoolAlg I X K :=
  if i ∈ H then par i else 0

def std (p : ℕ) (R : Finset I) (Z : Finset X) (B : I → X → K) (H : Finset I) :
    Oper I X K := diff p R Z B (mask H)

theorem diff_square (p : ℕ) [Fact p.Prime] [CharP K p] (R : Finset I)
    (Z : Finset X) (B : I → X → K) (t : I → BoolAlg I X K) :
    diff p R Z B t * diff p R Z B t = 0 := by
  apply op_square
  intro i

  rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos,
    form_pow, mul_zero]

theorem diff_twice (p : ℕ) [Fact p.Prime] [CharP K p] (R : Finset I)
    (Z : Finset X) (B : I → X → K) (t : I → BoolAlg I X K) (f : Space I X K) :
    diff p R Z B t (diff p R Z B t f) = 0 := by
  rw [← Module.End.mul_apply, diff_square, LinearMap.zero_apply]

omit [LinearOrder I] in
theorem ScalarShift.zero (w : Weight I X) (a : ℤ) :
    ScalarShift w a (0:BoolAlg I X K) := by
  intro j f _
  rw [zero_smul]
  exact Layer.zero _ _

variable [Fintype I]

def grade (p : ℕ) (R : Finset I) (Z : Finset X) : Weight I X :=
  wt (fun i => if i ∈ R then 2-(p:ℤ) else 0)
     (fun x => if x ∈ Z then 2 else 0) (fun _ => 0)

def level (R H : Finset I) : Weight I X :=
  wt (fun i => if i ∈ R then 1 else 0)
     (fun _ => 0) (fun i => if i ∈ H then -2 else 0)

theorem grade_apply (p : ℕ) (R : Finset I) (Z : Finset X) (S T m) :
    grade p R Z S T m =
      (S ∩ R).card * (2-(p:ℤ)) + (T ∩ Z).card * 2 := by
  simp [grade,wt,mul_sub]

omit [DecidableEq X] in
theorem level_apply (R H : Finset I) (S : Finset I) (T : Finset X) (m : I →₀ ℕ) :
    level R H S T m = ((S ∩ R).card:ℤ) - 2 * ∑ i ∈ H, (m i : ℤ) := by
  unfold level wt
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    univ_inter, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← Finset.sum_mul]
  ring

theorem grade_lb (p : ℕ) [Fact p.Prime] (R : Finset I) (Z : Finset X) (S T m) :
    (R.card:ℤ) * (2-(p:ℤ)) ≤ grade p R Z S T m := by
  rw [grade_apply]
  have hc : ((S ∩ R).card:ℤ) ≤ R.card := by exact_mod_cast card_le_card inter_subset_right
  have h := (Fact.out : p.Prime).two_le
  exact le_trans (mul_le_mul_of_nonpos_right hc (by omega)) (by omega)

omit [DecidableEq X] in
theorem level_ub (R H : Finset I) (S : Finset I) (T : Finset X) (m : I →₀ ℕ) :
    level R H S T m ≤ (R.card:ℤ) := by
  rw [level_apply]
  have hc : ((S ∩ R).card:ℤ) ≤ R.card := by exact_mod_cast card_le_card inter_subset_right
  have hp : 0 ≤ ∑ i ∈ H, (m i:ℤ) := by positivity
  omega

theorem diff_grade (p : ℕ) [Fact p.Prime] (R : Finset I) (Z : Finset X)
    (B : I → X → K) (t : I → BoolAlg I X K)
    (ht : ∀ i ∈ R, ScalarShift (grade p R Z) 0 (t i)) :
    Shift (grade p R Z) p (diff p R Z B t) := by
  have h (i : I) : ScalarShift (grade p R Z) 2 (form Z (B i)) :=
    shift_form _ _ _ _ (fun x hx => if_pos hx)
  apply op_shift
  · intro i hi
    rw [if_pos hi, show (p:ℤ) + (2-p) = 2 by ring]
    exact h i
  · intro i hi
    rw [if_pos hi]
    have hp := (Fact.out : p.Prime).two_le
    have h' := (ht i hi).mul ((h i).pow (p-1))
    rw [show 0 + (((p-1:ℕ):ℤ) * 2) = (p:ℤ) - (2-p) by omega] at h'
    exact h'

theorem std_grade (p : ℕ) [Fact p.Prime] (R : Finset I) (Z : Finset X)
    (B : I → X → K) (H : Finset I) :
    Shift (grade p R Z) p (std p R Z B H) := by
  apply diff_grade
  intro i _
  unfold mask
  split
  · exact shift_par _ _ (fun _ => 0) _
  · exact ScalarShift.zero _ _

theorem std_level (p : ℕ) (R : Finset I) (Z : Finset X)
    (B : I → X → K) (H : Finset I) :
    Shift (level R H) (-1) (std p R Z B H) := by
  have h (i : I) : ScalarShift (level R H) 0 (form Z (B i)) :=
    shift_form _ _ _ _ (fun _ _ => rfl)
  apply op_shift
  · intro i hi
    rw [if_pos hi, neg_add_cancel]
    exact h i
  · intro i hi
    rw [if_pos hi]
    have ht : ScalarShift (level R H) (-2) (mask H i : BoolAlg I X K) := by
      unfold mask
      split
      · rename_i hH
        unfold level
        simpa only [if_pos hH] using
          (shift_par (fun k => if k ∈ R then 1 else 0) (fun _ : X => 0)
            (fun k => if k ∈ H then -2 else 0) i (K:=K))
      · exact ScalarShift.zero _ _
    have h' := ht.mul ((h i).pow (p-1))
    simpa only [level,mul_zero,add_zero,show (-1:ℤ)-1 = -2 by rfl] using h'

end
end CubeBasis

/- Rank-one interface. -/
namespace CubeBasis
noncomputable section

def RankOne : Prop :=
  ∀ (I X K : Type) [LinearOrder I] [DecidableEq X] [Fintype I] [Fintype X]
    [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (S : Finset X) (v : X → K) (i : I) (α : K),
    α ≠ 0 → (∀ x ∈ S, v x ≠ 0) →
    ExactLow (grade p {i} S) ((S.card:ℤ) - (p-2:ℤ))
      (block i (form S v) (cn α * form S v ^ (p-1)) : Oper I X K)

end
end CubeBasis

/- Descent through the parameter coordinate hyperplanes. -/
namespace CubeBasis
noncomputable section

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]

def Bounds (D : Oper I X K) (f : Space I X K) : Prop := ∃ g, D g = f

variable {f g : Space I X K} {D E : Oper I X K}

omit [LinearOrder I] in
theorem bounds_zero (D : Oper I X K) : Bounds D 0 := ⟨0,map_zero D⟩

omit [LinearOrder I] in
theorem Bounds.add (hf : Bounds D f) (hg : Bounds D g) : Bounds D (f+g) := by
  obtain ⟨x,rfl⟩ := hf
  obtain ⟨y,rfl⟩ := hg
  exact ⟨x+y,map_add _ _ _⟩

omit [LinearOrder I] in
theorem Bounds.sub (hf : Bounds D f) (hg : Bounds D g) : Bounds D (f-g) := by
  obtain ⟨x,rfl⟩ := hf
  obtain ⟨y,rfl⟩ := hg
  exact ⟨x-y,map_sub _ _ _⟩

omit [LinearOrder I] in
theorem Bounds.smul (hf : Bounds D f) (a : BoolAlg I X K) : Bounds D (a • f) := by
  obtain ⟨x,rfl⟩ := hf
  exact ⟨a • x,map_smul _ _ _⟩

omit [LinearOrder I] in
theorem Bounds.sum {α : Type} {s : Finset α} {F : α → Space I X K}
    (h : ∀ i ∈ s, Bounds D (F i)) : Bounds D (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact bounds_zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

omit [LinearOrder I] in
theorem val_par_add (i : I) (f : Space I X K) (S T m) :
    valAt ((par i : BoolAlg I X K) • f) S T (m+Finsupp.single i 1) = valAt f S T m := by
  unfold valAt par
  rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, SqFreeAlg.smul_coeff,
    add_comm m, MvPolynomial.coeff_X_mul]

omit [LinearOrder I] in
theorem par_cancel (i : I) (h : (par i : BoolAlg I X K) • f = (par i : BoolAlg I X K) • g) : f = g := by
  apply by_val; intro S T m
  rw [← val_par_add i, h, val_par_add]

omit [LinearOrder I] in
theorem par_zero (i : I) (h : (par i : BoolAlg I X K) • f = 0) : f = 0 :=
  par_cancel i (h.trans (smul_zero _).symm)

variable [Fintype I]

def idx (i : I) : Weight I X :=
  wt (fun _ => 0) (fun _ => 0) (fun k => if k = i then 1 else 0)

omit [DecidableEq X] in
@[simp] theorem idx_apply (i : I) (S : Finset I) (T : Finset X) (m : I →₀ ℕ) :
    idx i S T m = (m i:ℤ) := by
  simp [idx,wt,mul_ite]

def face (i : I) (f : Space I X K) := piece (idx i) 0 f

theorem face_par (i : I) (f : Space I X K) : face i ((par i : BoolAlg I X K) • f) = 0 := by
  apply by_val; intro S T m
  simp [face,val_piece,val_par,Finsupp.mem_support_iff]
  exact fun h hn => (hn h).elim

theorem face_other {i k : I} (h : k ≠ i) (f : Space I X K) :
    face i ((par k : BoolAlg I X K) • f) = (par k : BoolAlg I X K) • face i f := by
  apply by_val; intro S T m
  simp [face,val_piece,val_par,h]
  split_ifs <;> simp_all

theorem face_kernel {i : I} (h : face i f = 0) :
    ∃ g : Space I X K, (par i : BoolAlg I X K) • g = f := by
  let g : Space I X K := fun S => ⟨fun T =>
    MvPolynomial.divMonomial ((f S).coeff T) (Finsupp.single i 1)⟩
  refine ⟨g, ?_⟩
  apply by_val; intro S T m
  by_cases hi : m i = 0
  · have hv := congrArg (fun y => valAt y S T m) h
    simpa [face, val_piece, val_par, Finsupp.mem_support_iff, hi] using hv.symm
  · have hle : Finsupp.single i 1 ≤ m := by
      simpa [Finsupp.single_le_iff, Nat.succ_le_iff] using Nat.pos_of_ne_zero hi
    obtain ⟨m',rfl⟩ := exists_add_of_le hle
    rw [add_comm, val_par_add]
    unfold valAt g
    dsimp
    rw [add_comm]

theorem grade_cancel {i : I} {p : ℕ} {R : Finset I} {Z : Finset X} {j : ℤ}
    (h : Layer (grade p R Z) j ((par i : BoolAlg I X K) • f)) :
    Layer (grade p R Z) j f := by
  intro S T m hm
  have hh := h S T (m+Finsupp.single i 1) (by rwa [val_par_add])
  simpa only [grade_apply] using hh

theorem idx_cancel {i : I} {j : ℤ}
    (h : Layer (idx i) j ((par i : BoolAlg I X K) • f)) :
    Layer (idx i) (j-1) f := by
  intro S T m hm
  have hh := h S T (m+Finsupp.single i 1) (by rwa [val_par_add])
  simp [idx_apply] at hh ⊢
  omega

omit [DecidableEq X] in
theorem level_face {R H : Finset I} {i : I} (hi : i ∈ H) {j : ℤ}
    (h : Layer (level R H) j f) :
    Layer (level R (H.erase i)) j (face i f) := by
  intro S T m hm
  rw [face, val_piece] at hm
  split at hm
  · rename_i he
    rw [idx_apply] at he
    rw [← h S T m hm, level_apply, level_apply, ← Finset.sum_erase_add H _ hi, he, add_zero]
  · contradiction

theorem std_idx (p : ℕ) (R : Finset I) (Z : Finset X) (B : I → X → K)
    (H : Finset I) {i : I} (hi : i ∉ H) :
    Shift (idx i) 0 (std p R Z B H) := by
  have hu (k : I) : ScalarShift (idx i) 0 (form Z (B k)) :=
    shift_form _ _ _ _ (fun _ _ => rfl)
  apply op_shift
  · intro k _
    rw [add_zero]
    exact hu k
  · intro k _
    have ht : ScalarShift (idx i) 0 (mask H k : BoolAlg I X K) := by
      unfold mask
      split
      · rename_i hk
        have hki : k ≠ i := fun h => hi (h ▸ hk)
        simpa only [idx,if_neg hki] using
          (shift_par (fun _ => 0) (fun _ : X => 0) (fun a => if a=i then 1 else 0) k (K:=K))
      · exact ScalarShift.zero _ _
    simpa only [mul_zero,add_zero,sub_zero,idx] using ht.mul ((hu k).pow (p-1))

omit [Fintype I] in
theorem std_erase (p : ℕ) (R : Finset I) (Z : Finset X) (B : I → X → K)
    {H : Finset I} (hH : H ⊆ R) {i : I} (hi : i ∈ H) :
    std p R Z B H = std p R Z B (H.erase i) +
      (par i : BoolAlg I X K) • (((form Z (B i) : BoolAlg I X K) ^ (p-1)) • (L i : Oper I X K)) := by
  unfold std diff op
  apply sub_eq_iff_eq_add'.mp
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp only [block,mask,if_pos hi, Finset.notMem_erase, if_false, zero_mul, zero_smul,
      add_zero, add_sub_cancel_left, smul_smul]
  · intro k _ hk
    simp [mask,hk]
  · exact fun h => False.elim (h (hH hi))

theorem std_face [Fintype X] (p : ℕ) (R : Finset I) (Z : Finset X) (B : I → X → K)
    {H : Finset I} (hH : H ⊆ R) {i : I} (hi : i ∈ H) (f : Space I X K) :
    face i (std p R Z B H f) = std p R Z B (H.erase i) (face i f) := by
  have hs := std_idx p R Z B (H.erase i) (Finset.notMem_erase _ _)
  rw [std_erase p R Z B hH hi, LinearMap.add_apply, LinearMap.smul_apply]
  unfold face
  rw [piece_add, show piece (idx i) 0 ((par i : BoolAlg I X K) • _) = 0 from face_par i _,
    add_zero]
  simpa using hs.project 0 f

end
end CubeBasis

/- Descent of exactness and lifting of a hypothetical lowest obstruction. -/
namespace CubeBasis
noncomputable section

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
  [Fintype I] [Fintype X]
  {p : ℕ} [Fact p.Prime] [CharP K p]
  {R H : Finset I} {Z : Finset X} {B : I → X → K} {i : I} {j b l : ℤ}
  {f : Space I X K}

omit [Fact (Nat.Prime p)] [CharP K p] in
theorem std_face_small (hH : H ⊆ R) (hi : i ∈ H) (f : Space I X K) :
    face i (std p R Z B (H.erase i) f) = face i (std p R Z B H f) := by
  rw [std_face p R Z B hH hi]
  exact (std_idx p R Z B (H.erase i) (Finset.notMem_erase _ _)).project 0 f

theorem exact_face_zero (hH : H ⊆ R) (hi : i ∈ H)
    (hE : ExactLow (grade p R Z) b (std p R Z B H)) (hj : j < b-p)
    (hf : Layer (grade p R Z) j f) (h0 : Layer (idx i) 0 f)
    (hc : std p R Z B (H.erase i) f = 0) :
    Bounds (std p R Z B (H.erase i)) f := by
  have hfx : face i f = f := by rw [face,h0.piece,if_pos rfl]
  have hface : face i (std p R Z B H f) = 0 := by
    rw [std_face p R Z B hH hi,hfx,hc]
  obtain ⟨g,hg⟩ := face_kernel hface
  have hg' : Layer (grade p R Z) (j+p) g := grade_cancel (i:=i)
    (by rw [hg]; exact std_grade _ _ _ _ _ hf)
  have hgc : std p R Z B H g = 0 := by
    apply par_zero i
    rw [← map_smul,hg]
    exact diff_twice _ _ _ _ _ _
  obtain ⟨y,hy⟩ := hE (j+p) (by omega) g hg' hgc
  have hfc : std p R Z B H (f - (par i : BoolAlg I X K) • y) = 0 := by
    rw [map_sub,map_smul,hy,hg,sub_self]
  have hyl := (std_grade p R Z B H)
  obtain ⟨y',hy'⟩ := hE j (by omega) (piece (grade p R Z) j (f - (par i : BoolAlg I X K) • y))
    (piece_layer _ _ _) (hyl.cycle hfc j)
  refine ⟨face i y', ?_⟩
  rw [← std_face p R Z B hH hi,hy']
  unfold face at *
  rw [piece_comm, piece_sub, show piece (idx i) 0 ((par i : BoolAlg I X K) • y) = 0 from face_par i y,
    sub_zero,hfx,hf.piece,if_pos rfl]

theorem exact_face (hH : H ⊆ R) (hi : i ∈ H)
    (hE : ExactLow (grade p R Z) b (std p R Z B H)) :
    ExactLow (grade p R Z) (b-p) (std p R Z B (H.erase i)) := by
  intro j hj f hf hc
  have hs := std_idx p R Z B (H.erase i) (Finset.notMem_erase _ _)
  have aux (n : ℕ) (g : Space I X K) (hg : Layer (grade p R Z) j g)
      (hgn : Layer (idx i) n g) (hgc : std p R Z B (H.erase i) g = 0) :
      Bounds (std p R Z B (H.erase i)) g := by
    induction n generalizing g with
    | zero => exact exact_face_zero hH hi hE hj hg (by simpa using hgn) hgc
    | succ n ih =>
      have hface : face i g = 0 := by
        rw [face,hgn.piece,if_neg (by omega)]
      obtain ⟨g',rfl⟩ := face_kernel hface
      have h' := ih g' (grade_cancel hg) (by simpa using idx_cancel hgn)
        (par_zero i (by rw [← map_smul,hgc]))
      exact h'.smul _
  obtain ⟨s,hsf⟩ := finite_pieces (idx i) f
  change Bounds _ _
  rw [hsf]
  apply Bounds.sum
  intro k _
  by_cases hk : 0 ≤ k
  · exact aux k.toNat _ (hf.keep k (idx i))
      (by rw [Int.toNat_of_nonneg hk]; exact piece_layer _ _ _) (hs.cycle hc k)
  · have hz : piece (idx i) k f = 0 := by
      apply by_val; intro S T m
      rw [val_piece, if_neg (by rw [idx_apply];omega),val_zero]
    rw [hz]; exact bounds_zero _

theorem step_down (hH : H ⊆ R) (hi : i ∈ H)
    (hE : ExactLow (grade p R Z) j (std p R Z B H))
    (hf : Layer (grade p R Z) j f) (hl : Layer (level R H) l f)
    (hnb : ¬ Bounds (std p R Z B H) f)
    (ht : ∀ k ∈ H, Bounds (std p R Z B H) ((par k : BoolAlg I X K) • f)) :
    ∃ g : Space I X K, Layer (grade p R Z) (j-p) g ∧
      Layer (level R (H.erase i)) (l-1) g ∧ std p R Z B (H.erase i) g = 0 ∧
      ¬ Bounds (std p R Z B (H.erase i)) g ∧
      ∀ k ∈ H.erase i, Bounds (std p R Z B (H.erase i)) ((par k : BoolAlg I X K) • g) := by
  have hgm (k : I) : Layer (grade p R Z) j ((par k : BoolAlg I X K) • f) := by
    simpa only [grade,face,add_zero] using
      (shift_par (fun a => if a ∈ R then 2-(p:ℤ) else 0)
        (fun x => if x ∈ Z then 2 else 0) (fun _ => 0) k hf)
  have hgl : Layer (level R H) (l-2) ((par i : BoolAlg I X K) • f) := by
    simpa only [level,if_pos hi,sub_eq_add_neg] using
      (shift_par (fun a => if a ∈ R then 1 else 0) (fun _ : X => 0)
        (fun a => if a ∈ H then -2 else 0) i hl)
  have hG := std_grade p R Z B H
  have hL := std_level p R Z B H
  obtain ⟨y,hy,he⟩ := hG.lift (hgm i) (ht i hi)
  let z := piece (level R H) (l-1) y
  have hz : Layer (grade p R Z) (j-p) z := hy.keep _ _
  have hze : std p R Z B H z = (par i : BoolAlg I X K) • f := by
    unfold z
    rw [← hL.project,he,hgl.piece,if_pos (by omega)]
  refine ⟨face i z, hz.keep _ _, level_face hi (piece_layer _ _ _), ?_, ?_, ?_⟩
  · rw [← std_face p R Z B hH hi,hze,face_par]
  · rintro ⟨u,hu⟩
    have hzu : face i (z - std p R Z B H u) = 0 := by
      rw [face,piece_sub,← face,← face,← std_face_small hH hi,hu]
      unfold face
      rw [(piece_layer (idx i) 0 z).piece, if_pos rfl,sub_self]
    obtain ⟨q,hq⟩ := face_kernel hzu
    apply hnb
    refine ⟨q,par_cancel i ?_⟩
    rw [← map_smul,hq,map_sub,hze]
    exact sub_eq_self.mpr (diff_twice _ _ _ _ _ _)
  · intro k hk
    obtain ⟨hki,hkH⟩ := Finset.mem_erase.mp hk
    obtain ⟨u,hu⟩ := ht k hkH
    let a := (par k : BoolAlg I X K) • z - (par i : BoolAlg I X K) • u
    have ha : std p R Z B H a = 0 := by
      unfold a
      rw [map_sub,map_smul,map_smul,hu,hze,smul_comm,sub_self]
    have hp := (Fact.out : p.Prime).pos
    obtain ⟨q,hq⟩ := hE (j-p) (by omega) (piece (grade p R Z) (j-p) a)
      (piece_layer _ _ _) (hG.cycle ha _)
    refine ⟨face i q, ?_⟩
    rw [← std_face p R Z B hH hi,hq]
    have hfa : face i a = (par k : BoolAlg I X K) • face i z := by
      unfold a
      rw [face,piece_sub,← face,← face,face_par,sub_zero,face_other hki]
    rw [face,piece_comm,← face,hfa]
    have hft : Layer (grade p R Z) (j-p) ((par k : BoolAlg I X K) • face i z) := by
      simpa only [grade,face,add_zero] using
        (shift_par (fun a => if a ∈ R then 2-(p:ℤ) else 0)
          (fun x => if x ∈ Z then 2 else 0) (fun _ => 0) k (hz.keep 0 (idx i)))
    rw [hft.piece,if_pos rfl]

end
end CubeBasis

/- No first homology class supported at the parameter origin. -/
namespace CubeBasis
noncomputable section
open Finset

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
  [Fintype I] [Fintype X]
  {p : ℕ} [Fact p.Prime] [CharP K p]
  {R H : Finset I} {Z : Finset X} {B : I → X → K} {i : I} {j b l : ℤ}
  {f : Space I X K} {D : Oper I X K}

theorem descent (hH : H ⊆ R) (hE : ExactLow (grade p R Z) j (std p R Z B H))
    (hf : Layer (grade p R Z) j f) (hl : Layer (level R H) l f)
    (hj : j < (p:ℤ) * H.card) (hl' : l ≤ H.card)
    (ht : ∀ k ∈ H, Bounds (std p R Z B H) ((par k : BoolAlg I X K) • f)) :
    Bounds (std p R Z B H) f := by
  induction H using Finset.induction_on generalizing f j l with
  | empty =>
    have h0 : f = 0 := by
      apply by_val; intro S T m
      rw [val_zero]
      by_contra hn
      have hv := hf S T m hn
      have hw := hl S T m hn
      simp [grade_apply,level_apply] at hj hl' hv hw
      have hsz : ((S ∩ R).card:ℤ) = 0 := by omega
      rw [hsz,zero_mul] at hv
      omega
    rw [h0]
    exact bounds_zero _
  | @insert i H hi ih =>
    by_contra hnb
    have hi' := mem_insert_self i H
    obtain ⟨g,hg,hg',-,hg0,hgt⟩ := step_down hH hi' hE hf hl hnb ht
    have hE' := exact_face hH hi' hE
    rw [erase_insert hi] at hg' hg0 hgt hE'
    rw [card_insert_of_notMem hi,Nat.cast_succ,mul_add,mul_one] at hj
    rw [card_insert_of_notMem hi,Nat.cast_succ] at hl'
    exact hg0 (ih (fun a ha => hH (mem_insert_of_mem ha)) hE' hg hg' (by omega) (by omega) hgt)

omit [Fintype X] [Fact (Nat.Prime p)] [CharP K p] in
theorem par_grade (i : I) (n : ℕ) (hf : Layer (grade p R Z) j f) :
    Layer (grade p R Z) j ((par i : BoolAlg I X K)^n • f) := by
  have h : ScalarShift (grade p R Z) 0 (par i : BoolAlg I X K) :=
    shift_par _ _ (fun _ => 0) _
  simpa only [mul_zero,add_zero] using h.pow n hf

def NilOn (R : Finset I) (w : Weight I X) (b : ℤ) (D : Oper I X K) : Prop :=
  ∀ j < b, ∀ f, Layer w j f → D f = 0 →
    ∀ i ∈ R, ∃ n : ℕ, Bounds D ((par i : BoolAlg I X K)^n • f)

omit [Fintype X] [Fact (Nat.Prime p)] [CharP K p] in
theorem killed (h : NilOn R (grade p R Z) b D) (hj : j < b)
    (hf : Layer (grade p R Z) j f) (hc : D f = 0) (hn : ¬ Bounds D f) (H : Finset I)
    (hH : H ⊆ R) :
    ∃ g : Space I X K, Layer (grade p R Z) j g ∧ D g = 0 ∧ ¬ Bounds D g ∧
      ∀ k ∈ H, Bounds D ((par k : BoolAlg I X K) • g) := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨f,hf,hc,hn,by simp⟩
  | @insert i H hi ih =>
    obtain ⟨g,hg,hgc,hgn,hgk⟩ := ih fun k hk => hH (mem_insert_of_mem hk)
    have he := h j hj g hg hgc i (hH (mem_insert_self _ _))
    let n := Nat.find he
    have hp : 0 < n := by
      by_contra! hn0
      have hb := Nat.find_spec he
      rw [show Nat.find he = 0 by omega,pow_zero,one_smul] at hb
      exact hgn hb
    let c := (par i : BoolAlg I X K) ^ (n-1)
    refine ⟨c • g,par_grade _ _ hg,by rw [map_smul,hgc,smul_zero],
      Nat.find_min he (show n-1 < n by omega), ?_⟩
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · unfold c
      rw [← mul_smul,← pow_succ',Nat.sub_add_cancel hp]
      exact Nat.find_spec he
    · rw [smul_comm]
      exact (hgk k hk).smul c

theorem no_origin (hb : b ≤ (p:ℤ) * R.card)
    (h : NilOn R (grade p R Z) b (std p R Z B R)) :
    ExactLow (grade p R Z) b (std p R Z B R) := by
  classical
  let D := std p R Z B R
  let w := grade p R Z
  let A := {j : ℤ | j < b ∧ ∃ f : Space I X K, Layer w j f ∧ D f = 0 ∧ ¬ Bounds D f}
  have hA : BddBelow A := by
    refine ⟨(R.card:ℤ) * (2-(p:ℤ)), ?_⟩
    rintro j ⟨-,f,hf,-,hn⟩
    by_contra! hj
    have h0 : f = 0 := by
      apply by_val; intro S T m
      rw [val_zero]
      by_contra hv
      exact hj.not_ge ((grade_lb p R Z S T m).trans_eq (hf S T m hv))
    exact hn (h0.symm ▸ bounds_zero D)
  intro j hj f hf hc
  change Bounds D f
  by_contra hn
  have hne : A.Nonempty := ⟨j,hj,f,hf,hc,hn⟩
  obtain ⟨hm,x,hx,hxc,hxn⟩ := Int.csInf_mem hne hA
  have hE : ExactLow w (sInf A) D := by
    intro j' hj' y hy hyc
    by_contra hy'
    exact hj'.not_ge (csInf_le hA (show j' ∈ A from ⟨hj'.trans hm,y,hy,hyc,hy'⟩))
  obtain ⟨g,hg,hgc,hgn,hgk⟩ := killed h hm hx hxc hxn R (Finset.Subset.refl _)
  apply hgn
  obtain ⟨s,hs⟩ := finite_pieces (level R R) g
  rw [hs]
  apply Bounds.sum
  intro k _
  by_cases hk : k ≤ (R.card:ℤ)
  · apply descent (Finset.Subset.refl _) hE (hg.keep k _) (piece_layer _ _ _) (hm.trans_le hb) hk
    intro i hi
    have hp : ScalarShift (level R R) (-2) (par i : BoolAlg I X K) := by
      simpa only [level,if_pos hi] using shift_par (fun a => if a∈R then 1 else 0)
        (fun _ : X => 0) (fun a => if a∈R then -2 else 0) i (K:=K)
    have hpt : Shift (level R R) (-2) ((par i : BoolAlg I X K) • (1:Oper I X K)) := by
      simpa only [add_zero] using hp.act (Shift.one _)
    have hproj : (par i : BoolAlg I X K) • piece (level R R) k g =
        piece (level R R) (k + -2) ((par i : BoolAlg I X K) • g) :=
      (hpt.project k g).symm
    rw [hproj]
    obtain ⟨u,hu⟩ := hgk i hi
    refine ⟨piece (level R R) (k-1) u, ?_⟩
    rw [← (std_level p R Z B R).project, hu, show k-1 + -1 = k + -2 by omega]
  · have hz : piece (level R R) k g = 0 := by
      apply by_val; intro S T m
      have ne : level R R S T m ≠ k := fun h => hk (h.ge.trans (level_ub R R S T m))
      rw [val_piece,if_neg ne,val_zero]
    rw [hz]; exact bounds_zero _

end
end CubeBasis

/- The local-to-global step over the parameter ring. -/
namespace CubeBasis
noncomputable section
open MvPolynomial

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
variable {D : Oper I X K} {f : Space I X K}

def Kills (D : Oper I X K) (α : I → K) (f : Space I X K) : Prop :=
  ∃ r : Params I K, MvPolynomial.aeval α r ≠ 0 ∧ Bounds D (r • f)

omit [LinearOrder I] in
theorem act_eq (r : Params I K) (f : Space I X K) :
    (algebraMap (Params I K) (BoolAlg I X K) r) • f = r • f := by
  funext S
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,Algebra.smul_def]

omit [LinearOrder I] in
theorem Bounds.poly (h : Bounds D f) (r : Params I K) : Bounds D (r • f) := by
  rw [← act_eq]
  exact h.smul _

def killsIdeal (D : Oper I X K) (f : Space I X K) : Ideal (Params I K) where
  carrier := {r | Bounds D (r • f)}
  add_mem' := by
    intro a b ha hb
    change Bounds D ((a+b) • f)
    rw [add_smul]
    exact Bounds.add ha hb
  zero_mem' := by
    change Bounds D ((0:Params I K) • f)
    rw [zero_smul]
    exact bounds_zero _
  smul_mem' := by
    intro a b hb
    change Bounds D ((a*b) • f)
    rw [mul_smul]
    exact Bounds.poly hb _

omit [LinearOrder I] in
theorem local_nil [Fintype I] [IsAlgClosed K] {i : I} (h : ∀ α : I → K, α i ≠ 0 → Kills D α f) :
    ∃ n : ℕ, Bounds D ((par i : BoolAlg I X K)^n • f) := by
  have hx : MvPolynomial.X i ∈ (killsIdeal D f).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=K),mem_vanishingIdeal_iff]
    intro α hα
    rw [aeval_X]
    by_contra hi
    obtain ⟨r,hr,hb⟩ := h α hi
    exact hr ((mem_zeroLocus_iff.mp hα) r hb)
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hx
  refine ⟨n,?_⟩
  unfold par
  rw [← map_pow,act_eq]
  exact hn

variable [Fintype I] [Fintype X]

def slot (S : Finset I) (T : Finset X) : Space I X K :=
  fun S' => ⟨fun T' => if S = S' ∧ T = T' then 1 else 0⟩

theorem expand (f : Space I X K) :
    f = ∑ S, ∑ T, ((f S).coeff T) • (slot S T : Space I X K) := by
  apply by_val; intro S T m
  rw [val_sum,Finset.sum_eq_single S]
  · rw [val_sum,Finset.sum_eq_single T]
    · simp [valAt,slot]
    · intro U _ h
      simp [valAt,slot,h]
    · simp
  · intro U _ h
    rw [val_sum]
    exact Finset.sum_eq_zero fun V _ => by simp [valAt,slot,h]
  · simp

theorem krull (h : ∀ n : ℕ, ∃ g : Space I X K, ∀ S T m, Finsupp.degree m < n →
    valAt (f - D g) S T m = 0) : Kills D 0 f := by
  let N := LinearMap.range (D.restrictScalars (Params I K))
  let q := N.mkQ
  let J := idealOfVars I K
  have hq : q f ∈ (⨅ n : ℕ, J ^ n • ⊤ : Submodule (Params I K) (Space I X K ⧸ N)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨g,hg⟩ := h n
    have hzero : q (D g) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).mpr ⟨g,rfl⟩
    rw [← sub_zero (q f),← hzero,← map_sub,expand (f-D g),map_sum]
    apply Submodule.sum_mem
    intro S _
    rw [map_sum]
    apply Submodule.sum_mem
    intro T _
    rw [map_smul]
    apply Submodule.smul_mem_smul
    · exact (mem_pow_idealOfVars_iff' n _).mpr (hg S T)
    · exact Submodule.mem_top
  obtain ⟨r,hr⟩ := (J.mem_iInf_smul_pow_eq_bot_iff (q f)).mp hq
  have hv : aeval (0:I → K) (r:Params I K) = 0 := by
    have hle : J ≤ RingHom.ker (aeval (0:I → K) : Params I K →ₐ[K] K).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (show aeval (0:I → K) (MvPolynomial.X i : Params I K) = 0 by simp)
    exact hle r.property
  refine ⟨1-(r:Params I K),by rw [map_sub,map_one,hv,sub_zero];exact one_ne_zero,?_⟩
  change (1-(r:Params I K)) • f ∈ N
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change q _ = 0
  rw [map_smul,sub_smul,one_smul,hr,sub_self]

end
end CubeBasis

/- Move a fiber to the parameter origin. -/
namespace CubeBasis
noncomputable section
open MvPolynomial

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]

def move (a : I → K) : Params I K →ₐ[K] Params I K :=
  aeval fun i => MvPolynomial.X i + C (a i)

omit [LinearOrder I] in
theorem move_cancel (a : I → K) (r : Params I K) : move (-a) (move a r) = r := by
  have h : (move (-a)).comp (move a) = AlgHom.id K (Params I K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [move, algebraMap_eq]
  exact congrArg (fun g => g r) h

omit [LinearOrder I] in
theorem move_eval (a : I → K) (r : Params I K) :
    aeval a (move (-a) r) = aeval (0:I → K) r := by
  have h : (aeval a : Params I K →ₐ[K] K).comp (move (-a)) = aeval (0:I → K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [move]
  exact congrArg (fun g => g r) h

def moveB (a : I → K) : BoolAlg I X K →+* BoolAlg I X K where
  toFun f := ⟨fun T => move a (f.coeff T)⟩
  map_one' := by
    apply SqFreeAlg.ext; intro T
    change move a ((1:BoolAlg I X K).coeff _) = _
    rw [SqFreeAlg.one_coeff]
    split <;> simp
  map_zero' := by
    apply SqFreeAlg.ext; intro T
    exact map_zero _
  map_add' := by
    intro f g; apply SqFreeAlg.ext; intro T
    exact map_add _ _ _
  map_mul' := by
    intro f g; apply SqFreeAlg.ext; intro T
    change move a ((f*g).coeff T) = ∑ U ∈ T.powerset, move a (f.coeff U) * move a (g.coeff (T \ U))
    simp [SqFreeAlg.mul_coeff, map_sum]

def moveF (a : I → K) (f : Space I X K) : Space I X K := fun S => moveB a (f S)

omit [LinearOrder I] in
theorem moveB_alg (a : I → K) (r : Params I K) :
    moveB a (algebraMap _ (BoolAlg I X K) r) = algebraMap _ _ (move a r) := by
  apply SqFreeAlg.ext; intro T
  change move a ((algebraMap _ (BoolAlg I X K) r).coeff T) = _
  rw [SqFreeAlg.algebraMap_coeff,SqFreeAlg.algebraMap_coeff]
  split <;> simp

omit [LinearOrder I] in
theorem move_form (a : I → K) (Z : Finset X) (b : X → K) :
    moveB a (form Z b) = form Z b := by
  have hX (x : X) : moveB a (SqFreeAlg.X x) = (SqFreeAlg.X x : BoolAlg I X K) := by
    apply SqFreeAlg.ext; intro T
    change move a ((SqFreeAlg.X x : BoolAlg I X K).coeff T) = _
    rw [SqFreeAlg.X_coeff]
    split <;> simp
  have hcn (v : K) : moveB a (cn v) = (cn v : BoolAlg I X K) := by
    rw [cn,moveB_alg]
    simp [move]
  simp [form, hcn, hX]

theorem move_block (a : I → K) (i : I) (u v : BoolAlg I X K) (f : Space I X K) (S : Finset I) :
    moveB a (block i u v f S) = block i (moveB a u) (moveB a v) (moveF a f) S := by
  by_cases hi : i ∈ S <;>
    simp [block,LinearMap.smul_apply,Pi.smul_apply,L_apply,Q_apply,moveF,hi,sg]

theorem move_diff (a : I → K) (p : ℕ) (R : Finset I) (Z : Finset X)
    (B : I → X → K) (t : I → BoolAlg I X K) (f : Space I X K) :
    moveF a (diff p R Z B t f) =
      diff p R Z B (fun i => moveB a (t i)) (moveF a f) := by
  funext S
  change moveB a (diff p R Z B t f S) = _
  unfold diff op
  rw [LinearMap.sum_apply,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [move_block,map_mul,map_pow,move_form]

theorem move_grade [Fintype I] {p : ℕ} {R : Finset I} {Z : Finset X}
    {f : Space I X K} {j : ℤ} (a : I → K) (h : Layer (grade p R Z) j f) :
    Layer (grade p R Z) j (moveF a f) := by
  intro S T m hm
  by_contra he
  have ht : (f S).coeff T = 0 := by
    apply MvPolynomial.ext; intro n
    rw [coeff_zero]
    by_contra hn
    exact he (by simpa only [grade_apply] using h S T n hn)
  apply hm
  change MvPolynomial.coeff m (move a ((f S).coeff T)) = 0
  rw [ht,map_zero,coeff_zero]

omit [LinearOrder I] in
theorem move_smul (a : I → K) (r : Params I K) (f : Space I X K) :
    moveF a (r • f) = (move a r) • moveF a f := by
  rw [← act_eq, ← act_eq]
  funext S
  simp [moveF,moveB_alg]

omit [LinearOrder I] in
theorem moveF_cancel (a : I → K) (f : Space I X K) : moveF (-a) (moveF a f) = f := by
  funext S
  apply SqFreeAlg.ext; intro T
  exact move_cancel a _

theorem move_kills {a : I → K} {p : ℕ} {R : Finset I} {Z : Finset X}
    {B : I → X → K} {t : I → BoolAlg I X K} {f : Space I X K}
    (h : Kills (diff p R Z B (fun i => moveB a (t i))) 0 (moveF a f)) :
    Kills (diff p R Z B t) a f := by
  obtain ⟨r,hr,g,hg⟩ := h
  refine ⟨move (-a) r,by rwa [move_eval],moveF (-a) g,?_⟩
  have ht : (fun i => moveB (-a) (moveB a (t i))) = t := by
    funext i; apply SqFreeAlg.ext; intro T; exact move_cancel a _
  have he := congrArg (moveF (-a)) hg
  rw [move_diff,ht,move_smul,moveF_cancel] at he
  exact he

theorem std_all (p : ℕ) (R : Finset I) (Z : Finset X) (B : I → X → K) :
    std p R Z B R = diff p R Z B par := by
  apply Finset.sum_congr rfl
  intro i hi
  simp only [mask, if_pos hi]

omit [LinearOrder I] in
theorem move_par (a : I → K) (i : I) :
    moveB a (par i) = (par i + cn (a i) : BoolAlg I X K) := by
  rw [par,moveB_alg]
  simp [move,cn]

end
end CubeBasis

/- Change of direction, by elementary operations in the exterior algebra. -/
namespace CubeBasis
noncomputable section

variable {A I : Type} [CommRing A] [LinearOrder I]

def quo (p : ℕ) (a b c : A) :=
  c * ∑ k ∈ Finset.range (p-1), (a+c*b)^k * a^(p-1-1-k)

theorem quo_b (p : ℕ) (a b c : A) :
    quo p a b c * b = (a+c*b)^(p-1)-a^(p-1) := by
  have h := geom_sum₂_mul (a+c*b) a (p-1)
  rw [add_sub_cancel_left] at h
  unfold quo
  rw [← h]
  ring

theorem quo_v (p : ℕ) [Fact p.Prime] [CharP A p] (a b c : A) :
    quo p a b c * (a+c*b) = c^p * b^(p-1) - c * a^(p-1) := by
  have aux (x y z : Polynomial A) :
      quo p x y z * (x+z*y) * y = (z^p*y^(p-1)-z*x^(p-1))*y := by
    have hpow (w : Polynomial A) : w^(p-1)*w=w^p := by
      rw [← pow_succ,Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    rw [mul_right_comm, quo_b, sub_mul, hpow, add_pow_char, mul_pow]
    have hx := hpow x
    have hy := hpow y
    rw [← hx, ← hy]
    ring
  have hx : quo p (Polynomial.C a) Polynomial.X (Polynomial.C c) *
      (Polynomial.C a+Polynomial.C c * Polynomial.X) =
      Polynomial.C c^p*Polynomial.X^(p-1)-Polynomial.C c*Polynomial.C a^(p-1) := by
    apply Polynomial.ext
    intro n
    have h := congrArg (fun v : Polynomial A => v.coeff (n+1))
      (aux (Polynomial.C a) Polynomial.X (Polynomial.C c))
    simpa using h
  have he := congrArg (Polynomial.evalRingHom b) hx
  simpa [quo,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_pow,Polynomial.eval_sub] using he

theorem op_diff {R : Finset I} {u w u' w' : I → A} {i j : I} (hi : i ∈ R) (hj : j ∈ R)
    (a b c : A)
    (hu : ∀ k ∈ R, u' k = u k + if k = i then a else 0)
    (hw : ∀ k ∈ R, w' k = w k + (if k = i then b else 0) + (if k = j then c else 0)) :
    op R u' w' = op R u w + a • Q i + b • L i + c • L j := by
  have h (k : I) (hk : k ∈ R) :
      block k (u' k) (w' k) = block k (u k) (w k) +
      (if k = i then a • Q k else 0) + (if k = i then b • L k else 0) +
      (if k = j then c • L k else 0) := by
    rw [hu k hk,hw k hk]
    unfold block
    split_ifs <;> simp only [add_smul, zero_smul] <;> abel
  unfold op
  rw [Finset.sum_congr rfl h]
  simp [Finset.sum_add_distrib,hi,hj]

def universal (p : ℕ) (R : Finset I) (u t : I → A) :=
  op R u (fun k => t k * (u k)^(p-1))

theorem single_shear (p : ℕ) [Fact p.Prime] [CharP A p]
    {i j : I} (hne : i ≠ j) {R : Finset I} (hi : i ∈ R) (hj : j ∈ R)
    {u t u' t' : I → A} (c : A)
    (hu : ∀ k ∈ R, u' k = u k + if k = i then c*u j else 0)
    (ht : ∀ k ∈ R, t' k = t k - if k = j then c^p*t i else 0) :
    let T := twist (L i) (L j) (-(t i * quo p (u i) (u j) c)) *
      twist (L j) (Q i) c
    T * universal p R u t = universal p R u' t' * T := by
  let w := fun k => t k * (u k)^(p-1)
  let w' := fun k => t' k * (u' k)^(p-1)
  let d := op R u w
  let d' := d + (c*u j) • Q i - (c*w i) • L j
  have h₁ : twist (L j) (Q i) c * d = d' * twist (L j) (Q i) c := by
    exact intertwine c ((op_L R u w j).trans (if_pos hj)) ((op_Q R u w i).trans (if_pos hi))
      (LL _) (QQ _) (LQ' hne.symm)
  have hdi : d' * L i + L i * d' = (u i+c*u j) • (1:ExtEnd I A) := by
    calc
      _ = (d * L i + L i * d) + (c*u j) • (L i*Q i + Q i*L i) -
          (c*w i) • (L j*L i + L i*L j) := by
            simp only [d',sub_mul,add_mul,mul_sub,mul_add,mul_smul_comm,smul_mul_assoc,smul_add]
            abel
      _ = _ := by
            rw [show d * L i + L i * d = u i • 1 from (op_L R u w i).trans (if_pos hi),
              LQ,LL' hne.symm,smul_zero,sub_zero,add_smul]
  have hdj : d' * L j + L j * d' = u j • (1:ExtEnd I A) := by
    calc
      _ = (d * L j + L j * d) + (c*u j) • (L j*Q i + Q i*L j) -
          (c*w i) • (L j*L j + L j*L j) := by
            simp only [d',sub_mul,add_mul,mul_sub,mul_add,mul_smul_comm,smul_mul_assoc,smul_add]
            abel
      _ = _ := by
            rw [LQ' hne.symm,LL,add_zero,smul_zero,smul_zero,add_zero,sub_zero]
            exact (op_L R u w j).trans (if_pos hj)
  let r := -(t i * quo p (u i) (u j) c)
  have h₂ := intertwine r hdi hdj (LL _) (LL _) (LL' hne)
  have hh : op R u' w' = d' + (r*(u i+c*u j)) • L j - (r*u j) • L i := by
    have hw (k : I) (hk : k ∈ R) :
        w' k = w k + (if k=i then -(r*u j) else 0) +
          (if k=j then r*(u i+c*u j)-c*w i else 0) := by
      unfold w' w r
      rw [hu k hk,ht k hk]
      by_cases hki : k=i
      · subst k
        simp only [if_true,if_neg hne,sub_zero,add_zero]
        rw [neg_mul,neg_neg,mul_assoc (t i), quo_b]
        ring
      by_cases hkj : k=j
      · subst k
        simp only [if_neg hne.symm,if_true,add_zero]
        rw [neg_mul,mul_assoc (t i),quo_v]
        ring
      simp [hki,hkj]
    rw [op_diff hi hj _ _ _ hu hw]
    apply LinearMap.ext; intro f; funext S
    simp only [d',d,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,neg_mul]
    abel
  change (twist (L i) (L j) r * twist (L j) (Q i) c) * d = op R u' w' * _
  rw [mul_assoc, h₁, ← mul_assoc, h₂, ← hh, mul_assoc]

end
end CubeBasis

/- Transport of local exactness under the elementary operations. -/
namespace CubeBasis
noncomputable section

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K] [Fintype I]

def GoodHere (w : Weight I X) (j : ℤ) (D : Oper I X K) : Prop :=
  ∀ f, Layer w j f → D f = 0 → Kills D 0 f

omit [Fintype I] [LinearOrder I] in
theorem transport {w : Weight I X} {j : ℤ} {T U D E : Oper I X K}
    (h1 : U*T=1) (h2 : T*U=1) (hs : Shift w 0 T)
    (he : T*D=E*T) (hE : GoodHere w j E) : GoodHere w j D := by
  intro f hf hc
  have ht : E (T f) = 0 := by rw [← Module.End.mul_apply,← he,Module.End.mul_apply,hc,map_zero]
  obtain ⟨r,hr,g,hg⟩ := hE (T f) (by simpa only [add_zero] using hs hf) ht
  have h' : D*U = U*E := by
    calc
      _ = U*(T*D)*U := by rw [← mul_assoc, h1, one_mul]
      _ = _ := by rw [he, mul_assoc, mul_assoc, h2, mul_one]
  refine ⟨r,hr,U g,?_⟩
  rw [← Module.End.mul_apply,h',Module.End.mul_apply,hg,← act_eq, map_smul,
    ← Module.End.mul_apply,h1,Module.End.one_apply,act_eq]

omit [Fintype I] [LinearOrder I] in
theorem twist_inv' {A : Type} [CommRing A] (a b : ExtEnd I A) (c : A) (haa : a*a=0)
    (hab : a*b+b*a=0) : twist a b c * twist a b (-c) = 1 := by
  simpa using twist_inv a b (-c) haa hab

omit [Fintype I] [LinearOrder I] in
theorem shift_quo {w : Weight I X} {a b c : BoolAlg I X K}
    (p : ℕ) [Fact p.Prime] (ha : ScalarShift w 2 a)
    (hb : ScalarShift w 2 b) (hc : ScalarShift w 0 c) :
    ScalarShift w (2*((p:ℤ)-2)) (quo p a b c) := by
  have hv : ScalarShift w 2 (a+c*b) := ha.add (by simpa using hc.mul hb)
  unfold quo
  rw [← zero_add (2*((p:ℤ)-2))]
  apply hc.mul
  apply ScalarShift.sum
  intro k hk
  have hp := (Fact.out : p.Prime).two_le
  have hk' := Finset.mem_range.mp hk
  have hh := (hv.pow k).mul (ha.pow (p-1-1-k))
  rw [show (k:ℤ)*2+((p-1-1-k:ℕ):ℤ)*2 = 2*((p:ℤ)-2) by omega] at hh
  exact hh

variable {p : ℕ} [Fact p.Prime] [CharP K p]
  {R : Finset I} {Z : Finset X} {B B' : I → X → K}
  {i k : I} {j : ℤ} {t t' : I → BoolAlg I X K}

theorem transport_row (hne : i ≠ k) (hi : i ∈ R) (hk : k ∈ R) (c : K)
    (ht0 : ScalarShift (grade p R Z) 0 (t i))
    (hu : ∀ r ∈ R, B' r = B r + if r = i then c • B k else 0)
    (ht : ∀ r ∈ R, t' r = t r - if r = k then cn c ^ p * t i else 0)
    (h : GoodHere (grade p R Z) j (diff p R Z B' t')) :
    GoodHere (grade p R Z) j (diff p R Z B t) := by
  let u := fun r => (form Z (B r) : BoolAlg I X K)
  let u' := fun r => (form Z (B' r) : BoolAlg I X K)
  have he (r : I) (hr : r ∈ R) : u' r = u r + if r=i then cn c * u k else 0 := by
    unfold u' u
    rw [hu r hr]
    split
    · rw [form_add,form_smul]
    · rw [add_zero,add_zero]
  have htwi := single_shear p hne hi hk (cn c) he ht
  let v := -(t i * quo p (u i) (u k) (cn c))
  let W := grade p R Z
  have hu' (r : I) : ScalarShift W 2 (u r) := shift_form _ _ _ _ (fun x hx => if_pos hx)
  have hL (r : I) (hr : r ∈ R) : Shift W (2-(p:ℤ)) (L r : Oper I X K) := by
    unfold W grade
    simpa only [if_pos hr] using (shift_L (fun x => if x ∈ R then 2-(p:ℤ) else 0)
      (fun x => if x ∈ Z then 2 else 0) (fun _ => 0) r (K:=K))
  have hQ : Shift W (-(2-(p:ℤ))) (Q i : Oper I X K) := by
    unfold W grade
    simpa only [if_pos hi] using (shift_Q (fun x => if x ∈ R then 2-(p:ℤ) else 0)
      (fun x => if x ∈ Z then 2 else 0) (fun _ => 0) i (K:=K))
  have h₁ : Shift W 0 (twist (L k) (Q i) (cn c) : Oper I X K) := by
    apply (Shift.one W).sub
    simpa only [add_neg_cancel,add_zero] using (shift_cn W c).act ((hL k hk).mul hQ)
  have h₂ : Shift W 0 (twist (L i) (L k) v) := by
    apply (Shift.one W).sub
    have hv := (ht0.mul (shift_quo p (hu' i) (hu' k) (shift_cn W c))).neg
    have ht' := hv.act ((hL i hi).mul (hL k hk))
    rw [show 0+2*((p:ℤ)-2)+(2-p+(2-p))=0 by ring] at ht'
    exact ht'
  apply transport (U:=twist (L k) (Q i) (-(cn c : BoolAlg I X K)) * twist (L i) (L k) (-v))
    _ _ _ htwi h
  · rw [mul_assoc,← mul_assoc (twist _ _ (-v)),twist_inv _ _ _ (LL i) (LL' hne),one_mul,
      twist_inv _ _ _ (LL k) (LQ' hne.symm)]
  · rw [mul_assoc,← mul_assoc (twist _ _ (cn c)),twist_inv' _ _ _ (LL k) (LQ' hne.symm),
      one_mul,twist_inv' _ _ _ (LL i) (LL' hne)]
  · simpa only [add_zero] using h₂.mul h₁

end
end CubeBasis

/- Aligning an arbitrary nonzero parameter with one distinguished row. -/
namespace CubeBasis
noncomputable section
open Finset

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
  [Fintype I] {p : ℕ} [Fact p.Prime] [CharP K p] {R : Finset I}
  {Z : Finset X} {B : I → X → K} {i : I} {a c : I → K} {j : ℤ}

def bend (i : I) (U : Finset I) (c : I → K) (B : I → X → K) (k : I) : X → K :=
  if k = i then B i + ∑ u ∈ U, c u • B u else B k

def adjusted (p : ℕ) (i : I) (U : Finset I) (a c : I → K) (k : I) : BoolAlg I X K :=
  if k ∈ U then par k - cn (c k)^p * par i else par k + cn (a k)

theorem transport_many (hi : i ∈ R) (ha : ∀ k, a k = (c k)^p * a i)
    {U : Finset I} (hU : U ⊆ R.erase i)
    (h : GoodHere (grade p R Z) j (diff p R Z (bend i U c B) (adjusted p i U a c))) :
    GoodHere (grade p R Z) j (diff p R Z B (fun k => par k + cn (a k))) := by
  induction U using Finset.induction_on with
  | empty =>
    have hu : bend i ∅ c B = B := by
      funext k
      by_cases hk : k=i <;> simp [bend,hk]
    have ht : (adjusted p i ∅ a c : I → BoolAlg I X K) = fun k => par k + cn (a k) := by
      funext k
      simp [adjusted]
    rwa [hu,ht] at h
  | @insert k U hk ih =>
    have hu := fun ⦃l⦄ hl => hU (mem_insert_of_mem hl : l ∈ insert k U)
    have hik : i ≠ k := Ne.symm (mem_erase.mp (hU (mem_insert_self k U))).1
    have hkr := (mem_erase.mp (hU (mem_insert_self k U))).2
    have hni : i ∉ U := fun h' => notMem_erase i R (hu h')
    apply ih hu
    apply transport_row hik hi hkr (c k) _ _ _ h
    · rw [adjusted,if_neg hni]
      exact (shift_par _ _ (fun _ => 0) i).add (shift_cn _ _)
    · intro r _
      by_cases hri : r=i
      · subst r
        simp [bend,hik.symm,Finset.sum_insert hk,add_comm,add_left_comm]
      · simp [bend,hri]
    · intro r _
      by_cases hrk : r=k
      · subst r
        simp only [adjusted,mem_insert_self,if_true,if_neg hk,if_neg hni]
        rw [ha k,cn_mul,cn_pow]
        ring
      · simp [adjusted,hrk]

def AtPivot (p : ℕ) (R : Finset I) (Z : Finset X) (B : I → X → K) (j : ℤ) : Prop :=
  ∀ i ∈ R, ∀ (a c : I → K), a i ≠ 0 →
    GoodHere (grade p R Z) j (diff p R Z (bend i (R.erase i) c B)
      (adjusted p i (R.erase i) a c))

theorem pivot_nil [IsAlgClosed K] {b : ℤ} (h : ∀ j < b, AtPivot p R Z B j) :
    NilOn R (grade p R Z) b (std p R Z B R) := by
  rw [std_all]
  intro j hj f hf hfc i hi
  apply local_nil
  intro a hai
  choose c hc using fun k => IsAlgClosed.exists_pow_nat_eq (a k / a i) (Fact.out : p.Prime).pos
  have ha (k) : a k = (c k)^p * a i := by rw [hc,div_mul_cancel₀ _ hai]
  have hh := transport_many hi ha (Finset.Subset.refl _) (h j hj i hi a c hai)
  apply move_kills
  have hc' := congrArg (moveF a) hfc
  rw [move_diff] at hc'
  simp only [move_par] at hc' ⊢
  apply hh _ (move_grade a hf)
  rw [hc']
  funext S
  simp [moveF]

end
end CubeBasis

/- Calculus of the leading terms for a bounded-below weight. -/
namespace CubeBasis
noncomputable section

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]

def Above (w : Weight I X) (j : ℤ) (f : Space I X K) : Prop :=
  ∀ S T m, valAt f S T m ≠ 0 → j ≤ w S T m

def Leads (w : Weight I X) (a : ℤ) (D E : Oper I X K) : Prop :=
  Shift w a E ∧ ∀ ⦃j f⦄, Above w j f → Above w (j+a+1) (D f - E f)

variable {w : Weight I X} {a b k j : ℤ} {f g : Space I X K}
  {D E F G : Oper I X K}

omit [LinearOrder I] [DecidableEq X] in
theorem Above.zero (w : Weight I X) (j : ℤ) : Above w j (0:Space I X K) := by
  simp [Above]

omit [LinearOrder I] [DecidableEq X] in
theorem Above.add (hf : Above w j f) (hg : Above w j g) : Above w j (f+g) := by
  intro S T m h
  by_cases h0 : valAt f S T m = 0
  · exact hg S T m (by simpa [h0] using h)
  exact hf S T m h0

omit [LinearOrder I] [DecidableEq X] in
theorem Above.neg (hf : Above w j f) : Above w j (-f) :=
  fun S T m h => hf S T m (by simpa using h)

omit [LinearOrder I] in
theorem Above.sub (hf : Above w j f) (hg : Above w j g) : Above w j (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

omit [LinearOrder I] in
theorem Above.sum {α : Type} {s : Finset α} {F : α → Space I X K}
    (hF : ∀ i ∈ s, Above w j (F i)) : Above w j (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Above.zero (K:=K) w j)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (by simp)).add (ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)))

omit [LinearOrder I] [DecidableEq X] in
theorem Above.down (hf : Above w j f) (h : k ≤ j) : Above w k f :=
  fun S T m hv => h.trans (hf S T m hv)

omit [DecidableEq X] in
theorem Above.low (hf : Above w j f) (h : k < j) : piece w k f = 0 := by
  apply by_val; intro S T m
  rw [val_piece,val_zero]
  split
  · rename_i hw
    by_contra hn
    exact h.not_ge ((hf S T m hn).trans_eq hw)
  · rfl

omit [DecidableEq X] in
theorem Above.remove (hf : Above w j f) : Above w (j+1) (f-piece w j f) := by
  intro S T m hn
  rw [val_sub,val_piece] at hn
  split at hn
  · exact (hn (sub_self _)).elim
  · rename_i h
    rw [sub_zero] at hn
    have hle := hf S T m hn
    omega

omit [LinearOrder I] [DecidableEq X] in
theorem Layer.above (hf : Layer w j f) : Above w j f :=
  fun S T m hv => (hf S T m hv).ge

variable [Fintype I] [Fintype X]

theorem Shift.above (hD : Shift w a D) (hf : Above w j f) : Above w (j+a) (D f) := by
  obtain ⟨s,hs⟩ := finite_pieces w f
  rw [hs,map_sum]
  apply Above.sum
  intro k _
  rcases lt_or_ge k j with hk | hk
  · rw [hf.low hk,map_zero]
    exact Above.zero _ _
  · exact (hD (piece_layer _ _ _)).above.down (by omega)

omit [Fintype I] [Fintype X] [LinearOrder I] in
theorem Shift.leads (hD : Shift w a D) : Leads w a D D := by
  refine ⟨hD,?_⟩
  intro j f _
  rw [sub_self]
  exact Above.zero _ _

theorem Shift.higher (hD : Shift w a D) (h : b < a) : Leads w b D 0 := by
  refine ⟨Shift.zero _ _,?_⟩
  intro j f hf
  rw [LinearMap.zero_apply,sub_zero]
  exact (hD.above hf).down (by omega)

theorem Leads.above (h : Leads w a D E) (hf : Above w j f) : Above w (j+a) (D f) := by
  rw [← sub_add_cancel (D f) (E f)]
  exact ((h.2 hf).down (by omega)).add (h.1.above hf)

omit [Fintype I] [Fintype X] [LinearOrder I] in
theorem Leads.add (h : Leads w a D E) (h' : Leads w a F G) :
    Leads w a (D+F) (E+G) := by
  refine ⟨h.1.add h'.1,?_⟩
  intro j f hf
  rw [LinearMap.add_apply,LinearMap.add_apply,add_sub_add_comm]
  exact (h.2 hf).add (h'.2 hf)

omit [Fintype I] [Fintype X] [LinearOrder I] in
theorem Leads.sub (h : Leads w a D E) (h' : Leads w a F G) :
    Leads w a (D-F) (E-G) := by
  refine ⟨h.1.sub h'.1,?_⟩
  intro j f hf
  rw [LinearMap.sub_apply,LinearMap.sub_apply,sub_sub_sub_comm]
  exact (h.2 hf).sub (h'.2 hf)

theorem Leads.mul (h : Leads w a D E) (h' : Leads w b F G) :
    Leads w (a+b) (D*F) (E*G) := by
  refine ⟨h.1.mul h'.1,?_⟩
  intro j f hf
  rw [Module.End.mul_apply,Module.End.mul_apply,← sub_add_sub_cancel (D (F f)) (E (F f)),
    ← map_sub]
  exact ((h.2 (h'.above hf)).down (by omega)).add ((h.1.above (h'.2 hf)).down (by omega))

omit [Fintype I] [Fintype X] [LinearOrder I] in
theorem Leads.sum {α : Type} {s : Finset α} {P Q : α → Oper I X K}
    (h : ∀ i ∈ s, Leads w a (P i) (Q i)) :
    Leads w a (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact (Shift.zero _ _).leads
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

def Principal (w : Weight I X) (a : ℤ) (u v : BoolAlg I X K) : Prop :=
  Leads w a (u • (1:Oper I X K)) (v • (1:Oper I X K))

variable {u v r s : BoolAlg I X K}

omit [Fintype I] [Fintype X] [LinearOrder I] in
theorem ScalarShift.principal (h : ScalarShift w a u) : Principal w a u u := by
  unfold Principal
  have ht := h.act (Shift.one w)
  rw [add_zero] at ht
  exact ht.leads

theorem ScalarShift.higher (h : ScalarShift w a u) (hah : b < a) : Principal w b u 0 := by
  unfold Principal
  have ht := h.act (Shift.one w)
  rw [add_zero] at ht
  rw [zero_smul]
  exact ht.higher hah

omit [Fintype I] [Fintype X] [LinearOrder I] in
theorem Principal.add (h : Principal w a u v) (h' : Principal w a r s) :
    Principal w a (u+r) (v+s) := by
  unfold Principal
  rw [add_smul,add_smul]
  exact Leads.add h h'

omit [Fintype I] [Fintype X] [LinearOrder I] in
theorem Principal.sub (h : Principal w a u v) (h' : Principal w a r s) :
    Principal w a (u-r) (v-s) := by
  unfold Principal
  have hd (x y : BoolAlg I X K) :
      (x-y) • (1:Oper I X K) = x • (1:Oper I X K) - y • (1:Oper I X K) := by
    apply LinearMap.ext; intro f; funext S
    simp [sub_mul]
  rw [hd,hd]
  exact Leads.sub h h'

theorem Principal.act (h : Principal w a u v) (h' : Leads w b D E) :
    Leads w (a+b) (u • D) (v • E) := by
  have hh := Leads.mul h h'
  rwa [smul_mul_assoc,smul_mul_assoc,one_mul,one_mul] at hh

theorem Principal.mul (h : Principal w a u v) (h' : Principal w b r s) :
    Principal w (a+b) (u*r) (v*s) := by
  have hh := h.act h'
  rwa [smul_smul,smul_smul] at hh

theorem Principal.pow (h : Principal w a u v) (k : ℕ) :
    Principal w (k*a) (u^k) (v^k) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero,Principal,one_smul]
    exact (Shift.one _).leads
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ]
    exact ih.mul h

end
end CubeBasis

/- Lifting a cycle weight by weight. -/
namespace CubeBasis
noncomputable section

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
  [Fintype I] [Fintype X]
  {w q : Weight I X} {a j k : ℤ} {f : Space I X K} {D E : Oper I X K}

theorem Leads.least_cycle (h : Leads w a D E) (hf : Above w k f) (hc : D f = 0) :
    E (piece w k f) = 0 := by
  have hlo := (h.2 hf).low (k:=k+a) (by omega)
  rw [piece_sub,hc,piece_zero,zero_sub,neg_eq_zero,h.1.project] at hlo
  exact hlo

theorem Leads.step (h : Leads w a D E) (hq : Shift q a E)
    (he : ExactAt q j E)
    (hf : Layer q j f) (hb : Above w k f) (hc : D f = 0) :
    ∃ y, Layer q (j-a) y ∧ Above w (k+1) (f - D y) := by
  have hpiece := hf.keep k w
  obtain ⟨y,hy,hy'⟩ := hq.lift hpiece (he _ hpiece (h.least_cycle hb hc))
  let z := piece w (k-a) y
  have hz : E z = piece w k f := by
    unfold z
    rw [← h.1.project,sub_add_cancel,hy',(piece_layer _ _ _).piece,if_pos rfl]
  have hz' := h.2 (piece_layer w (k-a) y).above
  rw [sub_add_cancel] at hz'
  refine ⟨z,hy.keep _ _,?_⟩
  rw [show f - D z = (f - piece w k f) - (D z - E z) by rw [hz]; abel]
  exact hb.remove.sub hz'

theorem Leads.approximate (h : Leads w a D E) (hq : Shift q a E) (hq' : Shift q a D)
    (hsq : D * D = 0) (he : ExactAt q j E)
    (hf : Layer q j f) (hb : Above w k f) (hc : D f = 0) (t : ℤ) :
    ∃ y, Above w t (f - D y) := by
  have aux (n : ℕ) : ∃ y, Layer q (j-a) y ∧ Above w (k+n) (f-D y) := by
    induction n with
    | zero =>
      refine ⟨0,Layer.zero _ _,?_⟩
      simpa using hb
    | succ n ih =>
      obtain ⟨y,hy,hy'⟩ := ih
      have hg := hq' hy
      rw [sub_add_cancel] at hg
      have hcy : D (f - D y) = 0 := by
        rw [map_sub, hc, ← Module.End.mul_apply,hsq,LinearMap.zero_apply,sub_zero]
      obtain ⟨z,hz,hz'⟩ := h.step hq he (hf.sub hg) hy' hcy
      refine ⟨y+z,hy.add hz,?_⟩
      rw [map_add, ← sub_sub,Nat.cast_succ, ← add_assoc]
      exact hz'
  obtain ⟨y,_,hy⟩ := aux (t-k).toNat
  exact ⟨y,hy.down (by omega)⟩

def ProperParam (w : Weight I X) : Prop :=
  (∃ b : ℤ, ∀ S T m, b ≤ w S T m) ∧
  ∀ n : ℕ, ∃ t : ℤ, ∀ S T m, Finsupp.degree m < n → w S T m < t

theorem Leads.local_exact (h : Leads w a D E) (hw : ProperParam w)
    (hq : Shift q a E) (hq' : Shift q a D) (hsq : D * D = 0)
    (he : ExactAt q j E) : GoodHere q j D := by
  intro f hf hc
  obtain ⟨⟨b,hb⟩,hu⟩ := hw
  apply krull
  intro n
  obtain ⟨t,ht⟩ := hu n
  obtain ⟨g,hg⟩ := h.approximate hq hq' hsq he hf
    (k:=b) (fun S T m _ => hb S T m) hc t
  refine ⟨g,?_⟩
  intro S T m hm
  by_contra hn
  exact (ht S T m hm).not_ge (hg S T m hn)

end
end CubeBasis

/- The local weight singles out the coordinate block on the support of the pivot. -/
namespace CubeBasis
noncomputable section
open Finset

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
  [Fintype I] [Fintype X] {p : ℕ} [Fact p.Prime] [CharP K p]

def we (p : ℕ) (i : I) (k : I) : ℤ := if k = i then 2-p else -(p:ℤ)
def wx (S : Finset X) (x : X) : ℤ := if x ∈ S then 2 else 0
def wtPara (p : ℕ) (i : I) (k : I) : ℤ :=
  if k=i then 2*(p:ℤ)+2 else 2*(p:ℤ)
def localWeight (p : ℕ) (i : I) (S : Finset X) : Weight I X :=
  wt (we p i) (wx S) (wtPara p i)

theorem proper_local (p : ℕ) (i : I) (S : Finset X) : ProperParam (localWeight p i S) := by
  let w := localWeight p i S
  let t := fun z : Finset I × Finset X => w z.1 z.2 0
  obtain ⟨b,hb⟩ := (Set.finite_range t).bddBelow
  refine ⟨⟨b,?_⟩,?_⟩
  · intro U V m
    apply le_trans (hb (show w U V 0 ∈ Set.range t from ⟨(U,V),rfl⟩))
    simp only [w,localWeight,wt,Finsupp.coe_zero,Pi.zero_apply,Nat.cast_zero,zero_mul,
      Finset.sum_const_zero,add_zero]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg (by positivity)
    unfold wtPara
    split <;> omega
  · intro n
    let L := {m : I →₀ ℕ // Finsupp.degree m < n}
    let _ : Finite L := (Finsupp.finite_of_degree_lt n).to_subtype
    let t' := fun z : Finset I × Finset X × L => w z.1 z.2.1 z.2.2.val
    obtain ⟨b',hb'⟩ := (Set.finite_range t').bddAbove
    refine ⟨b'+1,?_⟩
    intro U V m hm
    have hle := hb' (show w U V m ∈ Set.range t' from ⟨(U,V,⟨m,hm⟩),rfl⟩)
    exact lt_of_le_of_lt hle (by omega)

variable {i k : I} {Z S : Finset X} {v : X → K}

omit [LinearOrder I] [Fintype I] [Fintype X] in
theorem form_split (hS : S ⊆ Z) (v : X → K) :
    (form Z v : BoolAlg I X K) = form (Z \ S) v + form S v :=
  (Finset.sum_sdiff hS).symm

omit [LinearOrder I] [Fintype I] [Fintype X] in
theorem form_focus (hS : S ⊆ Z) (hv : ∀ x ∈ Z \ S, v x = 0) :
    (form Z v : BoolAlg I X K) = form S v := by
  rw [form_split hS]
  have h : (form (Z \ S) v : BoolAlg I X K) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [hv x hx,cn_zero,zero_mul]
  rw [h,zero_add]

omit [Fintype X] in
theorem shift_focus (i : I) (p : ℕ) (S : Finset X) (v : X → K) :
    ScalarShift (localWeight p i S) 2 (form S v) :=
  shift_form _ _ _ _ (fun _ h => if_pos h)

theorem principal_rest (i : I) (p : ℕ) (hS : S ⊆ Z) (v : X → K) :
    Principal (localWeight p i S) 0 (form Z v) (form (Z \ S) v) := by
  have hW : ScalarShift (localWeight p i S) 0 (form (Z \ S) v) :=
    shift_form _ _ _ _ (fun _ h => if_neg (Finset.mem_sdiff.mp h).2)
  have h' := hW.principal.add ((shift_focus i p S v).higher (b:=0) (by decide))
  rw [form_split hS]
  rwa [add_zero] at h'

omit [Fact (Nat.Prime p)] [CharP K p] in
theorem principal_pivot (i : I) (S : Finset X) (α : K) :
    Principal (localWeight p i S) 0 (par i + cn α) (cn α) := by
  have hp : ScalarShift (localWeight p i S) (2*(p:ℤ)+2) (par i : BoolAlg I X K) := by
    simpa [localWeight,wtPara] using
      (shift_par (we p i) (wx S) (wtPara p i) i (K:=K))
  have h' := (hp.higher (b:=0) (by omega)).add (shift_cn _ α).principal
  rwa [zero_add] at h'

omit [Fact (Nat.Prime p)] [CharP K p] in
theorem principal_other (h : k ≠ i) (S : Finset X) (c : K) :
    Principal (localWeight p i S) (2*(p:ℤ)) (par k - cn c ^ p * par i) (par k) := by
  have hp : ScalarShift (localWeight p i S) (2*(p:ℤ)+2) (par i : BoolAlg I X K) := by
    simpa [localWeight,wtPara] using
      (shift_par (we p i) (wx S) (wtPara p i) i (K:=K))
  have hq : ScalarShift (localWeight p i S) (2*(p:ℤ)) (par k : BoolAlg I X K) := by
    simpa [localWeight,wtPara,h] using
      (shift_par (we p i) (wx S) (wtPara p i) k (K:=K))
  have h' := hq.principal.sub ((((shift_cn _ c).pow p).mul hp).higher
    (b:=2*(p:ℤ)) (by simp))
  rwa [sub_zero] at h'

end
end CubeBasis

/- The associated graded differential separates into the two prescribed factors. -/
namespace CubeBasis
noncomputable section
open Finset

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
  [Fintype I] [Fintype X] {p : ℕ} [Fact p.Prime] [CharP K p]
  {R : Finset I} {i k : I} {Z S : Finset X} {B : I → X → K}

omit [Fact (Nat.Prime p)] [CharP K p] in
theorem principal_block {e : I → ℤ} {d : X → ℤ} {τ : I → ℤ}
    {u v t s : BoolAlg I X K} {r : ℤ}
    (hu : Principal (wt e d τ) (p+e k) u v)
    (ht : Principal (wt e d τ) r t s)
    (heq : r + ((p-1:ℕ):ℤ)*(p+e k) + e k = p) :
    Leads (wt e d τ) p (block k u (t*u^(p-1))) (block k v (s*v^(p-1))) := by
  apply Leads.add
  · have h := hu.act ((shift_Q e d τ k).leads)
    rwa [add_neg_cancel_right] at h
  · have h := (ht.mul (hu.pow (p-1))).act ((shift_L e d τ k).leads)
    rwa [heq] at h

theorem at_focus (p : ℕ) [Fact p.Prime] [CharP K p] (hS : S ⊆ Z) (v : X → K)
    (hv : ∀ x ∈ Z \ S, v x = 0) (i : I) (α : K) :
    Leads (localWeight p i S) p
      (block i (form Z v) ((par i + cn α) * form Z v ^ (p-1)))
      (block i (form S v) (cn α * form S v ^ (p-1))) := by
  rw [form_focus hS hv]
  apply principal_block (p:=p) _ (principal_pivot (p:=p) i S α)
  · have hp := (Fact.out : p.Prime).two_le
    simp only [we,if_true]
    rw [show (p:ℤ) + (2-p) = 2 by ring]
    omega
  · simp only [we,if_true]
    rw [show (p:ℤ) + (2-p) = 2 by ring]
    exact (shift_focus i p S v).principal

theorem at_other (p : ℕ) [Fact p.Prime] [CharP K p] (hS : S ⊆ Z) (v : X → K) (hi : k ≠ i) (c : K) :
    Leads (localWeight p i S) p
      (block k (form Z v) ((par k - cn c ^ p * par i) * form Z v ^ (p-1)))
      (block k (form (Z \ S) v) (par k * form (Z \ S) v ^ (p-1))) := by
  apply principal_block (p:=p) _ (principal_other (p:=p) hi S c)
  · simp only [we,if_neg hi,add_neg_cancel,mul_zero]
    ring
  · simp only [we,if_neg hi,add_neg_cancel]
    exact principal_rest i p hS v

def oneRow (p : ℕ) (i : I) (S : Finset X) (v : X → K) (α : K) : Oper I X K :=
  block i (form S v) (cn α * form S v ^ (p-1))

def mainPart (p : ℕ) (R : Finset I) (Z S : Finset X) (i : I)
    (B : I → X → K) (v : X → K) (α : K) : Oper I X K :=
  oneRow p i S v α + std p (R.erase i) (Z \ S) B (R.erase i)

theorem leading (p : ℕ) [Fact p.Prime] [CharP K p] (hi : i ∈ R) (hS : S ⊆ Z)
    (a c : I → K)
    (hv : ∀ x ∈ Z \ S, bend i (R.erase i) c B i x = 0) :
    Leads (localWeight p i S) p
      (diff p R Z (bend i (R.erase i) c B) (adjusted p i (R.erase i) a c))
      (mainPart p R Z S i B (bend i (R.erase i) c B i) (a i)) := by
  unfold mainPart oneRow
  rw [std_all]
  unfold diff op
  rw [← Finset.add_sum_erase _ _ hi]
  apply Leads.add
  · simp only [adjusted,if_neg (notMem_erase i R)]
    exact at_focus _ hS _ hv _ _
  · apply Leads.sum
    intro k hk
    have hki := (mem_erase.mp hk).1
    simp only [adjusted, if_pos hk,bend,if_neg hki]
    exact at_other _ hS _ hki _

omit [Fintype X] in
theorem block_grade (p : ℕ) [Fact p.Prime] (hk : k ∈ R)
    {U : Finset X} (hU : U ⊆ Z) (v : X → K) (t : BoolAlg I X K)
    (ht : ScalarShift (grade p R Z) 0 t) :
    Shift (grade p R Z) p (block k (form U v) (t * form U v ^ (p-1))) := by
  have hv : ScalarShift (grade p R Z) 2 (form U v) :=
    shift_form _ _ _ _ (fun _ hx => if_pos (hU hx))
  have hQ := shift_Q (fun l => if l ∈ R then 2-(p:ℤ) else 0)
    (fun x => if x ∈ Z then 2 else 0) (fun _ => 0) k (K:=K)
  have hL := shift_L (fun l => if l ∈ R then 2-(p:ℤ) else 0)
    (fun x => if x ∈ Z then 2 else 0) (fun _ => 0) k (K:=K)
  rw [if_pos hk] at hQ hL
  apply Shift.add
  · have hh := hv.act hQ
    rwa [show 2 + -(2-(p:ℤ)) = p by ring] at hh
  · have hh := (ht.mul (hv.pow (p-1))).act hL
    have hp := (Fact.out : p.Prime).two_le
    rwa [show 0 + ((p-1:ℕ):ℤ)*2 + (2-p) = (p:ℤ) by omega] at hh

omit [Fintype X] in
theorem main_grade (p : ℕ) [Fact p.Prime] (hi : i ∈ R)
    (hS : S ⊆ Z) (B : I → X → K) (v : X → K) (α : K) :
    Shift (grade p R Z) p (mainPart p R Z S i B v α) := by
  unfold mainPart
  rw [std_all]
  apply Shift.add
  · exact block_grade _ hi hS _ _ (shift_cn _ _)
  · apply Shift.sum
    intro k hk
    exact block_grade _ (mem_erase.mp hk).2 sdiff_subset _ _ (shift_par _ _ (fun _ => 0) _)

omit [Fintype X] in
theorem adjusted_grade (p : ℕ) [Fact p.Prime] (R : Finset I)
    (Z : Finset X) (i : I) (B : I → X → K) (a c : I → K) :
    Shift (grade p R Z) p (diff p R Z B (adjusted p i (R.erase i) a c)) := by
  have ht (k : I) : ScalarShift (grade p R Z) 0 (par k : BoolAlg I X K) :=
    shift_par _ _ (fun _ => 0) _
  apply diff_grade
  intro k _
  unfold adjusted
  split
  · rw [sub_eq_add_neg]
    have h := (((shift_cn _ (c k)).pow p).mul (ht i)).neg
    rw [mul_zero,add_zero] at h
    exact (ht k).add h
  · exact (ht k).add (shift_cn _ _)

end
end CubeBasis

/- Tensor reduction interface. -/
namespace CubeBasis
noncomputable section

def TensorStep : Prop :=
  ∀ (I X K : Type) [LinearOrder I] [DecidableEq X] [Fintype I] [Fintype X]
    [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (R : Finset I) (Z S : Finset X) (i : I) (_hi : i ∈ R) (_hS : S ⊆ Z)
    (B : I → X → K) (v : X → K) (α : K) (l r : ℤ),
    let V := (block i (form S v) (cn α * form S v ^ (p-1)) : Oper I X K)
    let H := std p (R.erase i) (Z \ S) B (R.erase i)
    ExactLow (grade p {i} S) l V →
    ExactLow (grade p (R.erase i) (Z \ S)) r H →
    ExactLow (grade p R Z) (l+r) (V+H)

end
end CubeBasis

/- Joint support after removing the support of a shear. -/
namespace CubeBasis
open Finset
noncomputable section
namespace ProjectionStep

variable {I X K : Type} [LinearOrder I] [Field K]
variable {R : Finset I} {i : I} {m : ℕ}

def pivot (R : Finset I) (i : I) (c : I → K) (k : I) : K :=
  if k = i then 1 else if k ∈ R then c k else 0

lemma extend (R : Finset I) (i : I) (c : I → K) (d : Fin m → I → K)
    (hd : LinearIndependent K d) (hz : ∀ j, d j i = 0) :
    LinearIndependent K (Fin.cons (pivot R i c) d : Fin (m+1) → I → K) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero,Fin.cons_succ] at hg
  have h0 : g 0 = 0 := by
    have h := congrFun hg i
    simpa [Finset.sum_apply,hz,pivot] using h
  rw [h0,zero_smul,zero_add] at hg
  intro k
  cases k using Fin.cases with
  | zero => exact h0
  | succ j => exact Fintype.linearIndependent_iff.mp hd (fun j => g j.succ) hg j

lemma at_pivot (hi : i ∈ R) (c : I → K) (B : I → X → K) (x : X) :
    combine R B (pivot R i c) x = (B i + ∑ j ∈ R.erase i, c j • B j) x := by
  unfold combine
  rw [← add_sum_erase _ _ hi]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  · simp [pivot]
  refine sum_congr rfl fun j hj => ?_
  simp [pivot,(mem_erase.mp hj).1,(mem_erase.mp hj).2]

lemma omit_index (hi : i ∈ R) (u : I → K) (hu : u i = 0) (B : I → X → K) (x : X) :
    combine R B u x = combine (R.erase i) B u x := by
  unfold combine
  rw [← add_sum_erase _ _ hi,hu,zero_mul,zero_add]

end ProjectionStep

open ProjectionStep in
theorem rankDrop : RankDrop := by
  classical
  intro I X K _ _ _ _ _ p _ _ R Z B δ h
  constructor
  · have h0 := h 0 (fun _ => 0) (by simp) (by simp)
    simpa [joints] using h0
  intro i hi c S _hs hv m d hd hz
  have hdi (k) : d k i = 0 := hz k i (notMem_erase i R)
  let e : Fin (m+1) → I → K := Fin.cons (pivot R i c) d
  have he (k : Fin (m+1)) (j : I) (hj : j ∉ R) : e k j = 0 := by
    cases k using Fin.cases with
    | zero =>
      have hn : j ≠ i := by rintro rfl; contradiction
      simp [e,pivot,hn,hj]
    | succ k =>
      have hn : j ∉ R.erase i := fun hm => hj (mem_erase.mp hm).2
      simpa only [e,Fin.cons_succ] using hz k j hn
  have hm := h (m+1) e (extend R i c d hd hdi) he
  have sub : joints R Z B e ⊆ S ∪ joints (R.erase i) (Z \ S) B d := by
    intro x hx
    obtain ⟨hxZ,k,hk⟩ := mem_filter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ hxS
    have hx' := mem_sdiff.mpr ⟨hxZ,hxS⟩
    apply mem_union_right
    refine mem_filter.mpr ⟨hx',?_⟩
    cases k using Fin.cases with
    | zero =>
      rw [show e 0 = pivot R i c from Fin.cons_zero _ _,at_pivot hi,hv x hx'] at hk
      contradiction
    | succ k =>
      refine ⟨k,?_⟩
      simpa only [e,Fin.cons_succ,omit_index hi _ (hdi k)] using hk
  have ht := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one] at hm
  omega

end
end CubeBasis

/- Rank-one exactness over the full ring of parameters. -/
/- Derivative and degree truncation on the square-zero algebra. -/
namespace CubeBasis.Vertical
noncomputable section
open Finset SqFreeAlg
variable {X A : Type} [DecidableEq X] [CommRing A]

def der (x : X) : SqFreeAlg X A →+ SqFreeAlg X A where
  toFun f := ⟨fun T => if x ∈ T then 0 else f.coeff (insert x T)⟩
  map_zero' := by apply SqFreeAlg.ext; intro T; simp
  map_add' f g := by apply SqFreeAlg.ext; intro T; by_cases h : x ∈ T <;> simp [h]

lemma der_apply (x : X) (f : SqFreeAlg X A) (T : Finset X) :
    (der x f).coeff T = if x ∈ T then 0 else f.coeff (insert x T) := rfl

lemma der_sq (x : X) (f : SqFreeAlg X A) : der x (der x f) = 0 := by
  apply SqFreeAlg.ext; intro T
  simp [der_apply]

lemma der_own (x : X) (f : SqFreeAlg X A) :
    der x (SqFreeAlg.X x * f) + SqFreeAlg.X x * der x f = f := by
  apply SqFreeAlg.ext; intro T
  by_cases h : x ∈ T
  · simp [der_apply,coeff_X_mul,h]
  · simp [der_apply,coeff_X_mul,h,erase_insert h]

lemma der_other {x y : X} (hne : y ≠ x) (f : SqFreeAlg X A) :
    der x (SqFreeAlg.X y * f) = SqFreeAlg.X y * der x f := by
  apply SqFreeAlg.ext; intro T
  simp [der_apply,coeff_X_mul,mem_erase,hne,hne.symm,erase_insert_of_ne]
  split_ifs <;> simp_all

lemma der_scalar (x : X) (a : A) (f : SqFreeAlg X A) :
    der x ((algebraMap A _ a) * f) = algebraMap A _ a * der x f := by
  rw [← Algebra.smul_def,← Algebra.smul_def]
  apply SqFreeAlg.ext; intro T
  simp [der_apply, mul_ite]

def trunc (S : Finset X) (a : ℕ) : SqFreeAlg X A →+ SqFreeAlg X A where
  toFun f := ⟨fun T => if 2*(T ∩ S).card + a ≤ S.card then f.coeff T else 0⟩
  map_zero' := by apply SqFreeAlg.ext; intro T; simp
  map_add' f g := by apply SqFreeAlg.ext; intro T; dsimp; split <;> simp

lemma trunc_apply (S : Finset X) (a : ℕ) (f : SqFreeAlg X A) (T : Finset X) :
    (trunc S a f).coeff T = if 2*(T ∩ S).card + a ≤ S.card then f.coeff T else 0 := rfl

lemma trunc_x {S : Finset X} {x : X} (hx : x ∈ S) (a : ℕ) (f : SqFreeAlg X A) :
    trunc S a (SqFreeAlg.X x * f) = SqFreeAlg.X x * trunc S (a+2) f := by
  apply SqFreeAlg.ext; intro T
  by_cases h : x ∈ T
  · have e : (T.erase x ∩ S).card + 1 = (T ∩ S).card := by
      have eq : T.erase x ∩ S = (T ∩ S).erase x := by ext; simp
      rw [eq]; exact card_erase_add_one (mem_inter.mpr ⟨h,hx⟩)
    simp only [trunc_apply,coeff_X_mul,if_pos h]
    split_ifs <;> first | rfl | omega
  · simp [trunc_apply,coeff_X_mul,h]

lemma trunc_scalar (S : Finset X) (a : ℕ) (b : A) (f : SqFreeAlg X A) :
    trunc S a (algebraMap A _ b * f) = algebraMap A _ b * trunc S a f := by
  rw [← Algebra.smul_def,← Algebra.smul_def]
  apply SqFreeAlg.ext; intro T
  simp [trunc_apply,mul_ite]

lemma trunc_der {S : Finset X} {x : X} (hx : x ∉ S) (a : ℕ) (f : SqFreeAlg X A) :
    der x (trunc (insert x S) a f) = trunc S (a+1) (der x f) := by
  apply SqFreeAlg.ext; intro T
  by_cases h : x ∈ T
  · simp [trunc_apply,der_apply,h]
  have eq : insert x T ∩ insert x S = insert x (T ∩ S) := by ext; simp; tauto
  simp only [trunc_apply,der_apply,if_neg h,eq,card_insert_of_notMem hx,
    card_insert_of_notMem (show x ∉ T ∩ S from fun he => hx (mem_inter.mp he).2)]
  split_ifs <;> first | rfl | omega

end
end CubeBasis.Vertical

/- Splitting off one active coordinate. -/
namespace CubeBasis.Vertical
noncomputable section
open Finset SqFreeAlg
variable {I X K : Type} [DecidableEq X] [Field K]
variable {S : Finset X} {x : X} {v : X → K}

lemma der_pow (hx : x ∉ S) (n : ℕ) (f : BoolAlg I X K) :
    der x (form S v ^ n * f) = form S v ^ n * der x f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    unfold form cn at *
    rw [sum_mul,sum_mul (s := S) _ ( _ * der x f),map_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [mul_assoc,mul_assoc,der_scalar,der_other (show y ≠ x from by rintro rfl; contradiction),ih]

lemma trunc_pow (S : Finset X) (a n : ℕ) (f : BoolAlg I X K) :
    trunc S a (form S v ^ n * f) = form S v ^ n * trunc S (a+2*n) f := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    unfold form cn at *
    rw [sum_mul,sum_mul (s := S) _ (_ * trunc S _ f),map_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [mul_assoc,mul_assoc,trunc_scalar,trunc_x hy,ih]
    rw [show a+2+2*n = a+2*(n+1) by omega]

lemma lin_pow {A : Type} [CommRing A] (u c : A) {z : A} (hz : z*z=0) (n : ℕ) :
    (u + c*z)^(n+1) = u^(n+1) + (n+1:A)*c*z*u^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),ih,Nat.cast_succ]
    have h : z^2 = 0 := by rw [sq,hz]
    ring_nf
    simp [h]

lemma peel (hx : x ∉ S) :
    (form (insert x S) v : BoolAlg I X K) = form S v + cn (v x) * SqFreeAlg.X x := by
  rw [form,sum_insert hx,add_comm]; rfl

lemma get_lower {A : Type} [CommRing A] (u c : A) {z : A} (hz : z*z = 0) (n : ℕ) :
    (u+c*z)^(n+1) ∣ u^(n+2) := by
  have h := lin_pow (u+c*z) (-c) hz (n+1)
  rw [show u+c*z + -c*z = u by ring] at h
  refine ⟨u+c*z + ((n+1:ℕ)+1:A)*(-c)*z,?_⟩
  rw [h,pow_succ _ (n+1)]
  push_cast
  ring

lemma der_formula (hx : x ∉ S) (n : ℕ) (f : BoolAlg I X K) (h : der x f = 0) :
    der x (form (insert x S) v ^ (n+1) * f) =
      cn (((n:K)+1)*v x) * (form S v ^ n * f) := by
  have e : der x (SqFreeAlg.X x * f) = f := by simpa [h] using der_own x f
  have hcn : ((n:BoolAlg I X K)+1) * cn (v x) = cn (((n:K)+1)*v x) := by
    simp [cn]
  rw [peel hx,lin_pow _ _ (X_mul_X _),add_mul,map_add,der_pow hx,h,mul_zero,zero_add,hcn]
  rw [show cn (((n:K)+1)*v x) * SqFreeAlg.X x * form S v ^ n * f =
      cn (((n:K)+1)*v x) * (form S v ^ n * (SqFreeAlg.X x * f)) by ring]
  unfold cn
  rw [der_scalar,der_pow hx,e]

end
end CubeBasis.Vertical

/- An elementary characteristic-p Lefschetz calculation. -/
namespace CubeBasis.Vertical
noncomputable section
open Finset SqFreeAlg
variable {I X K : Type} [DecidableEq X] [Field K]
variable {S : Finset X} {x : X} {v : X → K}

lemma cn_inv (a : K) (ha : a ≠ 0) (f : BoolAlg I X K) :
    cn a * (cn a⁻¹ * f) = f := by
  rw [← mul_assoc]; unfold cn
  rw [← map_mul,← map_mul,mul_inv_cancel₀ ha,map_one,map_one,one_mul]

lemma cn_cancel (a : K) (ha : a ≠ 0) (f : BoolAlg I X K)
    (h : cn a * f = 0) : f = 0 := by
  have e := cn_inv a ha f
  rw [mul_left_comm,h,mul_zero] at e
  exact e.symm

lemma match_der (hx : x ∉ S) (b : ℕ) (h : ((b:K)+1)*v x ≠ 0)
    (f z : BoolAlg I X K) (hz : form S v ^ b * z = der x f) :
    ∃ y : BoolAlg I X K, der x (form (insert x S) v ^ (b+1) * y) = der x f := by
  let k := ((b:K)+1)*v x
  let w := der x (SqFreeAlg.X x * z)
  have hw : der x w = 0 := der_sq _ _
  have e : form S v ^ b * w = der x f := by
    unfold w
    rw [← der_pow hx,mul_left_comm,hz]
    simpa [der_sq] using der_own x (der x f)
  have dz : der x (cn k⁻¹ * w) = 0 := by
    unfold cn
    rw [der_scalar,hw,mul_zero]
  refine ⟨cn k⁻¹ * w,?_⟩
  rw [der_formula hx b _ dz,mul_left_comm (form S v ^ b),e,cn_inv _ h]

lemma trim_down (hx : x ∉ S) (a : ℕ) (f : BoolAlg I X K)
    (h : trunc (insert x S) (a+1) f = f) :
    trunc S a f = f := by
  apply SqFreeAlg.ext
  intro T
  rw [trunc_apply]
  split
  · rfl
  · rename_i hbad
    have he := card_le_card (show T ∩ S ⊆ T ∩ insert x S from
        inter_subset_inter (Subset.refl T) (subset_insert x S))
    have hu := congrArg (fun g : BoolAlg I X K => g.coeff T) h
    rw [trunc_apply,card_insert_of_notMem hx,if_neg (by omega)] at hu
    exact hu

lemma trim_twice (S : Finset X) (a : ℕ) (f : BoolAlg I X K) :
    trunc S a (trunc S a f) = trunc S a f := by
  apply SqFreeAlg.ext; intro T; simp only [trunc_apply]; split <;> simp_all

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [DecidableEq X] [Fact (Nat.Prime p)] in
lemma scalar_ne (a : ℕ) (ha : a+1 < p) (hv : v x ≠ 0) :
    ((a:K)+1)*v x ≠ 0 := by
  apply mul_ne_zero _ hv
  rw [← Nat.cast_succ,Ne,CharP.cast_eq_zero_iff K p]
  exact Nat.not_dvd_of_pos_of_lt (by omega) ha

lemma rank_ann [LinearOrder I] (p : ℕ) [Fact p.Prime] [CharP K p] (S : Finset X)
    (v : X → K) (hv : ∀ x ∈ S, v x ≠ 0)
    (r : ℕ) (hr : r ≤ p) (f : BoolAlg I X K) (hl : trunc S r f = f)
    (hc : form S v ^ r * f = 0) :
    form S v ^ (p-r) ∣ f := by
  induction S using Finset.induction_on generalizing r f with
  | empty =>
    have he : f = 0 := by
      by_cases e : r = 0
      · simpa [e] using hc
      apply SqFreeAlg.ext
      intro T
      rw [← hl,trunc_apply,if_neg (by simp; omega),zero_coeff]
    rw [he]
    exact dvd_zero _
  | @insert x S hx ih =>
    by_cases hp : r = p
    · rw [hp,Nat.sub_self,pow_zero]; exact one_dvd _
    cases r with
    | zero =>
      have he : f = 0 := by simpa using hc
      rw [he]; exact dvd_zero _
    | succ a =>
      let b := p-(a+1)-1
      have hb : p-(a+1)=b+1 := by omega
      have hvx := hv x (mem_insert_self _ _)
      have hv' : ∀ y ∈ S, v y ≠ 0 := fun _ hy => hv _ (mem_insert_of_mem hy)
      have hl' : trunc S (a+2) (der x f) = der x f := by
        rw [← trunc_der hx (a+1),hl]
      have hc' : form S v ^ (a+2) * der x f = 0 := by
        rw [← der_pow hx]
        obtain ⟨w,hw⟩ := get_lower (form S v : BoolAlg I X K) (cn (v x))
          (X_mul_X x) a
        rw [hw,mul_right_comm,← peel hx,hc,zero_mul,map_zero]
      obtain ⟨z,hz⟩ := ih hv' (a+2) (by omega) (der x f) hl' hc'
      obtain ⟨y,hy⟩ := match_der hx b (scalar_ne b (p := p) (by omega) hvx)
        f z hz.symm
      let V : BoolAlg I X K := form (insert x S) v
      let H := trunc (insert x S) (a+1) (V^(b+1)*y)
      have hd : der x H = der x f := by
        unfold H V
        rw [trunc_der hx,hy,hl']
      have hh : V^(b+1) ∣ H :=
        ⟨_,trunc_pow (insert x S) (a+1) (b+1) y⟩
      let g := f-H
      have dg : der x g = 0 := by rw [show g = f-H from rfl,map_sub,hd,sub_self]
      have lg : trunc S a g = g := by
        apply trim_down hx a
        unfold g H
        rw [map_sub,hl,trim_twice]
      have cg : V^(a+1)*g = 0 := by
        obtain ⟨t,ht⟩ := hh
        unfold g; rw [mul_sub]
        rw [ht,← mul_assoc,← pow_add,show a+1+(b+1)=p by omega]
        unfold V
        rw [hc,form_pow,zero_mul,sub_zero]
      have low : form S v ^ a * g = 0 := by
        have h := congrArg (der x) cg
        unfold V at h
        rw [der_formula hx _ _ dg,map_zero] at h
        exact cn_cancel _ (scalar_ne a (p:=p) (by omega) hvx) _ h
      have d := ih hv' a (by omega) g lg low
      rw [show p-a=b+2 by omega] at d
      rw [hb,show f = g + H from (sub_add_cancel f H).symm]
      apply dvd_add _ hh
      exact dvd_trans (by unfold V; rw [peel hx]; exact get_lower _ _ (X_mul_X x) b) d

end
end CubeBasis.Vertical

/- Exactness of the vertical summand. -/
namespace CubeBasis
open Finset Vertical
noncomputable section

namespace Vertical
variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
variable {A : Type} [CommRing A]

lemma block_value (i : I) (u w : A) (f : Finset I → A) (J : Finset I) :
    block i u w f J = if i ∈ J then sg i J * (w * f (J.erase i))
                      else sg i J * (u * f (insert i J)) := by
  simp only [block,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,L_apply,Q_apply]
  split <;> ring

lemma sg_zero (i : I) (J : Finset I) {a : A} (h : sg i J * a = 0) : a = 0 := by
  calc
    a = (sg i J * sg i J : A) * a := by rw [sg_sq,one_mul]
    _ = 0 := by rw [mul_assoc,h,mul_zero]

lemma block_ker (i : I) (u w : A) (f : Finset I → A) (h : block i u w f = 0)
    (J : Finset I) : (if i ∈ J then u else w) * f J = 0 := by
  by_cases hi : i ∈ J
  · rw [if_pos hi]
    have e := congrFun h (J.erase i)
    rw [block_value,if_neg (notMem_erase _ _), insert_erase hi] at e
    exact sg_zero _ _ e
  · rw [if_neg hi]
    have e := congrFun h (insert i J)
    rw [block_value,if_pos (mem_insert_self _ _),erase_insert hi] at e
    exact sg_zero _ _ e

lemma block_image (i : I) (u w : A) (f : Finset I → A)
    (h : ∀ J : Finset I, (if i ∈ J then w else u) ∣ f J) :
    ∃ g, block i u w g = f := by
  choose t ht using h
  refine ⟨fun J => sg i J * (if i ∈ J then t (J.erase i) else t (insert i J)), ?_⟩
  funext J
  rw [block_value]
  by_cases hi : i ∈ J
  · rw [if_pos hi, if_neg (notMem_erase _ _), insert_erase hi, sg_erase hi,
      if_neg (lt_irrefl _),mul_left_comm w,← mul_assoc,sg_sq,one_mul,ht J,if_pos hi]
  · rw [if_neg hi,if_pos (mem_insert_self _ _),erase_insert hi,sg_insert hi,
      if_neg (lt_irrefl _),mul_left_comm u,← mul_assoc,sg_sq,one_mul,ht J,if_neg hi]

lemma grade_trunc [Fintype I] (p : ℕ) [Fact p.Prime] (i : I) (S : Finset X) (j : ℤ)
    (hj : j < (S.card:ℤ) - (p-2:ℤ)) (f : Space I X K)
    (hf : Layer (grade p {i} S) j f) (J : Finset I) :
    trunc S (if i ∈ J then 1 else p-1) (f J) = f J := by
  apply SqFreeAlg.ext
  intro T
  rw [trunc_apply]
  by_cases hb : 2 * (T ∩ S).card + (if i ∈ J then 1 else p-1) ≤ S.card
  · rw [if_pos hb]
  · rw [if_neg hb]
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_zero]
    by_contra h
    have hg := hf J T m (Ne.symm h)
    rw [grade_apply] at hg
    by_cases hi : i ∈ J
    · have hJ : J ∩ {i} = {i} := inter_eq_right.mpr (singleton_subset_iff.mpr hi)
      rw [hJ,card_singleton,Nat.cast_one,one_mul] at hg
      rw [if_pos hi] at hb
      omega
    · have hJ : J ∩ {i} = ∅ := by ext; simp; grind
      rw [hJ,card_empty,Nat.cast_zero,zero_mul] at hg
      rw [if_neg hi] at hb
      have hp := (Fact.out : Nat.Prime p).two_le
      omega

end Vertical

theorem rankOne : RankOne := by
  intro I X K _ _ _ _ _ p _ _ S v i α ha hv j hj f hf h
  have hp := (Fact.out : Nat.Prime p).two_le
  apply block_image
  intro J
  have hJ := block_ker i (form S v) (cn α * form S v ^ (p-1)) f h J
  have t := grade_trunc p i S j hj f hf J
  by_cases hi : i ∈ J
  · rw [if_pos hi] at hJ t ⊢
    obtain ⟨z,hz⟩ := rank_ann p S v hv 1 (by omega) (f J) t (by rwa [pow_one])
    refine ⟨cn α⁻¹ * z,?_⟩
    rw [hz,mul_assoc,mul_left_comm (form S v ^ (p-1)),← mul_assoc (cn α),← cn_mul,
      mul_inv_cancel₀ ha,cn_one,one_mul]
  · rw [if_neg hi] at hJ t ⊢
    rw [mul_assoc] at hJ
    have e := rank_ann p S v hv (p-1) (by omega) (f J) t (cn_cancel α ha _ hJ)
    rwa [show p-(p-1)=1 by omega,pow_one] at e

end
end CubeBasis

/-
Tensor reduction. Split the horizontal map H as a linear map over K.
Average a preinverse over the vertical Boolean variables and then over
the distinguished exterior variable. We obtain H a H = H and a V = -V a.
For any total cycle f, the homologous f - (V+H) a f is killed separately
by V and H. Only now project to the appropriate bidegrees. This avoids
requiring the preinverse to be homogeneous. In each bidegree one of the
two exactness results suffices. For a vertical primitive z use z - a H z,
and for the horizontal primitive simply use a.
-/
/- Preinverses in an endomorphism ring. -/
namespace CubeBasis.Split
noncomputable section
variable {A : Type} [Ring A] {u d h a : A}

lemma forward (hu : u*u = 0) (hd : d*d = 0) (he : u*d + d*u = 1) :
    d*u*u = 0 ∧ u*(d*u)=u ∧ d*(d*u)=0 ∧ (d*u)*d=d ∧ (d*u)*(d*u)=d*u := by
  have f : d*u*u = 0 := by rw [mul_assoc,hu,mul_zero]
  have g : d*(d*u)=0 := by rw [← mul_assoc,hd,zero_mul]
  have i : u*(d*u)=u := by
    have t := congrArg (· * u) he
    simpa only [add_mul,f,add_zero,one_mul,mul_assoc] using t
  have j : (d*u)*d=d := by
    have t := congrArg (d * ·) he
    simpa only [mul_add,g,add_zero,mul_one,← mul_assoc] using t
  exact ⟨f,i,g,j,by rw [← mul_assoc,j]⟩

lemma compress {t : A} (ht : t*t=t) (hc : h*t=t*h) (ha : h*a*h=h) :
    h*(t*a*t)*h = t*h := by
  rw [mul_assoc h, mul_assoc (t*a),← hc]
  simp only [← mul_assoc]
  rw [hc,mul_assoc t h a,mul_assoc t (h*a) h,ha,mul_assoc t h t,hc,← mul_assoc,ht]

lemma refine_pos (hu : u*u = 0) (hd : d*d = 0) (he : u*d + d*u = 1)
    (ha : h*a*h = h) (hc : Commute h u) (hc' : Commute h d) :
    let b := d*u*a*(d*u) + u*a*d
    h*b*h = h ∧ Commute b u ∧ Commute b d := by
  obtain ⟨f,i,g,j,k⟩ := forward hu hd he
  have cp := hc'.mul_right hc
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have e1 : h*(d*u*a*(d*u))*h = d*u*h := by
      exact compress k cp.eq ha
    have e2 : h*(u*a*d)*h = u*d*h := by
      rw [mul_assoc h, mul_assoc (u*a), ← hc'.eq]
      simp only [← mul_assoc]
      rw [hc.eq,mul_assoc u h a,mul_assoc u (h*a) h,ha,mul_assoc,hc'.eq,mul_assoc]
    rw [mul_add,add_mul,e1,e2,← add_mul,add_comm _ (u*d),he,one_mul]
  · show _ * u = u * _
    rw [add_mul,mul_add,mul_assoc (d*u*a),f,mul_zero,zero_add,← mul_assoc u (d*u*a),
      ← mul_assoc u (d*u),i,← mul_assoc u (u*a),← mul_assoc u u,hu,zero_mul,zero_mul,
      add_zero,mul_assoc (u*a)]
  · show _ * d = d * _
    rw [add_mul,mul_add,mul_assoc (d*u*a),j,mul_assoc (u*a),hd,mul_zero,add_zero,
      ← mul_assoc d (d*u*a),← mul_assoc d (d*u),g,zero_mul,zero_mul,zero_add,
      ← mul_assoc d (u*a),← mul_assoc d u]

lemma refine_neg (hu : u*u = 0) (hd : d*d = 0) (he : u*d + d*u = 1)
    (ha : h*a*h = h) (hc : h*u = -(u*h)) (hc' : h*d = -(d*h)) :
    let b := d*u*a*(d*u) - u*a*d
    h*b*h = h ∧ b*u = -(u*b) ∧ b*d = -(d*b) := by
  obtain ⟨f,i,g,j,k⟩ := forward hu hd he
  have cp : h*(d*u)=d*u*h := by
    rw [← mul_assoc,hc',neg_mul,mul_assoc,hc,mul_neg,neg_neg,mul_assoc]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have e1 : h*(d*u*a*(d*u))*h = d*u*h := by
      exact compress k cp ha
    have e2 : h*(u*a*d)*h = -(u*d*h) := by
      rw [mul_assoc h,mul_assoc (u*a),show d*h = -(h*d) by rw [hc',neg_neg]]
      simp only [← mul_assoc,mul_neg]
      rw [hc,neg_mul,neg_mul,neg_mul,neg_neg,mul_assoc u h a,mul_assoc u (h*a) h,ha,
        mul_assoc,hc',mul_neg,mul_assoc]
    rw [mul_sub,sub_mul,e1,e2,sub_neg_eq_add,← add_mul,add_comm _ (u*d),he,one_mul]
  · rw [sub_mul,mul_sub,mul_assoc (d*u*a),f,mul_zero,zero_sub,← mul_assoc u (d*u*a),
      ← mul_assoc u (d*u),i,← mul_assoc u (u*a),← mul_assoc u u,hu,zero_mul,zero_mul,
      sub_zero,mul_assoc (u*a)]
  · rw [sub_mul,mul_sub,mul_assoc (d*u*a),j,mul_assoc (u*a),hd,mul_zero,sub_zero,
      ← mul_assoc d (d*u*a),← mul_assoc d (d*u),g,zero_mul,zero_mul,zero_sub,neg_neg,
      ← mul_assoc d (u*a),← mul_assoc d u]

end
end CubeBasis.Split

/- Averaging over the Boolean raising and lowering pairs. -/
namespace CubeBasis.Split
open SqFreeAlg Finset Vertical
noncomputable section
variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]

abbrev Act (I X K : Type) [Field K] [DecidableEq X] := AddMonoid.End (Space I X K)

def rep : Oper I X K →+* Act I X K where
  toFun D := D.toAddMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def scale : BoolAlg I X K →+* Act I X K where
  toFun u := AddMonoidHom.mk' (fun f => u • f) (smul_add u)
  map_one' := by apply AddMonoidHom.ext; intro f; exact one_smul _ f
  map_mul' u v := by apply AddMonoidHom.ext; intro f; exact mul_smul u v f
  map_zero' := by apply AddMonoidHom.ext; intro f; exact zero_smul _ f
  map_add' u v := by apply AddMonoidHom.ext; intro f; exact add_smul u v f

omit [LinearOrder I] in
lemma rep_smul (b : BoolAlg I X K) (D : Oper I X K) :
    rep (b • D) = scale b * rep D := rfl

omit [LinearOrder I] in
lemma central (b : BoolAlg I X K) (D : Oper I X K) :
    Commute (rep D) (scale b) := by
  apply AddMonoidHom.ext
  intro f
  exact map_smul D b f

def partialB (x : X) : Act I X K :=
  AddMonoidHom.mk' (fun f J => der x (f J)) (by
    intro f g; funext J; exact map_add _ _ _)

omit [LinearOrder I] in
lemma part_square (x : X) :
    (partialB x : Act I X K) * partialB x = 0 := by
  apply AddMonoidHom.ext
  intro f
  funext J
  exact der_sq x (f J)

omit [LinearOrder I] in
lemma part_split (x : X) :
    scale (SqFreeAlg.X x) * (partialB x : Act I X K) +
      partialB x * scale (SqFreeAlg.X x) = 1 := by
  rw [add_comm]
  apply AddMonoidHom.ext
  intro f
  funext J
  exact der_own x (f J)

omit [LinearOrder I] in
lemma part_x {x y : X} (h : y ≠ x) :
    Commute (partialB x : Act I X K) (scale (SqFreeAlg.X y)) := by
  apply AddMonoidHom.ext
  intro f
  funext J
  exact der_other h (f J)

omit [LinearOrder I] in
lemma part_poly (x : X) (b : Params I K) :
    Commute (partialB x : Act I X K) (scale (algebraMap _ _ b)) := by
  apply AddMonoidHom.ext
  intro f
  funext J
  exact der_scalar x b (f J)

lemma part_sg (x : X) (i : I) (J : Finset I) (f : BoolAlg I X K) :
    der x (sg i J * f) = sg i J * der x f := by
  have e : (sg i J : BoolAlg I X K) =
      algebraMap (Params I K) _ (sg i J : Params I K) := by simp [sg]
  rw [e,der_scalar]

lemma part_L (x : X) (i : I) :
    Commute (partialB x : Act I X K) (rep (L i)) := by
  apply AddMonoidHom.ext
  intro f
  funext J
  change der x (L i f J) = L i (fun U => der x (f U)) J
  rw [L_apply,L_apply]; split <;> simp only [part_sg,map_zero]

lemma part_Q (x : X) (i : I) :
    Commute (partialB x : Act I X K) (rep (Q i)) := by
  apply AddMonoidHom.ext
  intro f
  funext J
  change der x (Q i f J) = Q i (fun U => der x (f U)) J
  rw [Q_apply,Q_apply]; split <;> simp only [part_sg,map_zero]

omit [LinearOrder I] in
lemma start (H : Oper I X K) :
    ∃ a : Act I X K, rep H * a * rep H = rep H ∧
      ∀ c : K, Commute a (scale (cn c)) := by
  let φ : K →+* BoolAlg I X K := (algebraMap (Params I K) _).comp MvPolynomial.C
  let _ : Module K (Space I X K) := Module.compHom _ φ
  let h : Module.End K (Space I X K) := {
    toFun := H
    map_add' := map_add H
    map_smul' := fun c f => map_smul H (φ c) f }
  obtain ⟨g,hg⟩ := h.rangeRestrict.exists_rightInverse_of_surjective h.range_rangeRestrict
  obtain ⟨k,hk⟩ := h.range.subtype.exists_leftInverse_of_injective h.range.ker_subtype
  let a := g.comp k
  refine ⟨a.toAddMonoidHom,?_,?_⟩
  · apply AddMonoidHom.ext
    intro f
    change h (g (k (h f))) = h f
    have hv : k (h f) = h.rangeRestrict f := LinearMap.congr_fun hk (h.rangeRestrict f)
    rw [hv]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (h.rangeRestrict f))
  · intro c
    apply AddMonoidHom.ext
    intro f
    exact map_smul a c f

end
end CubeBasis.Split

/- A horizontal splitting commuting with all vertical Boolean variables. -/
namespace CubeBasis.Split
noncomputable section
open Finset
variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]

omit [LinearOrder I] in
lemma comm_form (a : Act I X K) (S : Finset X) (v : X → K)
    (hc : ∀ c : K, Commute a (scale (cn c)))
    (hx : ∀ x ∈ S, Commute a (scale (SqFreeAlg.X x))) :
    Commute a (scale (form S v)) := by
  rw [form,map_sum]
  apply Commute.sum_right
  intro x h
  rw [map_mul]
  exact (hc _).mul_right (hx x h)

lemma part_std (p : ℕ) (R : Finset I) (Z : Finset X) (B : I → X → K)
    (x : X) (hx : x ∉ Z) :
    Commute (partialB x) (rep (std p R Z B R)) := by
  unfold std diff op
  rw [map_sum]
  apply Commute.sum_right
  intro j hj
  have c := comm_form (partialB x : Act I X K) Z (B j) (fun k => part_poly x _)
    (fun y hy => part_x (by rintro rfl; contradiction))
  simp only [block,map_add,rep_smul,map_mul,map_pow,mask,if_pos hj]
  exact (c.mul_right (part_Q x j)).add_right
    (((part_poly x (MvPolynomial.X j)).mul_right (c.pow_right _)).mul_right (part_L x j))

omit [LinearOrder I] in
lemma average (S : Finset X) (H : Oper I X K)
    (h : ∀ x ∈ S, Commute (partialB x) (rep H)) :
    ∃ a : Act I X K, rep H * a * rep H = rep H ∧
      (∀ c : K, Commute a (scale (cn c))) ∧
      (∀ x ∈ S, Commute a (scale (SqFreeAlg.X x))) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha,hc⟩ := start H
    exact ⟨a,ha,hc,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨a,ha,hc,hx'⟩ := ih fun y hy => h y (mem_insert_of_mem hy)
    let u : Act I X K := scale (SqFreeAlg.X x)
    let d : Act I X K := partialB x
    have hu : u*u = 0 := by unfold u; rw [← map_mul,SqFreeAlg.X_mul_X,map_zero]
    obtain ⟨hb,hbu,_⟩ := refine_pos hu (part_square x) (part_split x) ha
      (central _ H) (h x (mem_insert_self _ _)).symm
    have mem (t : BoolAlg I X K) (h1 : Commute a (scale t)) (h2 : Commute d (scale t)) :
        Commute (d*u*a*(d*u)+u*a*d) (scale t) := by
      have h3 : Commute u (scale t) := (Commute.all _ _).map scale
      have e := h2.mul_left h3
      exact ((e.mul_left h1).mul_left e).add_left ((h3.mul_left h1).mul_left h2)
    refine ⟨_,hb,fun c => mem _ (hc c) (part_poly x _),?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hbu
    · exact mem _ (hx' y hy) (part_x (by rintro rfl; contradiction))

end
end CubeBasis.Split

/- Average on the distinguished exterior coordinate with the opposite sign. -/
namespace CubeBasis.Split
noncomputable section
open Finset
variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]

lemma skew {A : Type} [Ring A] {a b c d e : A}
    (hb : Commute a b) (hc : Commute a c) (hd : a*d = -(d*a)) (he : a*e = -(e*a)) :
    a*(b*d+c*e) = -((b*d+c*e)*a) := by
  rw [mul_add,add_mul,← mul_assoc a,← mul_assoc a,hb.eq,hc.eq,mul_assoc b,mul_assoc c,
    hd,he,mul_neg,mul_neg,← neg_add,← mul_assoc,← mul_assoc]

lemma odd_block {a : Act I X K} {i : I} {u w : BoolAlg I X K}
    (hu : Commute a (scale u)) (hw : Commute a (scale w))
    (hL : a * rep (L i) = -(rep (L i) * a))
    (hQ : a * rep (Q i) = -(rep (Q i) * a)) :
    a * rep (block i u w) = -(rep (block i u w) * a) := by
  rw [block,map_add,rep_smul,rep_smul]
  exact skew hu hw hQ hL

lemma odd_std (p : ℕ) (R : Finset I) (Z : Finset X) (i : I) (B : I → X → K) :
    let H := std p (R.erase i) Z B (R.erase i)
    H * L i = -(L i * H) ∧ H * Q i = -(Q i * H) := by
  dsimp only [std,diff]
  constructor
  · exact eq_neg_of_add_eq_zero_left ((op_L _ _ _ i).trans (if_neg (notMem_erase i R)))
  · exact eq_neg_of_add_eq_zero_left ((op_Q _ _ _ i).trans (if_neg (notMem_erase i R)))

lemma skew_std (p : ℕ) (R : Finset I) (Z : Finset X) (i : I) (B : I → X → K)
    (u w : BoolAlg I X K) :
    let H := std p (R.erase i) Z B (R.erase i)
    H * block i u w = -(block i u w * H) := by
  obtain ⟨hL,hQ⟩ := odd_std p R Z i B
  dsimp only [block]
  rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      hQ,hL,smul_neg,smul_neg,neg_add]

lemma projection (p : ℕ) (R : Finset I) (Z S : Finset X) (i : I) (B : I → X → K)
    (v : X → K) (α : K) :
    let V := (block i (form S v) (cn α * form S v ^ (p-1)) : Oper I X K)
    let H := std p (R.erase i) (Z \ S) B (R.erase i)
    ∃ a : Act I X K, rep H * a * rep H = rep H ∧ a * rep V = -(rep V * a) := by
  intro V H
  obtain ⟨a,ha,hc,hx⟩ := average S H (fun x h =>
    part_std _ _ _ _ x (fun k => (mem_sdiff.mp k).2 h))
  have hc' (u : BoolAlg I X K) (h : Commute a (scale u)) :
      Commute (rep (Q i)*rep (L i)*a*(rep (Q i)*rep (L i)) - rep (L i)*a*rep (Q i)) (scale u) := by
    have c := central u (Q i)
    have d := central u (L i)
    have e := c.mul_left d
    exact ((e.mul_left h).mul_left e).sub_left ((d.mul_left h).mul_left c)
  have hv := hc' _ (comm_form a S v hc hx)
  have ht : Commute a (scale (cn α * form S v ^ (p-1))) := by
    rw [map_mul,map_pow]
    exact (hc α).mul_right ((comm_form a S v hc hx).pow_right _)
  obtain ⟨l,q⟩ := odd_std p R (Z \ S) i B
  obtain ⟨e1,e2,e3⟩ := refine_neg (u := rep (L i)) (d := rep (Q i))
    (by rw [← map_mul, LL,map_zero]) (by rw [← map_mul,QQ,map_zero])
    (by rw [← map_mul,← map_mul,← map_add,LQ,map_one]) ha
    (by rw [← map_mul,← map_mul,l,map_neg])
    (by rw [← map_mul,← map_mul,q,map_neg])
  exact ⟨_, e1, odd_block hv (hc' _ ht) e2 e3⟩

end
end CubeBasis.Split

/- Kill the horizontal differential on a total cycle before taking bidegrees.
The preinverse need not be homogeneous. -/
namespace CubeBasis.Split
noncomputable section
variable {I X K : Type} [DecidableEq X] [Field K]
variable {V H : Oper I X K} {f : Space I X K} {a : Act I X K}

lemma split_cycle (hV : V * V = 0) (hH : H * H = 0) (hv : H * V = -(V * H))
    (ha : rep H * a * rep H = rep H) (he : a * rep V = -(rep V * a))
    (h : (V+H) f = 0) :
    let y := f - (V+H) (a f)
    V y = 0 ∧ H y = 0 := by
  have adj (g) : H (V g) = -V (H g) :=
    DFunLike.congr_fun hv g
  have act (g) : a (V g) = -V (a g) :=
    DFunLike.congr_fun he g
  have pre (g) : H (a (H g)) = H g :=
    DFunLike.congr_fun ha g
  have hf : V f = -H f := eq_neg_of_add_eq_zero_left h
  have e : V (a f) = a (H f) := by
    have e' := act f
    rw [hf,map_neg] at e'
    exact (neg_inj.mp e').symm
  have t : V (H (a f)) = -H f := by
    have hh := adj (a f)
    rw [e,pre] at hh
    exact neg_eq_iff_eq_neg.mp hh.symm
  have sq (D : Oper I X K) (hd : D*D=0) (g) : D (D g) = 0 :=
    DFunLike.congr_fun hd g
  dsimp only
  constructor
  · rw [map_sub,LinearMap.add_apply,map_add,sq V hV,t,hf,zero_add,sub_self]
  · rw [map_sub,LinearMap.add_apply,map_add,sq H hH,e,pre,add_zero,sub_self]

lemma split_bounds (hv : H * V = -(V * H))
    (ha : rep H * a * rep H = rep H) (he : a * rep V = -(rep V * a))
    (hf : V f = 0) (hg : H f = 0)
    (h : Bounds V f ∨ Bounds H f) : Bounds (V+H) f := by
  have act (g) : a (V g) = -V (a g) :=
    DFunLike.congr_fun he g
  have pre (g) : H (a (H g)) = H g :=
    DFunLike.congr_fun ha g
  have zero (g) (h : V g = 0) : V (a g) = 0 := by
    have e := act g
    rw [h,map_zero] at e
    exact neg_eq_zero.mp e.symm
  rcases h with ⟨g,rfl⟩|⟨g,rfl⟩
  · have ht : V (H g) = 0 := by
      have e : H (V g) = -V (H g) := DFunLike.congr_fun hv g
      rw [hg] at e
      exact neg_eq_zero.mp e.symm
    exact ⟨g-a (H g),by rw [LinearMap.add_apply,map_sub,map_sub,zero _ ht,pre,
      sub_self,sub_zero,add_zero]⟩
  · exact ⟨a (H g),by rw [LinearMap.add_apply,zero _ hf,pre,zero_add]⟩

variable [LinearOrder I] [Fintype I] [Fintype X]

lemma tensor_exact {t u w : Weight I X} {l r p : ℤ}
    (hw : ∀ J T m, t J T m = u J T m + w J T m)
    (vt : Shift t p V) (ht : Shift t p H) (vu : Shift u p V) (hu : Shift u 0 H)
    (hV : V * V = 0) (hH : H * H = 0) (hv : H * V = -(V * H))
    (ha : rep H * a * rep H = rep H) (he : a * rep V = -(rep V * a))
    (ev : ExactLow u l V) (eh : ExactLow w r H) :
    ExactLow t (l+r) (V+H) := by
  intro j hj f hf h
  let y := f - (V+H) (a f)
  obtain ⟨hy,hz⟩ : V y = 0 ∧ H y = 0 := split_cycle hV hH hv ha he h
  have hy' := vt.cycle hy j
  have hz' := ht.cycle hz j
  have g : Bounds (V+H) (piece t j y) := by
    obtain ⟨s,hs⟩ := finite_pieces u (piece t j y)
    rw [hs]
    apply Bounds.sum
    intro k _
    apply split_bounds hv ha he (vu.cycle hy' k) (hu.cycle hz' k)
    by_cases hk : k < l
    · exact Or.inl (ev k hk _ (piece_layer _ _ _) (vu.cycle hy' k))
    right
    apply eh (j-k) (by omega) _ _ (hu.cycle hz' k)
    intro J T m hm
    have h1 := (piece_layer t j y).keep k u J T m hm
    have h2 := piece_layer u k (piece t j y) J T m hm
    rw [hw] at h1
    omega
  unfold y at g
  rw [piece_sub,hf.piece,if_pos rfl,show j = j-p+p by omega,
    (vt.add ht).project] at g
  obtain ⟨b,hb⟩ := g
  exact ⟨b+piece t (j-p) (a f), by rw [map_add,hb,sub_add_cancel]⟩

end
end CubeBasis.Split

/- The two degrees add to the original one. -/
namespace CubeBasis
open Finset
noncomputable section

namespace Split
variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
  [Fintype I]

lemma degree_split (p : ℕ) (R : Finset I) (Z S : Finset X) (i : I) (hi : i ∈ R)
    (hS : S ⊆ Z) (J T m) :
    grade p R Z J T m =
    grade p {i} S J T m + grade p (R.erase i) (Z \ S) J T m := by
  have total {Y : Type} [DecidableEq Y] (U V W : Finset Y) (h : W ⊆ V) :
      ((U ∩ V).card : ℤ) = (U ∩ W).card + ((U ∩ (V \ W)).card : ℤ) := by
    have e := card_inter_add_card_sdiff (U ∩ V) W
    rw [inter_assoc,inter_eq_right.mpr h,inter_sdiff_assoc] at e
    exact_mod_cast e.symm
  simp only [grade_apply]
  rw [total J R {i} (singleton_subset_iff.mpr hi),sdiff_singleton_eq_erase,total T Z S hS]
  ring

lemma horizontal_zero (p : ℕ) (R : Finset I) (Z : Finset X) (B : I → X → K) (i : I)
    (S : Finset X) :
    Shift (grade p {i} S) 0 (std p (R.erase i) (Z \ S) B (R.erase i)) := by
  rw [std_all]
  apply Shift.sum
  intro k hk
  have he : k ∉ ({i} : Finset I) := by simpa using (mem_erase.mp hk).1
  have hf : ScalarShift (grade p {i} S) 0 (form (Z \ S) (B k) : BoolAlg I X K) :=
    shift_form _ _ _ _ (fun _ hx => if_neg (mem_sdiff.mp hx).2)
  have hQ := shift_Q (fun l => if l ∈ ({i} : Finset I) then 2-(p:ℤ) else 0)
    (fun x => if x ∈ S then 2 else 0) (fun _ => 0) k (K:=K)
  have hL := shift_L (fun l => if l ∈ ({i} : Finset I) then 2-(p:ℤ) else 0)
    (fun x => if x ∈ S then 2 else 0) (fun _ => 0) k (K:=K)
  rw [if_neg he] at hQ hL
  apply Shift.add
  · simpa only [neg_zero,zero_add] using hf.act hQ
  · have ht : ScalarShift (grade p {i} S) 0 (par k : BoolAlg I X K) :=
      shift_par _ _ (fun _ => 0) _
    simpa only [mul_zero,zero_add] using (ht.mul (hf.pow (p-1))).act hL

end Split

open Split in
theorem tensorStep : TensorStep := by
  intro I X K _ _ _ _ _ p _ _ R Z S i hi hs B v α l r V H ev eh
  obtain ⟨a,ha,he⟩ := projection p R Z S i B v α
  refine tensor_exact (degree_split p R Z S i hi hs)
    (block_grade p hi hs _ _ (shift_cn _ _)) ?_
    (block_grade p (mem_singleton_self i) (Subset.refl S) _ _ (shift_cn _ _))
    (horizontal_zero p R Z B i S) ?_ ?_ (skew_std p R (Z \ S) i B _ _) ha he ev eh
  · unfold H; rw [std_all]
    apply Shift.sum
    intro k hk
    exact block_grade _ (mem_erase.mp hk).2 sdiff_subset _ _ (shift_par _ _ (fun _ => 0) _)
  · apply block_square
    rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (Fact.out : p.Prime).pos,form_pow,mul_zero]
  · exact diff_square p _ _ _ _

end
end CubeBasis

/- Universal vanishing theorem with support defect. -/
namespace CubeBasis
noncomputable section

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
  [Fintype I] [Fintype X] {p : ℕ} [Fact p.Prime] [CharP K p]
  {R : Finset I} {Z : Finset X} {B : I → X → K} {δ : ℤ}

theorem vanishing [IsAlgClosed K]
    (hRank : RankOne) (hDrop : RankDrop) (hTensor : TensorStep)
    (h : Cover p R Z B δ) :
    ExactLow (grade p R Z) ((p:ℤ)*R.card - δ) (std p R Z B R) := by
  classical
  induction R using Finset.strongInductionOn generalizing Z δ with
  | _ R ih =>
    obtain ⟨hδ,hcut⟩ := hDrop I X K p R Z B δ h
    apply no_origin (by omega)
    apply pivot_nil
    intro j hj i hi a c hai
    let v := bend i (R.erase i) c B i
    let S := Z.filter fun x => v x ≠ 0
    have hS : S ⊆ Z := Finset.filter_subset _ _
    have hv (x : X) (hx : x ∈ S) : v x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hnv (x : X) (hx : x ∈ Z \ S) : v x = 0 := by
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hx
      exact by_contra fun hn => h2 (Finset.mem_filter.mpr ⟨h1,hn⟩)
    have hR' := hcut i hi c S hS (by simpa [v,bend] using hnv)
    have hH := ih (R.erase i) (Finset.erase_ssubset hi) hR'
    have hV := hRank I X K p S v i (a i) hai hv
    have hmain := hTensor I X K p R Z S i hi hS B v (a i) _ _ hV hH
    apply (leading p hi hS a c hnv).local_exact (proper_local p i S)
      (main_grade p hi hS B v (a i)) (adjusted_grade p R Z i _ _ _) (diff_square _ _ _ _ _)
    apply hmain
    have hcard : ((R.erase i).card:ℤ) = (R.card:ℤ) - 1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
    rw [hcard]
    linarith

end
end CubeBasis

/- A missing top product would give a low-degree class in maximal exterior degree. -/
namespace CubeBasis
noncomputable section
open Finset

variable {I X K : Type} [LinearOrder I] [DecidableEq X] [Field K]
  [Fintype I] [Fintype X] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem missing_top {A : Type} [CommRing A] [Nontrivial A] (u : I → A)
    (hn : ∀ i, u i^p = 0) (ht : ∏ i, u i^(p-1) = 0) :
    ∃ d : I → ℕ, (∑ i, d i) < Fintype.card I * (p-1) ∧
      ∏ i, u i^(d i) ≠ 0 ∧ ∀ i, u i * ∏ k, u k^(d k) = 0 := by
  classical
  let S := (univ : Finset (I → Fin p)).filter fun e => ∏ i, u i^(e i).val ≠ 0
  have hs : S.Nonempty := by
    refine ⟨fun _ => ⟨0,(Fact.out : p.Prime).pos⟩,?_⟩
    simp [S]
  obtain ⟨e,he,hmax⟩ := exists_max_image S (fun e => ∑ i, (e i).val) hs
  have hu := (mem_filter.mp he).2
  refine ⟨fun i => (e i).val,?_,hu,?_⟩
  · have hw : ∃ i, (e i).val < p-1 := by
      by_contra! h
      apply hu
      have h' (i : I) : (e i).val = p-1 := by have := h i; omega
      simpa only [h'] using ht
    calc
      _ < ∑ _ : I, (p-1) :=
        Finset.sum_lt_sum (fun i _ => by have := (e i).isLt; omega)
          (by obtain ⟨i,hi⟩ := hw; exact ⟨i,mem_univ _,hi⟩)
      _ = _ := by simp
  · intro i
    by_contra h
    have heq : u i * ∏ k, u k^(e k).val =
        u i^((e i).val+1) * ∏ k ∈ univ.erase i, u k^(e k).val := by
      rw [← mul_prod_erase _ _ (mem_univ i),← mul_assoc, pow_succ']
    rw [heq] at h
    have hlt : (e i).val+1 < p := by
      by_contra hh
      rw [pow_eq_zero_of_le (le_of_not_gt hh) (hn i),zero_mul] at h
      contradiction
    let e' := Function.update e i (⟨(e i).val+1,hlt⟩ : Fin p)
    have hh (k : I) (hk : k ∈ univ.erase i) : e' k = e k :=
      Function.update_of_ne (mem_erase.mp hk).1 _ _
    have ht : e' ∈ S := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [← mul_prod_erase _ _ (mem_univ i)]
      have hp : (∏ k ∈ univ.erase i, u k^(e' k).val) =
          ∏ k ∈ univ.erase i, u k^(e k).val :=
        prod_congr rfl fun k hk => by rw [hh k hk]
      rw [hp]
      simpa [e'] using h
    have hb := hmax e' ht
    have hle : (∑ k, (e k).val) < ∑ k, (e' k).val := by
      apply sum_lt_sum
      · intro k _
        by_cases hki : k=i
        · subst k; simp [e']
        · rw [hh k (mem_erase.mpr ⟨hki,mem_univ _⟩)]
      · exact ⟨i, mem_univ _,by simp [e']⟩
    exact hle.not_ge hb

def volume (a : BoolAlg I X K) : Space I X K :=
  fun S => if S = univ then a else 0

omit [DecidableEq X] [Fintype X] in
theorem volume_ne {a : BoolAlg I X K} (ha : a ≠ 0) : volume a ≠ 0 := by
  intro h
  have hh := congrFun h univ
  simp [volume,ha] at hh

omit [Fintype X] in
theorem volume_mul (a : BoolAlg I X K) : a • volume (1:BoolAlg I X K) = volume a := by
  funext S
  by_cases hs : S = univ <;> simp [volume,hs]

theorem volume_unit (p : ℕ) :
    Layer (grade p univ univ) (Fintype.card I * (2-(p:ℤ))) (volume (1:BoolAlg I X K)) := by
  intro S T m hn
  have he : S = univ := by
    by_contra h
    simp [valAt,volume,h] at hn
  subst S
  have ht : T = ∅ := by
    by_contra h
    simp [valAt,volume,h] at hn
  subst T
  simp [grade_apply]

omit [Fintype X] in
theorem volume_unit_level :
    Layer (level univ univ) (Fintype.card I) (volume (1:BoolAlg I X K)) := by
  intro S T m hn
  have he : S = univ := by
    by_contra h
    simp [valAt,volume,h] at hn
  subst S
  have ht : T = ∅ := by
    by_contra h
    simp [valAt,volume,h] at hn
  subst T
  have hm : m = 0 := by
    by_contra h
    simp [valAt,volume,MvPolynomial.coeff_one,Ne.symm h] at hn
  subst m
  simp [level_apply]

omit [Fintype I] [Fintype X] in
theorem shift_prod {w : Weight I X} {a : ℤ} {u : I → BoolAlg I X K}
    (h : ∀ i, ScalarShift w a (u i)) (d : I → ℕ) (R : Finset I) :
    ScalarShift w ((((∑ i ∈ R, d i):ℕ):ℤ)*a) (∏ i ∈ R, u i^(d i)) := by
  induction R using Finset.induction with
  | empty =>
    intro j f hf
    simpa using hf
  | insert i R hi ih =>
    rw [sum_insert hi, prod_insert hi, Nat.cast_add,add_mul]
    exact ((h i).pow (d i)).mul ih

omit [Fintype X] in
theorem volume_cycle {a : BoolAlg I X K} {u t : I → BoolAlg I X K}
    (h : ∀ i, u i * a = 0) :
    op univ u t (volume a) = 0 := by
  rw [op,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  funext S
  have hne : S.erase i ≠ univ := fun he =>
    (notMem_erase i S) (he ▸ mem_univ _)
  by_cases hi : i ∈ S
  · simp [block,L_apply,Q_apply,hi,volume,hne]
  · by_cases he : insert i S = univ
    · simp [block,L_apply,Q_apply,hi,volume,he,mul_left_comm (u i),h i]
    · simp [block,L_apply,Q_apply,hi,volume,he]

theorem top_theorem (hRank : RankOne) (hDrop : RankDrop) (hTensor : TensorStep) :
    TopTheorem := by
  intro I X K _ _ _ _ _ _ p _ _ B h
  let u := fun i => (form univ (B i) : BoolAlg I X K)
  let D := std p univ univ B univ
  let n := Fintype.card I
  let _ : Nontrivial (BoolAlg I X K) := ⟨1,0,by
    intro h0
    have h1 := congrArg (fun y : BoolAlg I X K => y.coeff ∅) h0
    simp at h1⟩
  intro hbad
  obtain ⟨d,hd,ha,han⟩ := missing_top u (p:=p) (fun i => form_pow _ _ _) hbad
  let a := ∏ i, u i^(d i)
  have hc : D (volume a) = 0 := volume_cycle han
  have hu (i : I) : ScalarShift (grade p univ univ) 2 (u i) :=
    shift_form _ _ _ _ (fun x hx => if_pos hx)
  have hl (i : I) : ScalarShift (level univ univ) 0 (u i) :=
    shift_form _ _ _ _ (fun _ _ => rfl)
  have hg := shift_prod hu d univ (volume_unit p)
  have hlev := shift_prod hl d univ volume_unit_level
  rw [volume_mul] at hg
  rw [mul_zero,add_zero,volume_mul] at hlev
  have he := vanishing hRank hDrop hTensor h
  have ht : (n:ℤ) * (2-p) + ((∑ i, d i : ℕ):ℤ)*2 < (p:ℤ)*(univ:Finset I).card - 0 := by
    have hp := (Fact.out : p.Prime).pos
    rw [card_univ]
    have hd' := (Nat.cast_lt (α:=ℤ)).mpr hd
    rw [Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one] at hd'
    unfold n
    linarith
  obtain ⟨g,hg',heq⟩ := (std_level p univ univ B univ).lift hlev (he _ ht _ hg hc)
  have hz : g = 0 := by
    apply by_val; intro S T m
    rw [val_zero]
    by_contra hm
    have hle := level_ub univ univ S T m
    rw [hg' S T m hm, card_univ] at hle
    omega
  rw [hz,map_zero] at heq
  exact volume_ne ha heq.symm

end
end CubeBasis

/- Top coefficients by Boolean finite differences. -/
namespace CubeBasis.CubeEnd
open SqFreeAlg Finset
noncomputable section
variable {X A : Type} [DecidableEq X] [CommRing A]

def diff (S : Finset X) (f : Finset X → A) : A :=
  (-1:A)^S.card * ∑ T ∈ S.powerset, (-1:A)^T.card * f T

lemma diff_insert (S : Finset X) (x : X) (hx : x ∉ S) (f : Finset X → A) :
    diff (insert x S) f = diff S (fun T => f (insert x T)) - diff S f := by
  unfold diff
  rw [card_insert_of_notMem hx, pow_succ, sum_powerset_insert hx]
  have h : (∑ T ∈ S.powerset, (-1:A)^(insert x T : Finset X).card * f (insert x T)) =
      -∑ T ∈ S.powerset, (-1:A)^T.card * f (insert x T) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun T ht => ?_
    have hn : x ∉ T := fun h => hx (mem_powerset.mp ht h)
    rw [card_insert_of_notMem hn,pow_succ]
    ring
  rw [h]
  ring

lemma diff_const (S : Finset X) :
    diff S (fun _ => (1:A)) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [diff]
  | @insert x S hx _ => rw [diff_insert S x hx]; simp

lemma diff_gate (S : Finset X) (x : X) (f : Finset X → A) (h : diff S f = 0) :
    diff S (fun T => if x ∈ T then f T else 0) =
      if x ∈ S then diff (S.erase x) f else 0 := by
  by_cases hx : x ∈ S
  · rw [if_pos hx]
    have e : S = insert x (S.erase x) := (insert_erase hx).symm
    rw [e,diff_insert _ x (notMem_erase x _)] at h
    rw [e,diff_insert _ x (notMem_erase x _)]
    have z : diff (S.erase x) (fun T => if x ∈ T then f T else 0) = 0 := by
      unfold diff
      rw [sum_eq_zero, mul_zero]
      intro T ht
      simp only [if_neg (show x ∉ T from fun k => notMem_erase x S (mem_powerset.mp ht k)),mul_zero]
    rw [z,sub_zero,erase_insert (notMem_erase x _)]
    simpa only [mem_insert_self,if_true] using sub_eq_zero.mp h
  · rw [if_neg hx]
    unfold diff
    rw [sum_eq_zero, mul_zero]
    intro T ht
    simp only [if_neg (show x ∉ T from fun k => hx (mem_powerset.mp ht k)),mul_zero]

lemma diff_affine [Fintype X] (S : Finset X) (a : A) (b : X → A)
    (f : Finset X → A) (h : diff S f = 0) :
    diff S (fun T => (a + ∑ x ∈ T, b x) * f T) =
      ∑ x, b x * (if x ∈ S then diff (S.erase x) f else 0) := by
  have step (T : Finset X) :
      (a + ∑ x ∈ T, b x) * f T =
      a * f T + ∑ x, b x * (if x ∈ T then f T else 0) := by
    rw [add_mul,sum_mul]
    simp only [mul_ite,mul_zero,sum_ite_mem,univ_inter]
  simp_rw [step,← diff_gate S _ f h]
  calc
    _ = a * diff S f + ∑ x, b x * diff S (fun T => if x ∈ T then f T else 0) := by
      unfold diff
      simp only [mul_add,mul_sum,sum_add_distrib]
      rw [sum_comm (s := S.powerset) (t := univ)]
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h,mul_zero,zero_add]

end
end CubeBasis.CubeEnd

/- Affine products over the cube via the square-zero algebra. -/
namespace CubeBasis.CubeEnd
open SqFreeAlg Finset
noncomputable section
variable {X A J : Type} [DecidableEq X] [CommRing A] [Fintype X]

def initialForm (b : X → A) : SqFreeAlg X A :=
  ∑ x, b x • SqFreeAlg.X x

lemma coeff_initial_mul (b : X → A) (g : SqFreeAlg X A) (S : Finset X) :
    (initialForm b * g).coeff S =
      ∑ x, b x * (if x ∈ S then g.coeff (S.erase x) else 0) := by
  unfold initialForm
  rw [sum_mul]
  have h (s : Finset X) :
      (∑ x ∈ s, b x • SqFreeAlg.X x * g).coeff S =
        ∑ x ∈ s, b x * (if x ∈ S then g.coeff (S.erase x) else 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [sum_insert hx,sum_insert hx,add_coeff,smul_mul_assoc,smul_coeff,coeff_X_mul,ih]
  exact h _

lemma prod_top (U : Finset J) (a : J → A) (b : J → X → A) :
    (∀ S, S.card ≠ U.card → (∏ j ∈ U, initialForm (b j)).coeff S = 0) ∧
    ∀ S, U.card ≤ S.card →
      diff S (fun T => ∏ j ∈ U, (a j + ∑ x ∈ T, b j x)) =
        (∏ j ∈ U, initialForm (b j)).coeff S := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    constructor
    · intro S h
      have : S ≠ ∅ := fun e => h (congrArg card e)
      simp [this]
    · intro S _
      simp only [prod_empty, diff_const,one_coeff]
  | @insert j U hj ih =>
    simp only [prod_insert hj,card_insert_of_notMem hj,coeff_initial_mul]
    constructor
    · intro S h
      refine sum_eq_zero fun x _ => ?_
      split
      · rename_i hx
        have := card_erase_add_one hx
        rw [ih.1 _ (by omega),mul_zero]
      · exact mul_zero _
    · intro S h
      rw [diff_affine S _ _ _ ((ih.2 S (by omega)).trans (ih.1 S (by omega)))]
      refine sum_congr rfl fun x _ => ?_
      split
      · rename_i hx
        have := card_erase_add_one hx
        rw [ih.2 _ (by omega)]
      · rfl

lemma boolean_witness (U : Finset J) (a : J → A) (b : J → X → A)
    (hn : (∏ j ∈ U, initialForm (b j)) ≠ 0) :
    ∃ T : Finset X, (∏ j ∈ U, (a j + ∑ x ∈ T, b j x)) ≠ 0 := by
  by_contra! h
  apply hn
  apply SqFreeAlg.ext
  intro S
  rw [zero_coeff]
  by_cases e : S.card = U.card
  · rw [← (prod_top U a b).2 S e.ge]
    simp [diff,h]
  exact (prod_top U a b).1 S e

variable {I K : Type} [Field K]

lemma initial_form (b : X → K) :
    initialForm (fun x => (MvPolynomial.C (b x) : Params I K)) =
      (form univ b : BoolAlg I X K) := by
  simp only [initialForm,form,cn,Algebra.smul_def]

end
end CubeBasis.CubeEnd

/- Use a factor for every forbidden residue. -/
namespace CubeBasis.CubeEnd
open Finset
noncomputable section
variable {I X K : Type} [Field K] [Fintype I] [Fintype X] [DecidableEq X]
variable {p : ℕ} [Fact p.Prime]

def extendRows (φ : ZMod p →+* K) (B : I → X → ZMod p) : I → X → K :=
  fun i x => φ (B i x)

lemma residues (φ : ZMod p →+* K) (B : I → X → ZMod p) (y : I → ZMod p)
    (h : (∏ i, (form univ (extendRows φ B i) : BoolAlg I X K)^(p-1)) ≠ 0) :
    ∃ T : Finset X, ∀ i, ∑ x ∈ T, B i x = y i := by
  classical
  let U : Finset (I × ZMod p) := univ.filter (fun j => j.2 ≠ y j.1)
  let ψ : ZMod p →+* Params I K := MvPolynomial.C.comp φ
  let a (j : I × ZMod p) := ψ (-j.2)
  let b (j : I × ZMod p) (x : X) := ψ (B j.1 x)
  have he : (∏ j ∈ U, initialForm (b j)) =
      ∏ i, (form univ (extendRows φ B i) : BoolAlg I X K)^(p-1) := by
    rw [prod_finset_product U univ (fun i => univ.erase (y i)) (by simp [U])]
    refine prod_congr rfl fun i _ => ?_
    change (∏ _ ∈ univ.erase (y i),
      initialForm (fun x => (MvPolynomial.C (extendRows φ B i x) : Params I K))) = _
    rw [prod_const,initial_form,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  obtain ⟨T,hT⟩ := boolean_witness U a b (he ▸ h)
  refine ⟨T,fun i => ?_⟩
  by_contra e
  let j : I × ZMod p := (i,∑ x ∈ T, B i x)
  have hj : j ∈ U := mem_filter.mpr ⟨mem_univ _,e⟩
  apply hT
  refine prod_eq_zero hj ?_
  change ψ (-(∑ x ∈ T, B i x)) + (∑ x ∈ T, ψ (B i x)) = 0
  rw [map_neg,map_sum,neg_add_cancel]

end
end CubeBasis.CubeEnd

/- Scalar extension and support expansion on each invertible block. -/
namespace CubeBasis.CubeEnd
open Finset
noncomputable section
variable {I J K : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype J]
variable {p : ℕ} [Fact p.Prime]

def row (e : (I → ZMod p) ≃ₗ[ZMod p] (I → ZMod p)) (i j : I) : ZMod p :=
  e (Pi.single j 1) i

lemma row_eval (e : (I → ZMod p) ≃ₗ[ZMod p] (I → ZMod p))
    (i : I) (v : I → ZMod p) :
    ∑ j, row e i j * v j = e v i := by
  have hv : ∑ j, v j • (Pi.single j (1 : ZMod p) : I → ZMod p) = v := by
    funext k
    rw [Finset.sum_apply, sum_eq_single k]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne h.symm]
    · simp
  calc
    _ = e (∑ j, v j • (Pi.single j (1 : ZMod p) : I → ZMod p)) i := by
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row,mul_comm]
    _ = _ := by rw [hv]

lemma extended_mul (φ : ZMod p →+* K)
    (e : (I → ZMod p) ≃ₗ[ZMod p] (I → ZMod p)) (i k : I) :
    ∑ j, φ (row e i j) * φ (row e.symm j k) = if i = k then 1 else 0 := by
  simp_rw [← map_mul]
  rw [← map_sum]
  change φ (∑ j, row e i j * e.symm (Pi.single k 1) j) = _
  rw [row_eval,LinearEquiv.apply_symm_apply]
  split
  · subst k; simp
  · rename_i h
    simp [Pi.single_eq_of_ne h]

lemma inject_rows (φ : ZMod p →+* K)
    (e : (I → ZMod p) ≃ₗ[ZMod p] (I → ZMod p)) (u : I → K)
    (h : ∀ j, ∑ i, u i * φ (row e i j) = 0) : u = 0 := by
  funext k
  change u k = 0
  calc
    u k = ∑ i, u i * (∑ j, φ (row e i j) * φ (row e.symm j k)) := by
      simp_rw [extended_mul]
      simp
    _ = ∑ j, (∑ i, u i * φ (row e i j)) * φ (row e.symm j k) := by
      simp_rw [mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    _ = 0 := by simp [h]

lemma support_rank {m : ℕ} (c : Fin m → I → K) (hc : LinearIndependent K c)
    (φ : ZMod p →+* K) (e : (I → ZMod p) ≃ₗ[ZMod p] (I → ZMod p))
    (S : Finset I) (hs : ∀ j, j ∉ S → ∀ k, ∑ i, c k i * φ (row e i j) = 0) :
    m ≤ S.card := by
  let d (k : Fin m) (j : I) := ∑ i, c k i * φ (row e i j)
  have hd : LinearIndependent K (fun k (j : S) => d k j.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply Fintype.linearIndependent_iff.mp hc
    apply inject_rows φ e
    intro j
    change ∑ i, (∑ k, g k • c k) i * φ (row e i j) = 0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
    by_cases hj : j ∈ S
    · have hh := congrFun hg (⟨j,hj⟩ : S)
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,d] using hh
    simp [hs j hj]
  simpa using hd.fintype_card_le_finrank

end
end CubeBasis.CubeEnd

/- The support criterion gives additive bases. -/
namespace CubeBasis.CubeEnd
open Finset
open scoped Pointwise
noncomputable section
variable {K : Type} [Field K] {p n l : ℕ} [Fact p.Prime]

def rows (e : Fin l → (𝔽 p n ≃ₗ[ZMod p] 𝔽 p n)) (i : Fin n) (x : Fin l × Fin n) :=
  row (e x.1) i x.2

lemma fiber_count (S : Finset (Fin l × Fin n)) :
    S.card = ∑ a : Fin l, (univ.filter fun j : Fin n => (a,j) ∈ S).card := by
  have h : S.card = ∑ x : Fin l × Fin n, if x ∈ S then 1 else (0:ℕ) := by
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  rw [h,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

lemma cover_rows (e : Fin (2*p-2) → (𝔽 p n ≃ₗ[ZMod p] 𝔽 p n))
    (φ : ZMod p →+* K) : Cover p univ univ (extendRows φ (rows e)) 0 := by
  classical
  intro m c hc _
  let S := joints univ univ (extendRows φ (rows e)) c
  have h (a : Fin (2*p-2)) : m ≤ (univ.filter fun j => (a,j) ∈ S).card := by
    apply support_rank c hc φ (e a)
    intro j hj k
    by_contra h
    exact hj (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,k,h⟩⟩)
  have hs : (2*p-2)*m ≤ S.card := by
    rw [fiber_count]
    simpa using sum_le_sum (s := univ) (fun a _ => h a)
  change (2*(p:ℤ)-2)*m ≤ (S.card:ℤ) + 0
  rw [add_zero]
  have hp := (Fact.out : Nat.Prime p).two_le
  have h' : ((2*p-2:ℕ):ℤ) * m ≤ (S.card:ℤ) := by exact_mod_cast hs
  rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at h'

def choiceVec (p : ℕ) [Fact p.Prime] (T : Finset (Fin l × Fin n)) (a : Fin l) : 𝔽 p n :=
  fun j => if (a,j) ∈ T then 1 else 0

lemma sum_choice (e : Fin l → (𝔽 p n ≃ₗ[ZMod p] 𝔽 p n))
    (T : Finset (Fin l × Fin n)) (i : Fin n) :
    ∑ x ∈ T, rows e i x = (∑ a, e a (choiceVec p T a)) i := by
  have h : ∑ x ∈ T, rows e i x =
      ∑ x : Fin l × Fin n, if x ∈ T then rows e i x else 0 := by
    rw [sum_ite_mem,univ_inter]
  rw [h,Fintype.sum_prod_type,Finset.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [← row_eval]
  simp only [choiceVec,rows,mul_ite,mul_one,mul_zero]

end
end CubeBasis.CubeEnd

namespace CubeBasis
open CubeEnd Green26
open scoped Pointwise

theorem fromTop (h : TopTheorem) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (A : Fin (2*p-2) → Set (𝔽 p n)) (hA : ∀ i, IsCube (A i)) :
    ∑ i, A i = Set.univ := by
  classical
  choose e he using hA
  let K := AlgebraicClosure (ZMod p)
  let φ := algebraMap (ZMod p) K
  have hn := h _ _ K p (extendRows φ (rows e)) (cover_rows e φ)
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨T,hT⟩ := residues φ (rows e) y hn
  apply (Set.mem_finsetSum _ _ _).mpr
  refine ⟨fun a => e a (choiceVec p T a),?_,?_⟩
  · intro a _
    rw [he a]
    refine ⟨choiceVec p T a,fun j => ?_,rfl⟩
    simp only [choiceVec]
    split <;> simp
  · funext i
    exact (sum_choice e T i).symm.trans (hT i)

end CubeBasis

open scoped Pointwise in
theorem CubeBasis.all_primes (p : ℕ) [Fact p.Prime] (n : ℕ)
    (A : Fin (2*p-2) → Set (𝔽 p n)) (hA : ∀ i, Green26.IsCube (A i)) :
    ∑ i, A i = Set.univ :=
  CubeBasis.fromTop
    (CubeBasis.top_theorem CubeBasis.rankOne CubeBasis.rankDrop CubeBasis.tensorStep)
    p n A hA

theorem OMA.solution : type_of% @Green26.green_26.variants.open := by
  intro p hp
  exact ⟨2*p-2, CubeBasis.all_primes p⟩
