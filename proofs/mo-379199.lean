import OMAStatements.S_mo_379199

-- Problem: A characterisation of symmetric algebras using Hochschild (co)homology
-- Credit: @magician-blue

namespace OMA.S_mo_379199

open CategoryTheory MulOpposite TensorProduct

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

private lemma diag_tmul (a b x : A) :
    TensorProduct.Algebra.moduleAux (a ⊗ₜ[K] op b) x = a * x * b := by
  rw [TensorProduct.Algebra.moduleAux_apply]
  exact (mul_assoc a x b).symm

private lemma dual_tmul (a b x : A) (φ : DualBimodule K A) :
    ((a ⊗ₜ[K] op b) • φ).toDual x = φ.toDual (b * x * a) := by
  change (TensorProduct.Algebra.moduleAux (a ⊗ₜ[K] op b) φ).toDual x = _
  rw [TensorProduct.Algebra.moduleAux_apply]
  change φ.toDual (b * (x * a)) = φ.toDual (b * x * a)
  rw [mul_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-314142.lean#L1200
private def traceMap (τ : Module.Dual K A) : A →ₗ[K] Module.Dual K A where
  toFun a := τ.comp (LinearMap.mulRight K a)
  map_add' a b := by ext; simp [mul_add]
  map_smul' r a := by ext; simp

theorem symmetric_iff_traceMap_bijective :
    Nonempty (diagBimodule K A ≅ dualBimodule K A) ↔
      ∃ τ : Module.Dual K A, (∀ x y, τ (x * y) = τ (y * x)) ∧
        Function.Bijective (traceMap τ) := by
  constructor
  · rintro ⟨i⟩
    let f := i.hom.hom
    let fA : A → DualBimodule K A := fun a => f a
    let τ : Module.Dual K A := (fA 1).toDual
    have eq_left (a x : A) : (fA a).toDual x = τ (x * a) := by
      have h := f.map_smul (a ⊗ₜ[K] op (1 : A))
        (show (diagBimodule K A : Type) from (1 : A))
      change fA (TensorProduct.Algebra.moduleAux (a ⊗ₜ[K] op (1 : A)) (1 : A)) =
        (a ⊗ₜ[K] op (1 : A)) • fA 1 at h
      rw [diag_tmul, mul_one, mul_one] at h
      calc
        (fA a).toDual x = ((a ⊗ₜ[K] op (1 : A)) • fA 1).toDual x :=
          congrArg (fun φ : DualBimodule K A => φ.toDual x) h
        _ = τ (x * a) := by rw [dual_tmul, one_mul]
    have eq_right (a x : A) : (fA a).toDual x = τ (a * x) := by
      have h := f.map_smul ((1 : A) ⊗ₜ[K] op a)
        (show (diagBimodule K A : Type) from (1 : A))
      change fA (TensorProduct.Algebra.moduleAux ((1 : A) ⊗ₜ[K] op a) (1 : A)) =
        ((1 : A) ⊗ₜ[K] op a) • fA 1 at h
      rw [diag_tmul, mul_one, one_mul] at h
      calc
        (fA a).toDual x = (((1 : A) ⊗ₜ[K] op a) • fA 1).toDual x :=
          congrArg (fun φ : DualBimodule K A => φ.toDual x) h
        _ = τ (a * x) := by rw [dual_tmul, mul_one]
    refine ⟨τ, fun x y => (eq_left y x).symm.trans (eq_right y x), ?_⟩
    have hf (a : A) : traceMap τ a = (fA a).toDual := by
      ext x
      exact (eq_left a x).symm
    have heq : (traceMap τ : A → Module.Dual K A) = f := funext hf
    rw [heq]
    exact i.toLinearEquiv.bijective
  · rintro ⟨τ, hτ, hf⟩
    let g : diagBimodule K A →ₗ[A ⊗[K] Aᵐᵒᵖ] dualBimodule K A :=
      { toFun := fun a => DualBimodule.ofDual (traceMap τ a)
        map_add' := (traceMap τ).map_add
        map_smul' := fun t a => by
          let aa : A := a
          change traceMap τ (TensorProduct.Algebra.moduleAux t aa) =
            (t • DualBimodule.ofDual (traceMap τ aa)).toDual
          induction t using TensorProduct.induction_on with
          | zero =>
            rw [map_zero, LinearMap.zero_apply, map_zero]
            change (0 : DualBimodule K A) =
              (0 : A ⊗[K] Aᵐᵒᵖ) • DualBimodule.ofDual (traceMap τ aa)
            exact (zero_smul (A ⊗[K] Aᵐᵒᵖ) (DualBimodule.ofDual (traceMap τ aa))).symm
          | tmul b c =>
            rw [← op_unop c, diag_tmul]
            ext x
            rw [show ((b ⊗ₜ[K] op c.unop) • DualBimodule.ofDual (traceMap τ aa)).toDual x =
              τ (c.unop * x * b * aa) from dual_tmul b c.unop x _]
            change τ (x * (b * aa * c.unop)) = τ (c.unop * x * b * aa)
            simpa only [mul_assoc] using (hτ c.unop (x * b * aa)).symm
          | add t u ht hu =>
            rw [map_add, LinearMap.add_apply, map_add, ht, hu, add_smul]
            rfl }
    exact ⟨(LinearEquiv.ofBijective g hf).toModuleIso⟩

theorem no_symmetry_of_commutator (z : A) (hz : z ≠ 0)
    (h : ∀ a : A, ∃ x y : A, a * z = x * y - y * x) :
    ¬ Nonempty (diagBimodule K A ≅ dualBimodule K A) := by
  intro hs
  obtain ⟨τ, hτ, hinj, _⟩ := symmetric_iff_traceMap_bijective.mp hs
  apply hz
  apply hinj
  ext a
  obtain ⟨x, y, he⟩ := h a
  change τ (a * z) = τ (a * 0)
  rw [he, map_sub, hτ, sub_self, mul_zero, map_zero]

end OMA.S_mo_379199

namespace OMA.Mo379199

open CategoryTheory MulOpposite TensorProduct

private abbrev K := ZMod 2

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem twice_zero (r : K) : r + r = 0 := by
  fin_cases r <;> decide

private theorem zero_or_one (r : K) : r = 0 ∨ r = 1 := by
  have h : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  exact h r

/-- Coordinates on the basis consisting of the two vertex idempotents,
the loop, the two opposite arrows, and their nonzero length-two product. -/
structure A where
  e : K
  f : K
  x : K
  a : K
  b : K
  z : K

private abbrev Coordinates := K × K × K × K × K × K

private def coeff (v : A) : Coordinates := (v.e, v.f, v.x, v.a, v.b, v.z)

private theorem coeff_injective : Function.Injective coeff := by
  intro u v h
  cases u
  cases v
  simpa [coeff] using h

private theorem ext {u v : A} (he : u.e = v.e) (hf : u.f = v.f)
    (hx : u.x = v.x) (ha : u.a = v.a) (hb : u.b = v.b) (hz : u.z = v.z) : u = v :=
  coeff_injective (Prod.ext he (Prod.ext hf (Prod.ext hx (Prod.ext ha (Prod.ext hb hz)))))

instance : Add A :=
  ⟨fun u v => ⟨u.e + v.e, u.f + v.f, u.x + v.x, u.a + v.a, u.b + v.b, u.z + v.z⟩⟩

instance : Neg A := ⟨fun u => ⟨-u.e, -u.f, -u.x, -u.a, -u.b, -u.z⟩⟩
instance : Zero A := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : One A := ⟨⟨1, 1, 0, 0, 0, 0⟩⟩

instance : Mul A := ⟨fun u v =>
  ⟨u.e * v.e,
    u.f * v.f,
    u.e * v.x + u.x * v.e,
    u.e * v.a + u.a * v.f,
    u.f * v.b + u.b * v.e,
    u.e * v.z + u.z * v.e + u.x * v.x + u.a * v.b⟩⟩

@[simp] private theorem add_e (u v : A) : (u + v).e = u.e + v.e := rfl
@[simp] private theorem add_f (u v : A) : (u + v).f = u.f + v.f := rfl
@[simp] private theorem add_x (u v : A) : (u + v).x = u.x + v.x := rfl
@[simp] private theorem add_a (u v : A) : (u + v).a = u.a + v.a := rfl
@[simp] private theorem add_b (u v : A) : (u + v).b = u.b + v.b := rfl
@[simp] private theorem add_z (u v : A) : (u + v).z = u.z + v.z := rfl
@[simp] private theorem neg_e (v : A) : (-v).e = -v.e := rfl
@[simp] private theorem neg_f (v : A) : (-v).f = -v.f := rfl
@[simp] private theorem neg_x (v : A) : (-v).x = -v.x := rfl
@[simp] private theorem neg_a (v : A) : (-v).a = -v.a := rfl
@[simp] private theorem neg_b (v : A) : (-v).b = -v.b := rfl
@[simp] private theorem neg_z (v : A) : (-v).z = -v.z := rfl
@[simp] private theorem zero_e  : (0 : A).e = 0 := rfl
@[simp] private theorem zero_f  : (0 : A).f = 0 := rfl
@[simp] private theorem zero_x  : (0 : A).x = 0 := rfl
@[simp] private theorem zero_a  : (0 : A).a = 0 := rfl
@[simp] private theorem zero_b  : (0 : A).b = 0 := rfl
@[simp] private theorem zero_z  : (0 : A).z = 0 := rfl
@[simp] private theorem one_e  : (1 : A).e = 1 := rfl
@[simp] private theorem one_f  : (1 : A).f = 1 := rfl
@[simp] private theorem one_x  : (1 : A).x = 0 := rfl
@[simp] private theorem one_a  : (1 : A).a = 0 := rfl
@[simp] private theorem one_b  : (1 : A).b = 0 := rfl
@[simp] private theorem one_z  : (1 : A).z = 0 := rfl
@[simp] private theorem mul_e (u v : A) : (u * v).e = u.e * v.e := rfl
@[simp] private theorem mul_f (u v : A) : (u * v).f = u.f * v.f := rfl
@[simp] private theorem mul_x (u v : A) : (u * v).x = u.e * v.x + u.x * v.e := rfl
@[simp] private theorem mul_a (u v : A) : (u * v).a = u.e * v.a + u.a * v.f := rfl
@[simp] private theorem mul_b (u v : A) : (u * v).b = u.f * v.b + u.b * v.e := rfl
@[simp] private theorem mul_z (u v : A) : (u * v).z = u.e * v.z + u.z * v.e + u.x * v.x + u.a * v.b := rfl

instance : Ring A := Ring.ofMinimalAxioms
  (fun u v w => by apply ext <;> simp [add_assoc])
  (fun v => by apply ext <;> simp)
  (fun v => by apply ext <;> simp [twice_zero])
  (fun u v w => by apply ext <;> simp <;> ring)
  (fun v => by apply ext <;> simp)
  (fun v => by apply ext <;> simp)
  (fun u v w => by apply ext <;> simp <;> ring)
  (fun u v w => by apply ext <;> simp <;> ring)

private def scalarData (r : K) : A := ⟨r, r, 0, 0, 0, 0⟩

private def scalars : K →+* A where
  toFun := scalarData
  map_one' := rfl
  map_zero' := rfl
  map_mul' r s := by apply ext <;> simp [scalarData]
  map_add' r s := by apply ext <;> simp [scalarData]

instance : Algebra K A where
  algebraMap := scalars
  smul r v := ⟨r * v.e, r * v.f, r * v.x, r * v.a, r * v.b, r * v.z⟩
  commutes' r v := by
    change scalarData r * v = v * scalarData r
    apply ext <;> simp [scalarData, mul_comm]
  smul_def' r v := by
    change (⟨r * v.e, r * v.f, r * v.x, r * v.a, r * v.b, r * v.z⟩ : A) =
      scalarData r * v
    apply ext <;> simp [scalarData]

private def coordinates : A ≃ₗ[K] Coordinates where
  toFun := coeff
  invFun u := ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2⟩
  left_inv u := by cases u; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional K A := coordinates.symm.finiteDimensional
instance : Nontrivial A := coordinates.toEquiv.nontrivial

private def e₀ : A := ⟨1, 0, 0, 0, 0, 0⟩
private def e₁ : A := ⟨0, 1, 0, 0, 0, 0⟩
private def x₀ : A := ⟨0, 0, 1, 0, 0, 0⟩
private def a₀ : A := ⟨0, 0, 0, 1, 0, 0⟩
private def b₀ : A := ⟨0, 0, 0, 0, 1, 0⟩
private def z₀ : A := ⟨0, 0, 0, 0, 0, 1⟩

theorem candidate_nonsymmetric :
    ¬ Nonempty (OMA.S_mo_379199.diagBimodule K A ≅ OMA.S_mo_379199.dualBimodule K A) := by
  apply OMA.S_mo_379199.no_symmetry_of_commutator z₀
  · intro h
    have hn : (1 : K) = 0 := congrArg A.z h
    exact one_ne_zero hn
  · intro v
    refine ⟨⟨0, 0, 0, v.e, 0, 0⟩, b₀, ?_⟩
    apply ext <;> simp [z₀, b₀, sub_eq_add_neg]

theorem candidate_connected :
    ∀ v ∈ Subalgebra.center K A, IsIdempotentElem v → v = 0 ∨ v = 1 := by
  intro v hv hi
  have hc : ∀ y : A, y * v = v * y := Subalgebra.mem_center_iff.mp hv
  have ha : v.a = 0 := by
    have h := congrArg A.a (hc e₀)
    change 1 * v.a + 0 * v.f = v.e * 0 + v.a * 0 at h
    simpa using h
  have hb : v.b = 0 := by
    have h := congrArg A.b (hc e₀)
    change 0 * v.b + 0 * v.e = v.f * 0 + v.b * 1 at h
    simpa using h.symm
  have he : v.f = v.e := by
    have h := congrArg A.a (hc a₀)
    change 0 * v.a + 1 * v.f = v.e * 1 + v.a * 0 at h
    simpa using h
  have hx : v.x = 0 := by
    have hx' := congrArg A.x hi
    change v.e * v.x + v.x * v.e = v.x at hx'
    rw [mul_comm v.x, twice_zero] at hx'
    exact hx'.symm
  have hz : v.z = 0 := by
    have hz' := congrArg A.z hi
    change v.e * v.z + v.z * v.e + v.x * v.x + v.a * v.b = v.z at hz'
    rw [mul_comm v.z, twice_zero, hx, ha] at hz'
    simpa using hz'.symm
  rcases zero_or_one v.e with h | h
  · exact Or.inl (ext h (he.trans h) hx ha hb hz)
  · exact Or.inr (ext h (he.trans h) hx ha hb hz)

end OMA.Mo379199

namespace OMA.Mo379199

open CategoryTheory MulOpposite TensorProduct

private abbrev B := A ⊗[K] Aᵐᵒᵖ

private theorem add_self_zero {M : Type*} [AddCommMonoid M] [Module K M] (m : M) :
    m + m = 0 := by
  calc
    m + m = ((1 : K) + 1) • m := by simp [add_smul]
    _ = 0 := by rw [twice_zero, zero_smul]

private def s : A := ⟨0, 0, 1, 1, 1, 0⟩

private theorem s_squared : s * s = 0 := by
  apply ext <;> decide

@[simp] private theorem e₀_sq : e₀ * e₀ = e₀ := by apply ext <;> decide
@[simp] private theorem e₁_sq : e₁ * e₁ = e₁ := by apply ext <;> decide
@[simp] private theorem e₀_e₁ : e₀ * e₁ = 0 := by apply ext <;> decide
@[simp] private theorem e₁_e₀ : e₁ * e₀ = 0 := by apply ext <;> decide
@[simp] private theorem e₁_s : e₁ * s = b₀ := by apply ext <;> decide
@[simp] private theorem s_e₁ : s * e₁ = a₀ := by apply ext <;> decide
@[simp] private theorem b₀_e₁ : b₀ * e₁ = 0 := by apply ext <;> decide
@[simp] private theorem e₁_a₀ : e₁ * a₀ = 0 := by apply ext <;> decide

private noncomputable def q : B := e₁ ⊗ₜ[K] op e₁

private noncomputable def p : ℕ → B
  | 0 => e₀ ⊗ₜ[K] op e₀ + q
  | 1 => 1 + q
  | _ + 2 => 1

private noncomputable def δ : B := s ⊗ₜ[K] op (1 : A) + (1 : A) ⊗ₜ[K] op s

private theorem p_idempotent (n : ℕ) : p n * p n = p n := by
  rcases n with _ | _ | n
  · simp [p, q, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]
  · have hq : q * q = q := by simp [q, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]
    change (1 + q) * (1 + q) = 1 + q
    calc
      (1 + q) * (1 + q) = (1 + q) + (q + q) := by
        simp [add_mul, mul_add, hq]
      _ = 1 + q := by rw [add_self_zero, add_zero]
  · exact one_mul 1

private theorem δ_squared : δ * δ = 0 := by
  simp [δ, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul,
    s_squared, add_self_zero]

private theorem q_δ_p_zero : q * δ * p 0 = 0 := by
  simp [δ, p, q, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]

private noncomputable def P (n : ℕ) : Submodule B B :=
  (LinearMap.mulRight B (p n)).range

private theorem P_fixed {n : ℕ} (r : P n) : (r : B) * p n = (r : B) := by
  obtain ⟨b, hb⟩ := r.property
  change b * p n = (r : B) at hb
  rw [← hb, mul_assoc, p_idempotent]

private noncomputable def project (n : ℕ) : B →ₗ[B] P n :=
  (LinearMap.mulRight B (p n)).rangeRestrict

private theorem projective_P (n : ℕ) : Module.Projective B (P n) := by
  apply Module.Projective.of_split (P n).subtype (project n)
  ext r
  exact P_fixed r

private noncomputable def boundary (n : ℕ) : P (n + 1) →ₗ[B] P n :=
  (project n).comp ((LinearMap.mulRight B δ).comp (P (n + 1)).subtype)

private theorem boundary_apply (n : ℕ) (r : P (n + 1)) :
    (boundary n r : B) = (r : B) * δ * p n := rfl

private theorem boundary_squared (n : ℕ) :
    (boundary n).comp (boundary (n + 1)) = 0 := by
  ext r
  change (boundary n (boundary (n + 1) r) : B) = 0
  rw [boundary_apply, boundary_apply]
  rcases n with _ | _ | n
  · change ((r : B) * δ * (1 + q)) * δ * p 0 = 0
    rw [mul_add, add_mul, add_mul, mul_one]
    rw [mul_assoc (r : B) δ δ, δ_squared, mul_zero, zero_mul, zero_add]
    calc
      (r : B) * δ * q * δ * p 0 = ((r : B) * δ) * (q * δ * p 0) := by
        simp only [mul_assoc]
      _ = 0 := by rw [q_δ_p_zero, mul_zero]
  · change _ * δ * 1 * δ * (1 + q) = 0
    rw [mul_one, mul_assoc _ δ δ, δ_squared, mul_zero, zero_mul]
  · change _ * δ * 1 * δ * 1 = 0
    rw [mul_one, mul_one, mul_assoc, δ_squared, mul_zero]

private def h : A →ₗ[K] A where
  toFun v := ⟨v.x, v.b, 0, v.z, 0, 0⟩
  map_add' u v := by apply ext <;> rfl
  map_smul' r v := by
    rcases zero_or_one r with rfl | rfl
    · simp only [RingHom.id_apply, zero_smul]
      rfl
    · simp only [RingHom.id_apply, one_smul]

@[simp] private theorem h_e (v : A) : (h v).e = v.x := rfl
@[simp] private theorem h_f (v : A) : (h v).f = v.b := rfl
@[simp] private theorem h_x (v : A) : (h v).x = 0 := rfl
@[simp] private theorem h_a (v : A) : (h v).a = v.z := rfl
@[simp] private theorem h_b (v : A) : (h v).b = 0 := rfl
@[simp] private theorem h_z (v : A) : (h v).z = 0 := rfl

private theorem h_contract (v : A) : h v * s + h (v * s) = v := by
  apply ext <;> simp [s, ← add_assoc, twice_zero]

private theorem h_e₁ (v : A) : h (v * e₁) = 0 := by
  apply ext <;> simp [e₁]

private noncomputable def H : B →ₗ[K] B := TensorProduct.map h LinearMap.id

private theorem H_tmul (u v : A) : H (u ⊗ₜ[K] op v) = h u ⊗ₜ[K] op v := by
  simp [H]

private theorem tmul_δ (u v : A) :
    (u ⊗ₜ[K] op v) * δ = (u * s) ⊗ₜ[K] op v + u ⊗ₜ[K] op (s * v) := by
  simp [δ, mul_add, Algebra.TensorProduct.tmul_mul_tmul]

private theorem H_contract (r : B) : H r * δ + H (r * δ) = r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    obtain ⟨b, rfl⟩ := op_surjective b
    rw [H_tmul, tmul_δ, tmul_δ, map_add, H_tmul, H_tmul,
      add_add_add_comm, ← add_tmul, h_contract, add_self_zero, add_zero]
  | add u v hu hv =>
    simp only [map_add, add_mul]
    rw [add_add_add_comm, hu, hv]

private theorem H_q (r : B) : H (r * q) = 0 := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    obtain ⟨b, rfl⟩ := op_surjective b
    simp [q, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, H_tmul, h_e₁]
  | add u v hu hv => simp [add_mul, hu, hv]

private theorem right_δ_exact (r : B) (hr : r * δ = 0) : H r * δ = r := by
  simpa [hr] using H_contract r

private theorem projected_δ_kernel (r : B) (hr : r * δ * (1 + q) = 0) : r * δ = 0 := by
  set t := r * δ
  have hz : t + t * q = 0 := by simpa [mul_add] using hr
  have ht : t * q = t := by
    calc
      t * q = (t + t) + t * q := by rw [add_self_zero, zero_add]
      _ = t := by rw [add_assoc, hz, add_zero]
  have ht' : H t = 0 := by rw [← ht, H_q]
  have ht'' : t * δ = 0 := by
    change (r * δ) * δ = 0
    rw [mul_assoc, δ_squared, mul_zero]
  simpa [ht', ht''] using (H_contract t).symm

private theorem boundary_exact_succ (n : ℕ) (v : P (n + 2))
    (hv : boundary (n + 1) v = 0) :
    ∃ w : P (n + 3), boundary (n + 2) w = v := by
  have hvδ : (v : B) * δ = 0 := by
    have hz := congrArg (fun x : P (n + 1) => (x : B)) hv
    change (v : B) * δ * p (n + 1) = 0 at hz
    cases n with
    | zero => exact projected_δ_kernel (v : B) hz
    | succ n => simpa [p] using hz
  refine ⟨project (n + 3) (H (v : B)), Subtype.ext ?_⟩
  change H (v : B) * 1 * δ * 1 = (v : B)
  simpa using right_δ_exact (v : B) hvδ

end OMA.Mo379199

namespace OMA.Mo379199

open CategoryTheory Module MulOpposite TensorProduct

private def basisData : Fin 6 → A := ![e₀, e₁, x₀, a₀, b₀, z₀]

private def coordinatesFin : A ≃ₗ[K] (Fin 6 → K) where
  toFun v := ![v.e, v.f, v.x, v.a, v.b, v.z]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
  left_inv v := by cases v; rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' u v := by funext i; fin_cases i <;> rfl
  map_smul' r v := by funext i; fin_cases i <;> rfl

private noncomputable def basisA : Basis (Fin 6) K A := Basis.ofEquivFun coordinatesFin

private theorem basisA_apply (i : Fin 6) : basisA i = basisData i := by
  simp only [basisA, Basis.coe_ofEquivFun]
  fin_cases i <;> apply ext <;> decide

private noncomputable def basisB : Basis (Fin 6 × Fin 6) K B :=
  basisA.tensorProduct (basisA.map (MulOpposite.opLinearEquiv K))

private theorem basisB_apply (i j : Fin 6) :
    basisB (i, j) = basisData i ⊗ₜ[K] op (basisData j) := by
  simp [basisB, basisA_apply]

private theorem basisB_coord_tmul (u v : A) (i j : Fin 6) :
    basisB.equivFun (u ⊗ₜ[K] op v) (i, j) = coordinatesFin u i * coordinatesFin v j := by
  simp [basisB, basisA, Basis.equivFun_apply, Basis.ofEquivFun_repr_apply, smul_eq_mul, mul_comm]

private theorem ext_B {M : Type*} [AddCommMonoid M] [Module K M] {f g : B →ₗ[K] M}
    (h : ∀ i j : Fin 6, f (basisData i ⊗ₜ[K] op (basisData j)) =
      g (basisData i ⊗ₜ[K] op (basisData j))) : f = g :=
  basisB.ext fun i => by
    obtain ⟨i, j⟩ := i
    rw [basisB_apply]
    exact h i j

private theorem e₀_e₁_add : e₀ + e₁ = 1 := rfl

private noncomputable def evaluationOne : B →ₗ[B] OMA.S_mo_379199.diagBimodule K A :=
  LinearMap.toSpanSingleton B _ (show (OMA.S_mo_379199.diagBimodule K A : Type) from (1 : A))

private noncomputable def evalOnA : B →+ A where
  toFun r := evaluationOne r
  map_zero' := evaluationOne.map_zero
  map_add' := evaluationOne.map_add

private theorem evaluationOne_tmul (u v : A) :
    evalOnA (u ⊗ₜ[K] op v) = u * v := by
  change TensorProduct.Algebra.moduleAux (u ⊗ₜ[K] op v) (1 : A) = u * v
  rw [TensorProduct.Algebra.moduleAux_apply]
  change u * (1 * v) = _
  rw [one_mul]

private theorem evaluationOne_p_zero : evalOnA (p 0) = 1 := by
  change evalOnA (e₀ ⊗ₜ[K] op e₀ + e₁ ⊗ₜ[K] op e₁) = 1
  rw [map_add]
  rw [evaluationOne_tmul, evaluationOne_tmul, e₀_sq, e₁_sq, e₀_e₁_add]

private noncomputable def augmentation :
    P 0 →ₗ[B] OMA.S_mo_379199.diagBimodule K A :=
  evaluationOne.comp (P 0).subtype

private theorem augmentation_surjective : Function.Surjective augmentation := by
  intro u
  let r : B := (show A from u) ⊗ₜ[K] op (1 : A)
  refine ⟨project 0 r, ?_⟩
  change evaluationOne (r * p 0) = u
  rw [← smul_eq_mul, map_smul]
  have hp : evaluationOne (p 0) =
      (show (OMA.S_mo_379199.diagBimodule K A : Type) from (1 : A)) := evaluationOne_p_zero
  rw [hp]
  change evaluationOne r = u
  exact (evaluationOne_tmul (show A from u) 1).trans (mul_one (show A from u))

private theorem evaluationOne_δ : evalOnA δ = 0 := by
  unfold δ
  rw [map_add]
  rw [evaluationOne_tmul, evaluationOne_tmul, one_mul, mul_one, add_self_zero]

private theorem augmentation_comp_boundary : augmentation.comp (boundary 0) = 0 := by
  ext r
  change evaluationOne ((r : B) * δ * p 0) = 0
  rw [← smul_eq_mul, map_smul]
  have hp : evaluationOne (p 0) =
      (show (OMA.S_mo_379199.diagBimodule K A : Type) from (1 : A)) := evaluationOne_p_zero
  rw [hp]
  change evaluationOne ((r : B) * δ) = 0
  rw [← smul_eq_mul, map_smul]
  have hδ : evaluationOne δ = 0 := evaluationOne_δ
  rw [hδ, smul_zero]

end OMA.Mo379199

namespace OMA.Mo379199

open CategoryTheory Module

variable {M : Type*} [AddCommGroup M] [Module B M]

private def fixed (n : ℕ) : AddSubgroup M where
  carrier := {m | p n • m = m}
  zero_mem' := smul_zero _
  add_mem' := by
    intro a b ha hb
    change p n • (a + b) = a + b
    rw [smul_add, ha, hb]
  neg_mem' := by
    intro a ha
    change p n • -a = -a
    rw [smul_neg, ha]

private theorem scalar_project (n : ℕ) (r : B) : r • project n 1 = project n r := by
  apply Subtype.ext
  change r * (1 * p n) = r * p n
  rw [one_mul]

private theorem project_coe (n : ℕ) (u : P n) :
    project n (u : B) = u :=
  Subtype.ext (P_fixed u)

private noncomputable def evaluate (n : ℕ) :
    (P n →ₗ[B] M) ≃+ fixed (M := M) n where
  toFun f := ⟨f (project n 1), by
    change p n • f (project n 1) = f (project n 1)
    rw [← map_smul, scalar_project]
    congr 1
    apply Subtype.ext
    change p n * p n = 1 * p n
    rw [p_idempotent, one_mul]⟩
  invFun m := (LinearMap.toSpanSingleton B M (m : M)).comp (P n).subtype
  left_inv f := by
    apply LinearMap.ext
    intro u
    change (u : B) • f (project n 1) = f u
    rw [← map_smul, scalar_project, project_coe]
  right_inv m := by
    apply Subtype.ext
    change (1 * p n) • (m : M) = (m : M)
    rw [one_mul]
    exact m.property
  map_add' _ _ := rfl

private theorem evaluate_boundary (n : ℕ) (f : P n →ₗ[B] M) :
    (evaluate (n + 1) (f.comp (boundary n)) : M) =
      (p (n + 1) * δ) • (evaluate n f : M) := by
  change f (boundary n (project (n + 1) 1)) = (p (n + 1) * δ) • f (project n 1)
  rw [← map_smul, scalar_project]
  congr 1
  apply Subtype.ext
  change 1 * p (n + 1) * δ * p n = p (n + 1) * δ * p n
  rw [one_mul]

end OMA.Mo379199

namespace OMA.Mo379199

open CategoryTheory CategoryTheory.Abelian

section ExtDimensions

variable {C : Type*} [Category C] [Abelian C] [Linear K C]
  {X : C} (R : ProjectiveResolution X) (Y : C)

private def precomposeBoundary (n : ℕ) :
    (R.complex.X n ⟶ Y) →ₗ[K] (R.complex.X (n + 1) ⟶ Y) where
  toFun f := R.complex.d (n + 1) n ≫ f
  map_add' _ _ := by simp
  map_smul' r f := by simp

private theorem cycle_spec (n : ℕ) (f : (precomposeBoundary R Y n).ker) :
    R.complex.d (n + 1) n ≫ f.val = 0 :=
  LinearMap.mem_ker.mp f.property

variable [HasExt C]

private noncomputable def cyclesToExt (n : ℕ) :
    (precomposeBoundary R Y n).ker →ₗ[K] Ext X Y n where
  toFun f := R.extMk f.val (n + 1) rfl (cycle_spec R Y n f)
  map_add' f g := by
    exact (R.add_extMk f.val g.val (n + 1) rfl
      (cycle_spec R Y n f) (cycle_spec R Y n g)).symm
  map_smul' r f := by
    rcases zero_or_one r with rfl | rfl
    · simp only [RingHom.id_apply, zero_smul]
      exact R.extMk_zero (n + 1) rfl
    · simp only [RingHom.id_apply, one_smul]

private theorem cyclesToExt_surjective (n : ℕ) :
    Function.Surjective (cyclesToExt R Y n) := by
  intro x
  obtain ⟨f, hf, he⟩ := R.extMk_surjective x (n + 1) rfl
  exact ⟨⟨f, hf⟩, he⟩

private theorem finiteExt_of_finiteHom (n : ℕ) [FiniteDimensional K (R.complex.X n ⟶ Y)] :
    FiniteDimensional K (Ext X Y n) :=
  FiniteDimensional.of_surjective (cyclesToExt R Y n) (cyclesToExt_surjective R Y n)

private def boundaryToCycles (n : ℕ) :
    (R.complex.X n ⟶ Y) →ₗ[K] (precomposeBoundary R Y (n + 1)).ker :=
  (precomposeBoundary R Y n).codRestrict _ fun f => by
    change R.complex.d (n + 2) (n + 1) ≫ R.complex.d (n + 1) n ≫ f = 0
    rw [← Category.assoc, HomologicalComplex.d_comp_d]
    simp

private theorem cyclesToExt_ker (n : ℕ) :
    (cyclesToExt R Y (n + 1)).ker = (boundaryToCycles R Y n).range := by
  ext f
  constructor
  · intro hf
    have hz : R.extMk f.val (n + 2) rfl (cycle_spec R Y (n + 1) f) = 0 := hf
    obtain ⟨g, hg⟩ := (R.extMk_eq_zero_iff f.val (n + 2) rfl
      (cycle_spec R Y (n + 1) f) n rfl).mp hz
    exact ⟨g, Subtype.ext hg⟩
  · rintro ⟨g, hg⟩
    have hcomp : R.complex.d (n + 1) n ≫ g = f.val :=
      congrArg Subtype.val hg
    exact (R.extMk_eq_zero_iff f.val (n + 2) rfl
      (cycle_spec R Y (n + 1) f) n rfl).mpr ⟨g, hcomp⟩

private theorem ext_finrank_succ (n : ℕ)
    [FiniteDimensional K (R.complex.X (n + 1) ⟶ Y)] :
    Module.finrank K (Ext X Y (n + 1)) +
        Module.finrank K (precomposeBoundary R Y n).range +
        Module.finrank K (precomposeBoundary R Y (n + 1)).range =
      Module.finrank K (R.complex.X (n + 1) ⟶ Y) := by
  let := finiteExt_of_finiteHom R Y (n + 1)
  have hcomp :
      (precomposeBoundary R Y (n + 1)).ker.subtype.comp (boundaryToCycles R Y n) =
        precomposeBoundary R Y n := rfl
  have hker : Module.finrank K (cyclesToExt R Y (n + 1)).ker =
      Module.finrank K (precomposeBoundary R Y n).range := by
    rw [cyclesToExt_ker, ← hcomp, LinearMap.range_comp, Submodule.finrank_map_subtype_eq]
  have h1 := (cyclesToExt R Y (n + 1)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (cyclesToExt_surjective R Y (n + 1)),
    finrank_top, hker] at h1
  have h2 := (precomposeBoundary R Y (n + 1)).finrank_range_add_finrank_ker
  omega

end ExtDimensions

end OMA.Mo379199

namespace OMA.Mo379199

open CategoryTheory CategoryTheory.Limits HomologicalComplex

private noncomputable def complex : ChainComplex (ModuleCat B) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of B (P n))
    (fun n => ModuleCat.ofHom (boundary n)) (fun n =>
      ModuleCat.hom_ext (boundary_squared n))

private theorem complex_boundary (n : ℕ) :
    complex.d (n + 1) n = ModuleCat.ofHom (boundary n) :=
  ChainComplex.of_d (fun n => ModuleCat.of B (P n)) (fun n => ModuleCat.ofHom (boundary n)) n

private noncomputable def augHom : complex.X 0 ⟶ OMA.S_mo_379199.diagBimodule K A :=
  ConcreteCategory.ofHom (C := ModuleCat B) augmentation

private theorem complex_augmentation_comp : complex.d 1 0 ≫ augHom = 0 := by
  rw [complex_boundary 0]
  ext r
  exact DFunLike.congr_fun augmentation_comp_boundary r

private noncomputable def augmented :
    complex ⟶ (ChainComplex.single₀ (ModuleCat B)).obj (OMA.S_mo_379199.diagBimodule K A) :=
  HomologicalComplex.mkHomToSingle augHom (fun i hi => by
    have hi' : i = 1 := by simpa using hi.symm
    subst i
    exact complex_augmentation_comp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-314142.lean#L817
private noncomputable def augmentationCokernel
    (exact_zero : ∀ v : P 0, augmentation v = 0 → ∃ w : P 1, boundary 0 w = v) :
    IsColimit (CokernelCofork.ofπ augHom complex_augmentation_comp) := by
  let S := ShortComplex.mk _ _ complex_augmentation_comp
  have h : S.Exact := by
    apply (ShortComplex.moduleCat_exact_iff S).mpr
    intro v hv
    obtain ⟨w, hw⟩ := exact_zero v hv
    refine ⟨w, ?_⟩
    change (complex.d 1 0) w = v
    rw [complex_boundary 0]
    exact hw
  haveI : Epi S.g := (ModuleCat.epi_iff_surjective _).mpr augmentation_surjective
  exact h.gIsCokernel

private theorem augmented_quasiIsoAt_zero
    (exact_zero : ∀ v : P 0, augmentation v = 0 → ∃ w : P 1, boundary 0 w = v) :
    QuasiIsoAt augmented 0 := by
  let X := OMA.S_mo_379199.diagBimodule K A
  let L := (ChainComplex.single₀ (ModuleCat B)).obj X
  let C₁ := complex.opcyclesIsCokernel 1 0 (by simp)
  let e : complex.opcycles 0 ≅ X :=
    IsColimit.coconePointUniqueUpToIso C₁ (augmentationCokernel exact_zero)
  let e' : X ≅ L.opcycles 0 :=
    singleObjOpcyclesSelfIso (ComplexShape.down ℕ) 0 X
  have he : complex.pOpcycles 0 ≫ e.hom = augHom :=
    IsColimit.comp_coconePointUniqueUpToIso_hom C₁ (augmentationCokernel exact_zero)
      WalkingParallelPair.one
  have hπ : augmented.f 0 = augHom ≫ (singleObjXSelf (ComplexShape.down ℕ) 0 X).inv :=
    HomologicalComplex.mkHomToSingle_f _ _
  have hop : opcyclesMap augmented 0 = e.hom ≫ e'.hom := by
    rw [← cancel_epi (complex.pOpcycles 0), p_opcyclesMap, ← Category.assoc, he, hπ]
    exact Category.assoc _ _ _
  have hh : homologyMap augmented 0 =
      complex.isoHomologyι₀.hom ≫ e.hom ≫ e'.hom ≫ L.isoHomologyι₀.inv := by
    rw [← cancel_epi complex.isoHomologyι₀.inv, ChainComplex.isoHomologyι₀_inv_naturality, hop]
    simp
    rfl
  rw [quasiIsoAt_iff_isIso_homologyMap]
  rw [hh]
  infer_instance

private theorem complex_exact_succ (n : ℕ)
    (h : ∀ v : P (n + 1), boundary n v = 0 → ∃ w : P (n + 2), boundary (n + 1) w = v) :
    complex.ExactAt (n + 1) := by
  apply (complex.exactAt_iff' (i := n + 2) (j := n + 1) (k := n)
    (by exact (ComplexShape.down ℕ).prev_eq' rfl) (by simp)).mpr
  rw [ShortComplex.moduleCat_exact_iff]
  intro v hv
  have h₁ : boundary n v = 0 := by
    change (complex.d (n + 1) n) v = 0 at hv
    rw [complex_boundary] at hv
    exact hv
  obtain ⟨u, hu⟩ := h v h₁
  exact ⟨u, by
    change (complex.d (n + 2) (n + 1)) u = v
    rw [complex_boundary (n + 1)]
    exact hu⟩

private noncomputable def resolutionOfExactness
    (exact_zero : ∀ v : P 0, augmentation v = 0 → ∃ w : P 1, boundary 0 w = v)
    (exact_one : ∀ v : P 1, boundary 0 v = 0 → ∃ w : P 2, boundary 1 w = v) :
    ProjectiveResolution (OMA.S_mo_379199.diagBimodule K A) where
  complex := complex
  projective n := by
    let := projective_P n
    exact ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of B (P n))
  π := augmented
  quasiIso := ⟨fun n => by
    cases n with
    | zero => exact augmented_quasiIsoAt_zero exact_zero
    | succ n =>
        rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)]
        cases n with
        | zero => exact complex_exact_succ 0 exact_one
        | succ n => exact complex_exact_succ (n + 1) (boundary_exact_succ n)⟩

end OMA.Mo379199

namespace OMA.Mo379199

open CategoryTheory Module MulOpposite TensorProduct

private def productData : Fin 6 → Fin 6 → Option (Fin 6) :=
  ![![some 0, none, some 2, some 3, none, some 5],
    ![none, some 1, none, none, some 4, none],
    ![some 2, none, some 5, none, none, none],
    ![none, some 3, none, none, some 5, none],
    ![some 4, none, none, none, none, none],
    ![some 5, none, none, none, none, none]]

private theorem basis_mul (i j : Fin 6) :
    basisData i * basisData j = (productData i j).elim 0 basisData := by
  fin_cases i <;> fin_cases j <;> apply ext <;> decide

private noncomputable def pure (i j : Fin 6) : B :=
  basisData i ⊗ₜ[K] op (basisData j)

private theorem pure_mul (i j u v : Fin 6) :
    pure i j * pure u v = (productData i u).elim 0
      (fun l => (productData v j).elim 0 (pure l)) := by
  unfold pure
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, basis_mul, basis_mul]
  cases productData i u <;> cases productData v j <;> simp

private theorem p0_pure : p 0 = pure 0 0 + pure 1 1 := rfl

private theorem tmul_op_add (a b c : A) :
    a ⊗ₜ[K] op (b + c) = a ⊗ₜ[K] op b + a ⊗ₜ[K] op c :=
  tmul_add a (op b) (op c)

private theorem p1_pure : p 1 = pure 0 0 + pure 0 1 + pure 1 0 := by
  change 1 + (e₁ ⊗ₜ[K] op e₁) = _
  rw [Algebra.TensorProduct.one_def]
  change (1 : A) ⊗ₜ[K] op (1 : A) + (e₁ ⊗ₜ[K] op e₁) = _
  rw [← e₀_e₁_add]
  simp only [tmul_op_add, add_tmul]
  calc
    _ = pure 0 0 + pure 0 1 + pure 1 0 + (pure 1 1 + pure 1 1) := by
      change _ = (e₀ ⊗ₜ[K] op e₀) + (e₀ ⊗ₜ[K] op e₁) + (e₁ ⊗ₜ[K] op e₀) +
        ((e₁ ⊗ₜ[K] op e₁) + (e₁ ⊗ₜ[K] op e₁))
      ac_rfl
    _ = _ := by rw [add_self_zero, add_zero]

private theorem s_add : x₀ + a₀ + b₀ = s := rfl

private theorem δ_pure : δ =
    (pure 2 0 + pure 3 0 + pure 4 0) + (pure 2 1 + pure 3 1 + pure 4 1) +
      ((pure 0 2 + pure 1 2) + (pure 0 3 + pure 1 3) + (pure 0 4 + pure 1 4)) := by
  unfold δ
  rw [← e₀_e₁_add, ← s_add]
  simp only [tmul_op_add, add_tmul]
  change _ = ((x₀ ⊗ₜ[K] op e₀) + (a₀ ⊗ₜ[K] op e₀) + (b₀ ⊗ₜ[K] op e₀)) +
    ((x₀ ⊗ₜ[K] op e₁) + (a₀ ⊗ₜ[K] op e₁) + (b₀ ⊗ₜ[K] op e₁)) +
    (((e₀ ⊗ₜ[K] op x₀) + (e₁ ⊗ₜ[K] op x₀)) +
      ((e₀ ⊗ₜ[K] op a₀) + (e₁ ⊗ₜ[K] op a₀)) +
      ((e₀ ⊗ₜ[K] op b₀) + (e₁ ⊗ₜ[K] op b₀)))
  ac_rfl

private noncomputable def g0Column (i j : Fin 6) : B :=
  match i.val, j.val with
  | 0, 2 => pure 0 0
  | 0, 3 => pure 0 1
  | 0, 5 => pure 0 2 + pure 2 0
  | 1, 4 => pure 1 0
  | 2, 2 => pure 2 0
  | 2, 3 => pure 0 3
  | 2, 5 => pure 0 5
  | 3, 4 => pure 0 2 + pure 0 4 + pure 2 0
  | 4, 2 => pure 1 2
  | 4, 3 => pure 1 3
  | 4, 5 => pure 1 5
  | 5, 2 => pure 0 5 + pure 2 2
  | 5, 3 => pure 2 3
  | 5, 5 => pure 2 5
  | _, _ => 0

private noncomputable def G0 : B →ₗ[K] B :=
  basisB.constr K fun ij => g0Column ij.1 ij.2

private theorem G0_pure (i j : Fin 6) : G0 (pure i j) = g0Column i j := by
  rw [show pure i j = basisB (i, j) from (basisB_apply i j).symm]
  exact basisB.constr_basis K (fun ij => g0Column ij.1 ij.2) (i, j)

private noncomputable def g1Column (i j : Fin 6) : B :=
  match i.val, j.val with
  | 2, 1 => pure 0 1
  | 2, 4 => pure 0 4
  | 3, 0 => pure 0 0
  | 3, 2 => pure 0 2
  | 3, 3 => pure 0 3
  | 3, 5 => pure 0 5
  | 4, 0 => pure 1 0
  | 4, 1 => pure 1 1
  | 4, 2 => pure 1 2
  | 4, 3 => pure 1 3
  | 4, 4 => pure 1 4
  | 4, 5 => pure 1 5
  | 5, 0 => pure 0 4 + pure 2 0
  | 5, 1 => pure 2 1
  | 5, 2 => pure 2 2
  | 5, 3 => pure 2 3
  | 5, 4 => pure 2 4
  | 5, 5 => pure 2 5
  | _, _ => 0

private noncomputable def G1 : B →ₗ[K] B :=
  basisB.constr K fun ij => g1Column ij.1 ij.2

private theorem G1_pure (i j : Fin 6) : G1 (pure i j) = g1Column i j := by
  rw [show pure i j = basisB (i, j) from (basisB_apply i j).symm]
  exact basisB.constr_basis K (fun ij => g1Column ij.1 ij.2) (i, j)

private noncomputable def sectionA : A →ₗ[K] B :=
  basisA.constr K fun i => pure i (if i = 1 ∨ i = 3 then 1 else 0)

private theorem sectionA_basis (i : Fin 6) :
    sectionA (basisData i) = pure i (if i = 1 ∨ i = 3 then 1 else 0) := by
  rw [← basisA_apply i]
  exact basisA.constr_basis K _ i

private noncomputable def epsK : B →ₗ[K] A where
  toFun r := evalOnA r
  map_add' := evalOnA.map_add
  map_smul' r v := by
    rcases zero_or_one r with rfl | rfl <;> simp

private theorem epsK_pure (i j : Fin 6) :
    epsK (pure i j) = (productData i j).elim 0 basisData :=
  (evaluationOne_tmul (basisData i) (basisData j)).trans (basis_mul i j)

private noncomputable def D0 : B →ₗ[K] B := LinearMap.mulRight K (p 1 * δ * p 0)
private noncomputable def D1 : B →ₗ[K] B := LinearMap.mulRight K (δ * p 1)

private theorem twice_mul_B (u : B) : 2 * u = 0 := by
  rw [two_mul, add_self_zero]

set_option maxHeartbeats 3000000 in
private theorem contraction_zero : D0.comp G0 +
    sectionA.comp (epsK.comp (LinearMap.mulRight K (p 0))) =
    LinearMap.mulRight K (p 0) := by
  apply ext_B
  intro i j
  change (G0 (pure i j)) * (p 1 * δ * p 0) + sectionA (epsK (pure i j * p 0)) = pure i j * p 0
  rw [G0_pure]
  fin_cases i <;> fin_cases j <;>
    simp [g0Column, p0_pure, p1_pure, δ_pure, add_mul, mul_add, pure_mul, productData,
      epsK_pure, sectionA_basis, add_self_zero] <;>
    abel_nf <;> simp [twice_mul_B]

set_option maxHeartbeats 3000000 in
private theorem contraction_one : D1.comp G1 + G0.comp D0 = LinearMap.mulRight K (p 1) := by
  apply ext_B
  intro i j
  change G1 (pure i j) * (δ * p 1) + G0 (pure i j * (p 1 * δ * p 0)) = pure i j * p 1
  rw [G1_pure]
  -- G1 vanishes on the complement of P1.
  fin_cases i <;> fin_cases j <;>
    simp [g0Column, g1Column, p0_pure, p1_pure, δ_pure, add_mul, mul_add, pure_mul, productData,
      G0_pure, map_add, add_self_zero] <;>
    abel_nf <;> simp [add_self_zero, twice_mul_B]

private theorem exact_zero (v : P 0) (hv : augmentation v = 0) :
    ∃ w : P 1, boundary 0 w = v := by
  refine ⟨project 1 (G0 (v : B)), Subtype.ext ?_⟩
  have h := LinearMap.congr_fun contraction_zero (v : B)
  change G0 (v : B) * (p 1 * δ * p 0) +
    sectionA (epsK ((v : B) * p 0)) = (v : B) * p 0 at h
  have hv' : epsK (v : B) = 0 := hv
  rw [P_fixed v, hv', map_zero, add_zero] at h
  change (G0 (v : B) * p 1) * δ * p 0 = (v : B)
  simpa only [mul_assoc] using h

private theorem exact_one (v : P 1) (hv : boundary 0 v = 0) :
    ∃ w : P 2, boundary 1 w = v := by
  refine ⟨project 2 (G1 (v : B)), Subtype.ext ?_⟩
  have h := LinearMap.congr_fun contraction_one (v : B)
  change G1 (v : B) * (δ * p 1) + G0 ((v : B) * (p 1 * δ * p 0)) = (v : B) * p 1 at h
  have hv' : (v : B) * (p 1 * δ * p 0) = 0 := by
    rw [← mul_assoc, ← mul_assoc, P_fixed v]
    exact congrArg (fun w : P 0 => (w : B)) hv
  rw [P_fixed v, hv', map_zero, add_zero] at h
  change (G1 (v : B) * 1) * δ * p 1 = (v : B)
  simpa only [mul_one, mul_assoc] using h

private noncomputable def resolution :
    ProjectiveResolution (OMA.S_mo_379199.diagBimodule K A) :=
  resolutionOfExactness exact_zero exact_one

end OMA.Mo379199

namespace OMA.Mo379199

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Module MulOpposite TensorProduct
open OMA.S_mo_379199 (DualBimodule)

private noncomputable abbrev Diag := OMA.S_mo_379199.diagBimodule K A
private noncomputable abbrev Dual := OMA.S_mo_379199.dualBimodule K A
private abbrev DA := DualBimodule K A

-- Identify the dual with the same six coordinates, by evaluation on the basis.
private noncomputable def dualCoords : DA ≃+ A :=
  ((show Module.Dual K A ≃ₗ[K] A from
    basisA.dualBasis.equivFun.trans coordinatesFin.symm)).toAddEquiv

private theorem dualCoords_apply (φ : DA) (i : Fin 6) :
    coordinatesFin (dualCoords φ) i = φ.toDual (basisData i) := by
  change coordinatesFin (coordinatesFin.symm (basisA.dualBasis.equivFun φ.toDual)) i = _
  rw [LinearEquiv.apply_symm_apply, Basis.dualBasis_equivFun, basisA_apply]

@[simp] private theorem dualCoords_e (φ : DA) : (dualCoords φ).e = φ.toDual e₀ :=
  dualCoords_apply φ 0
@[simp] private theorem dualCoords_f (φ : DA) : (dualCoords φ).f = φ.toDual e₁ :=
  dualCoords_apply φ 1
@[simp] private theorem dualCoords_x (φ : DA) : (dualCoords φ).x = φ.toDual x₀ :=
  dualCoords_apply φ 2
@[simp] private theorem dualCoords_a (φ : DA) : (dualCoords φ).a = φ.toDual a₀ :=
  dualCoords_apply φ 3
@[simp] private theorem dualCoords_b (φ : DA) : (dualCoords φ).b = φ.toDual b₀ :=
  dualCoords_apply φ 4
@[simp] private theorem dualCoords_z (φ : DA) : (dualCoords φ).z = φ.toDual z₀ :=
  dualCoords_apply φ 5

-- The idempotents act as the same coordinate projections on both coefficient modules.
private def mask : ℕ → A → A
  | 0, v => ⟨v.e, v.f, v.x, 0, 0, v.z⟩
  | 1, v => ⟨v.e, 0, v.x, v.a, v.b, v.z⟩
  | _ + 2, v => v

private theorem diag_action (a b : A) (v : Diag) :
    (show A from (a ⊗ₜ[K] op b) • v) = a * (show A from v) * b :=
  OMA.S_mo_379199.diag_tmul a b (show A from v)

private theorem diag_p (n : ℕ) (v : Diag) : (show A from p n • v) = mask n v := by
  rcases n with _ | _ | n
  · change (show A from (e₀ ⊗ₜ[K] op e₀ + e₁ ⊗ₜ[K] op e₁) • v) = _
    rw [add_smul]
    change (show A from (e₀ ⊗ₜ[K] op e₀) • v) + (show A from (e₁ ⊗ₜ[K] op e₁) • v) = _
    rw [diag_action, diag_action]
    change A at v
    apply ext <;> simp [e₀, e₁, mask]
  · change (show A from (1 + q) • v) = _
    rw [add_smul, one_smul]
    change (show A from v) + (show A from (e₁ ⊗ₜ[K] op e₁) • v) = _
    rw [diag_action]
    change A at v
    apply ext <;> simp [e₁, mask, twice_zero]
  · exact one_smul B v

private theorem dual_p (n : ℕ) (φ : DA) : dualCoords (p n • φ) = mask n (dualCoords φ) := by
  rcases n with _ | _ | n
  · simp only [p, q, add_smul, map_add]
    apply ext <;>
      simp [mask, OMA.S_mo_379199.dual_tmul,
        show e₀ * x₀ * e₀ = x₀ by rfl, show e₁ * x₀ * e₁ = 0 by rfl,
        show e₀ * a₀ * e₀ = 0 by rfl,
        show e₀ * b₀ * e₀ = 0 by rfl, show e₁ * b₀ * e₁ = 0 by rfl,
        show e₀ * z₀ * e₀ = z₀ by rfl, show e₁ * z₀ * e₁ = 0 by rfl]
  · simp only [p, q, add_smul, one_smul, map_add]
    apply ext <;>
      simp [mask, OMA.S_mo_379199.dual_tmul, twice_zero,
        show e₁ * x₀ * e₁ = 0 by rfl,
        show e₁ * b₀ * e₁ = 0 by rfl, show e₁ * z₀ * e₁ = 0 by rfl]
  · simp only [p, one_smul, mask]

private def diagDifferential (v : A) : A :=
  ⟨0, 0, 0, v.e + v.f, v.e + v.f, v.a + v.b⟩

private theorem diag_δ (v : Diag) : (show A from δ • v) = diagDifferential v := by
  rw [δ, add_smul]
  change (show A from (s ⊗ₜ[K] op (1 : A)) • v) + (show A from ((1 : A) ⊗ₜ[K] op s) • v) = _
  rw [diag_action, diag_action, mul_one, one_mul]
  change A at v
  apply ext <;> simp [diagDifferential, s, twice_zero, add_comm v.f v.e]
  rw [show v.x + v.b + (v.x + v.a) = (v.x + v.x) + (v.a + v.b) by ac_rfl,
    twice_zero, zero_add]

private theorem dual_δ_apply (φ : DA) (v : A) :
    (δ • φ).toDual v = φ.toDual (v * s + s * v) := by
  rw [δ, add_smul]
  change ((s ⊗ₜ[K] op (1 : A)) • φ).toDual v +
    (((1 : A) ⊗ₜ[K] op s) • φ).toDual v = _
  rw [OMA.S_mo_379199.dual_tmul, OMA.S_mo_379199.dual_tmul, one_mul, mul_one, map_add]

private def dualDifferential (v : A) : A :=
  ⟨v.a + v.b, v.a + v.b, 0, v.z, v.z, 0⟩

private theorem dual_δ (φ : DA) : dualCoords (δ • φ) = dualDifferential (dualCoords φ) := by
  unfold dualDifferential
  apply ext <;>
    simp only [dualCoords_e, dualCoords_f, dualCoords_x, dualCoords_a, dualCoords_b,
      dualCoords_z, dual_δ_apply] <;>
    first
    | rfl
    | exact map_zero φ.toDual
    | rw [← map_add]; rfl

-- A change of basis in each degree conjugates the diagonal differential to the dual one.
private def swapCoords : ℕ → A → A
  | 0, v => ⟨v.f, v.z, v.x, v.a, v.b, v.e + v.f⟩
  | 1, v => ⟨v.z, v.f, v.x, v.a, v.b, v.e⟩
  | _ + 2, v => ⟨v.f + v.z, v.z, v.x, v.a, v.b, v.e + v.f⟩

private def unswapCoords : ℕ → A → A
  | 0, v => ⟨v.z + v.e, v.e, v.x, v.a, v.b, v.f⟩
  | 1, v => ⟨v.z, v.f, v.x, v.a, v.b, v.e⟩
  | _ + 2, v => ⟨v.z + (v.e + v.f), v.e + v.f, v.x, v.a, v.b, v.f⟩

private def swap (n : ℕ) : A ≃+ A where
  toFun := swapCoords n
  invFun := unswapCoords n
  left_inv v := by
    rcases n with _ | _ | n <;>
      apply ext <;> simp [swapCoords, unswapCoords, add_assoc, twice_zero]
  right_inv v := by
    rcases n with _ | _ | n <;>
      apply ext <;> simp [swapCoords, unswapCoords, add_assoc, twice_zero]
    rw [show v.e + (v.f + (v.e + v.f)) = (v.e + v.e) + (v.f + v.f) by ac_rfl,
      twice_zero v.e, twice_zero v.f, add_zero]
  map_add' u v := by
    rcases n with _ | _ | n <;>
      apply ext <;> simp [swapCoords, add_add_add_comm]

private theorem swap_mask (n : ℕ) (v : A) :
    swap n (mask n v) = mask n (swap n v) := by
  rcases n with _ | _ | n <;> rfl

private theorem swap_differential (n : ℕ) (v : A) (hv : mask n v = v) :
    swap (n + 1) (mask (n + 1) (diagDifferential v)) =
      mask (n + 1) (dualDifferential (swap n v)) := by
  rcases n with _ | _ | n
  · have ha : v.a = 0 := (congrArg A.a hv).symm
    have hb : v.b = 0 := (congrArg A.b hv).symm
    apply ext <;> simp [mask, swap, swapCoords, diagDifferential, dualDifferential, ha, hb]
  · have hf : v.f = 0 := (congrArg A.f hv).symm
    apply ext <;> simp [mask, swap, swapCoords, diagDifferential, dualDifferential, hf]
  · apply ext <;> simp [mask, swap, swapCoords, diagDifferential, dualDifferential]

private noncomputable def fixedEquiv (n : ℕ) :
    fixed (M := Diag) n ≃+ fixed (M := Dual) n where
  toFun v := ⟨dualCoords.symm (swap n (v : Diag)), by
    change p n • dualCoords.symm _ = _
    apply dualCoords.injective
    rw [dual_p, AddEquiv.apply_symm_apply]
    calc
      mask n (swap n (v : Diag)) = swap n (mask n (v : Diag)) := (swap_mask n _).symm
      _ = swap n (v : Diag) := congrArg (swap n) ((diag_p n v).symm.trans v.property)⟩
  invFun φ := ⟨(swap n).symm (dualCoords (φ : Dual)), by
    change (show A from p n • (show Diag from (swap n).symm (dualCoords (φ : Dual)))) = _
    rw [diag_p]
    apply (swap n).injective
    rw [swap_mask, AddEquiv.apply_symm_apply]
    exact (dual_p n (φ : Dual)).symm.trans (congrArg dualCoords φ.property)⟩
  left_inv v := by
    apply Subtype.ext
    exact congrArg (swap n).symm (dualCoords.apply_symm_apply (swap n (v : Diag))) |>.trans
      ((swap n).symm_apply_apply (v : Diag))
  right_inv φ := by
    apply Subtype.ext
    exact congrArg dualCoords.symm ((swap n).apply_symm_apply (dualCoords (φ : Dual))) |>.trans
      (dualCoords.symm_apply_apply (φ : Dual))
  map_add' u v := by
    apply Subtype.ext
    exact ((swap n).trans dualCoords.symm).map_add (u : Diag) (v : Diag)

private noncomputable def homEvaluate (Y : ModuleCat B) (n : ℕ) :
    (resolution.complex.X n ⟶ Y) ≃+ fixed (M := Y) n :=
  ModuleCat.homAddEquiv.trans (evaluate n)

private theorem homEvaluate_boundary (Y : ModuleCat B) (n : ℕ)
    (f : resolution.complex.X n ⟶ Y) :
    (homEvaluate Y (n + 1) (precomposeBoundary resolution Y n f) : Y) =
      (p (n + 1) * δ) • (homEvaluate Y n f : Y) := by
  change (evaluate (n + 1) (ModuleCat.Hom.hom (complex.d (n + 1) n ≫ f)) : Y) =
    (p (n + 1) * δ) • (evaluate n f.hom : Y)
  rw [complex_boundary]
  exact evaluate_boundary n f.hom

private noncomputable def cochainEquiv (n : ℕ) :
    (resolution.complex.X n ⟶ Diag) ≃ₗ[K] (resolution.complex.X n ⟶ Dual) where
  toAddEquiv := (homEvaluate Diag n).trans ((fixedEquiv n).trans (homEvaluate Dual n).symm)
  map_smul' r f := by rcases zero_or_one r with rfl | rfl <;> simp

private theorem cochainEquiv_eval (n : ℕ) (f : resolution.complex.X n ⟶ Diag) :
    dualCoords (homEvaluate Dual n (cochainEquiv n f) : Dual) =
      swap n (homEvaluate Diag n f : Diag) := by
  change dualCoords ((homEvaluate Dual n
    ((homEvaluate Dual n).symm (fixedEquiv n (homEvaluate Diag n f)))) : Dual) = _
  rw [AddEquiv.apply_symm_apply]
  exact dualCoords.apply_symm_apply _

private theorem cochainEquiv_comm (n : ℕ) (f : resolution.complex.X n ⟶ Diag) :
    cochainEquiv (n + 1) (precomposeBoundary resolution Diag n f) =
      precomposeBoundary resolution Dual n (cochainEquiv n f) := by
  apply (homEvaluate Dual (n + 1)).injective
  apply Subtype.ext
  apply dualCoords.injective
  rw [cochainEquiv_eval, homEvaluate_boundary, homEvaluate_boundary,
    mul_smul, mul_smul]
  let v := homEvaluate Diag n f
  have hv : mask n (v : Diag) = (v : Diag) := (diag_p n v).symm.trans v.property
  let φ : DA := (homEvaluate Dual n (cochainEquiv n f) : Dual)
  have hdiag := (diag_p (n + 1) (δ • (v : Diag))).trans
    (congrArg (mask (n + 1)) (diag_δ (v : Diag)))
  have hdual := (dual_p (n + 1) (δ • φ)).trans (congrArg (mask (n + 1)) (dual_δ φ))
  exact (congrArg (swap (n + 1)) hdiag).trans ((swap_differential n _ hv).trans
    ((congrArg (fun w => mask (n + 1) (dualDifferential w)) (cochainEquiv_eval n f).symm).trans
      hdual.symm))

end OMA.Mo379199

namespace OMA.Mo379199

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

private noncomputable def cyclesEquiv (n : ℕ) :
    (precomposeBoundary resolution Diag n).ker ≃ₗ[K]
      (precomposeBoundary resolution Dual n).ker := by
  apply (cochainEquiv n).ofSubmodules
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    change precomposeBoundary resolution Diag n g = 0 at hg
    change precomposeBoundary resolution Dual n (cochainEquiv n g) = 0
    rw [← cochainEquiv_comm n g, hg, map_zero]
  · intro hf
    refine ⟨(cochainEquiv n).symm f, ?_, (cochainEquiv n).apply_symm_apply f⟩
    change precomposeBoundary resolution Diag n ((cochainEquiv n).symm f) = 0
    apply (cochainEquiv (n + 1)).injective
    rw [cochainEquiv_comm, LinearEquiv.apply_symm_apply, map_zero]
    exact hf

private theorem cyclesEquiv_apply (n : ℕ) (f : (precomposeBoundary resolution Diag n).ker) :
    (cyclesEquiv n f).val = cochainEquiv n f.val := rfl

private theorem cyclesEquiv_boundary (n : ℕ) :
    (cyclesToExt resolution Diag (n + 1)).ker.map (cyclesEquiv (n + 1)).toLinearMap =
      (cyclesToExt resolution Dual (n + 1)).ker := by
  rw [cyclesToExt_ker resolution Diag n, cyclesToExt_ker resolution Dual n,
    ← LinearMap.range_comp]
  have hcomp : (cyclesEquiv (n + 1)).toLinearMap.comp (boundaryToCycles resolution Diag n) =
      (boundaryToCycles resolution Dual n).comp (cochainEquiv n).toLinearMap := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change (cyclesEquiv (n + 1) (boundaryToCycles resolution Diag n f)).val =
      precomposeBoundary resolution Dual n (cochainEquiv n f)
    rw [cyclesEquiv_apply]
    exact cochainEquiv_comm n f
  rw [hcomp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

private noncomputable def extEquivSucc (n : ℕ) :
    Ext Diag Diag (n + 1) ≃ₗ[K] Ext Diag Dual (n + 1) :=
  let d := (cyclesToExt resolution Diag (n + 1)).quotKerEquivOfSurjective
    (cyclesToExt_surjective resolution Diag (n + 1))
  let e := (cyclesToExt resolution Dual (n + 1)).quotKerEquivOfSurjective
    (cyclesToExt_surjective resolution Dual (n + 1))
  d.symm.trans ((Submodule.Quotient.equiv _ _ (cyclesEquiv (n + 1))
    (cyclesEquiv_boundary n)).trans e)

private noncomputable def homEquivCyclesZero (Y : ModuleCat B) :
    (Diag ⟶ Y) ≃ₗ[K] (precomposeBoundary resolution Y 0).ker := by
  let toCycles : (Diag ⟶ Y) →ₗ[K] (precomposeBoundary resolution Y 0).ker :=
    { toFun := fun f => ⟨augHom ≫ f, by
        change complex.d 1 0 ≫ (augHom ≫ f) = 0
        rw [← Category.assoc, complex_augmentation_comp, zero_comp]⟩
      map_add' := fun f g => Subtype.ext (by
        change augHom ≫ (f + g) = (augHom ≫ f) + (augHom ≫ g)
        simp)
      map_smul' := fun r f => Subtype.ext (by
        change augHom ≫ (r • f) = r • (augHom ≫ f)
        simp) }
  refine LinearEquiv.ofBijective toCycles ?_
  let hcol := augmentationCokernel exact_zero
  constructor
  · intro f g h
    apply Cofork.IsColimit.hom_ext hcol
    exact congrArg Subtype.val h
  · intro f
    let cf := CokernelCofork.ofπ f.val (cycle_spec resolution Y 0 f)
    exact ⟨hcol.desc cf, Subtype.ext (hcol.fac cf WalkingParallelPair.one)⟩

private noncomputable def extEquiv (n : ℕ) : Ext Diag Diag n ≃ₗ[K] Ext Diag Dual n :=
  match n with
  | 0 => Ext.linearEquiv₀.trans ((homEquivCyclesZero Diag).trans
      ((cyclesEquiv 0).trans ((homEquivCyclesZero Dual).symm.trans Ext.linearEquiv₀.symm)))
  | n + 1 => extEquivSucc n

end OMA.Mo379199

open OMA.Mo379199 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379199.main) := by
  intro h
  exact candidate_nonsymmetric (h K A candidate_connected (fun n => ⟨extEquiv n⟩))
