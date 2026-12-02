import OMAStatements.S_mo_181577

open OMA.S_mo_181577

private lemma rs_ncard {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} {α : Fin n → F} (hα : Function.Injective α) (hkn : k + 1 ≤ n) :
    Set.ncard (RS n k α) = Fintype.card F ^ (k + 1) := by
  let evalVec : (Fin (k + 1) → F) → (Fin n → F) :=
    fun a i => (Polynomial.ofFn (k + 1) a).eval (α i)
  have hRS : RS n k α = Set.range evalVec := by
    ext c
    refine ⟨?_, fun ⟨a, ha⟩ => ⟨Polynomial.ofFn (k + 1) a, Polynomial.ofFn_degree_lt a,
      fun i => by rw [← ha]⟩⟩
    rintro ⟨p, hpdeg, hpc⟩
    have hnat : p.natDegree < k + 1 := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hpdeg
    refine ⟨Polynomial.toFn (k + 1) p, funext fun i => ?_⟩
    dsimp only [evalVec]
    rw [hpc i, Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hnat]
  have hinj : Function.Injective evalVec := by
    intro a b hab
    by_contra hne
    let p : Polynomial F := Polynomial.ofFn (k + 1) (a - b)
    have hp0 : p ≠ 0 := by
      intro h
      apply hne
      rw [← sub_eq_zero]
      exact Polynomial.injective_ofFn (k + 1) (h.trans (Polynomial.ofFn_zero (k + 1)).symm)
    have hroots : Finset.univ.image α ⊆ p.roots.toFinset := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr ?_)
      have hpab : p = Polynomial.ofFn (k + 1) a - Polynomial.ofFn (k + 1) b := map_sub _ a b
      have hi : evalVec a i = evalVec b i := congrFun hab i
      simp only [Polynomial.IsRoot, hpab, Polynomial.eval_sub]
      exact sub_eq_zero.mpr hi
    have hcard : n ≤ p.natDegree := by
      calc
        n = (Finset.univ.image α).card := by
          rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin]
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le p.roots
        _ ≤ p.natDegree := Polynomial.card_roots' p
    have hdeg : p.natDegree < k + 1 := Polynomial.ofFn_natDegree_lt (Nat.succ_pos k) (a - b)
    omega
  rw [hRS, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

private lemma sphere_ncard {F : Type} [Fintype F] [DecidableEq F]
    {n : ℕ} (c : Fin n → F) (i : ℕ) :
    Set.ncard {r : Fin n → F | hammingDist c r = i} = n.choose i * (Fintype.card F - 1) ^ i := by
  have hset : {r : Fin n → F | hammingDist c r = i} =
      ((Finset.univ.filter (fun r : Fin n → F => hammingDist c r = i) : Finset (Fin n → F)) :
        Set (Fin n → F)) := by
    ext r; simp
  rw [hset, Set.ncard_coe_finset]
  let f : (Fin n → F) → Finset (Fin n) := fun r => Finset.univ.filter (fun j => c j ≠ r j)
  have hfmem : ∀ r ∈ Finset.univ.filter (fun r : Fin n → F => hammingDist c r = i),
      f r ∈ (Finset.univ : Finset (Fin n)).powersetCard i := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simpa [f, hammingDist] using hr⟩
  rw [Finset.card_eq_sum_card_fiberwise hfmem]
  have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
      ((Finset.univ.filter (fun r : Fin n → F => hammingDist c r = i)).filter
        (fun r => f r = S)).card = (Fintype.card F - 1) ^ i := by
    intro S hS
    obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hfilt : (Finset.univ.filter (fun r : Fin n → F => hammingDist c r = i)).filter
        (fun r => f r = S) = Finset.univ.filter (fun r : Fin n → F => f r = S) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hr
      simpa [hammingDist, f, hr] using hScard
    rw [hfilt, ← Fintype.card_subtype]
    let e : {r : Fin n → F // f r = S} ≃ ((j : S) → {x : F // x ≠ c j.1}) :=
      { toFun := fun ⟨r, hr⟩ j => ⟨r j.1, fun h => by
          have hj : j.1 ∈ f r := hr ▸ j.2
          simp [f, h] at hj⟩
        invFun := fun g => ⟨fun j => if hj : j ∈ S then (g ⟨j, hj⟩).1 else c j, by
          ext j
          by_cases hj : j ∈ S
          · simp [f, hj, (g ⟨j, hj⟩).2.symm]
          · simp [f, hj]⟩
        left_inv := fun ⟨r, hr⟩ => Subtype.ext <| funext fun j => by
          by_cases hj : j ∈ S
          · simp [hj]
          · have hj' : j ∉ f r := hr ▸ hj
            simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj'
            simp [hj, hj']
        right_inv := fun g => funext fun ⟨j, hj⟩ => Subtype.ext (by simp [hj]) }
    rw [Fintype.card_congr e, Fintype.card_pi]
    have hne : ∀ a : F, Fintype.card {x : F // x ≠ a} = Fintype.card F - 1 := fun a => by
      rw [Fintype.card_subtype_compl (fun x : F => x = a), Fintype.card_subtype_eq]
    simp_rw [hne, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hScard]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma ball_ncard {F : Type} [Fintype F] [DecidableEq F]
    {n : ℕ} (c : Fin n → F) (e : ℕ) :
    Set.ncard {r : Fin n → F | hammingDist c r ≤ e} =
      ∑ i ∈ Finset.range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  have hset : {r : Fin n → F | hammingDist c r ≤ e} =
      ((Finset.univ.filter (fun r : Fin n → F => hammingDist c r ≤ e) : Finset (Fin n → F)) :
        Set (Fin n → F)) := by
    ext r; simp
  rw [hset, Set.ncard_coe_finset]
  have hfmem : ∀ r ∈ Finset.univ.filter (fun r : Fin n → F => hammingDist c r ≤ e),
      hammingDist c r ∈ Finset.range (e + 1) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢
    omega
  rw [Finset.card_eq_sum_card_fiberwise hfmem]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hie : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfilt : (Finset.univ.filter (fun r : Fin n → F => hammingDist c r ≤ e)).filter
      (fun r => hammingDist c r = i) =
      Finset.univ.filter (fun r : Fin n → F => hammingDist c r = i) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hr
    omega
  have hseti : ((Finset.univ.filter (fun r : Fin n → F => hammingDist c r = i) :
      Finset (Fin n → F)) : Set (Fin n → F)) = {r : Fin n → F | hammingDist c r = i} := by
    ext r; simp
  rw [hfilt, ← Set.ncard_coe_finset, hseti, sphere_ncard]

private lemma double_count {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} {α : Fin n → F} {M C : ℚ} (P : (Fin n → F) → (Fin n → F) → Prop)
    (hP : ∀ c, (Set.ncard {r : Fin n → F | P c r} : ℚ) = M)
    (hRS : (Set.ncard (RS n k α) : ℚ) = C) :
    (∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ P c r} : ℚ)) = C * M := by
  classical
  have hL : ∀ r : Fin n → F,
      (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ P c r} : ℚ) =
        ∑ c ∈ (RS n k α).toFinset, (if P c r then (1 : ℚ) else 0) := by
    intro r
    have hs : {c : Fin n → F | c ∈ RS n k α ∧ P c r} =
        (((RS n k α).toFinset.filter (fun c => P c r) : Finset (Fin n → F)) :
          Set (Fin n → F)) := by
      ext c; simp
    rw [hs, Set.ncard_coe_finset, Finset.card_filter]
    simp
  simp_rw [hL]
  rw [Finset.sum_comm]
  have hR : ∀ c : Fin n → F,
      (∑ r : Fin n → F, (if P c r then (1 : ℚ) else 0)) = M := by
    intro c
    rw [← hP c]
    have hr : {r : Fin n → F | P c r} =
        ((Finset.univ.filter (fun r : Fin n → F => P c r) : Finset (Fin n → F)) :
          Set (Fin n → F)) := by
      ext r; simp
    rw [hr, Set.ncard_coe_finset, Finset.card_filter]
    simp
  simp_rw [hR, Finset.sum_const, nsmul_eq_mul, ← hRS, Set.ncard_eq_toFinset_card']

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hkn
  have hF : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcast : ((Fintype.card F - 1 : ℕ) : ℚ) = (Fintype.card F : ℚ) - 1 := by
    rw [Nat.cast_sub hF, Nat.cast_one]
  have hRS : (Set.ncard (RS n k α) : ℚ) = (Fintype.card F : ℚ) ^ (k + 1) := by
    rw [rs_ncard hα hkn]
    push_cast
    rfl
  constructor
  · have hball : ∀ c : Fin n → F,
        (Set.ncard {r : Fin n → F | hammingDist c r ≤ e} : ℚ) =
          ∑ i ∈ Finset.range (e + 1), (n.choose i : ℚ) * ((Fintype.card F : ℚ) - 1) ^ i := by
      intro c
      rw [ball_ncard c e]
      push_cast [hcast]
      rfl
    rw [double_count (fun c r => hammingDist c r ≤ e) hball hRS]
  · have hsphere : ∀ c : Fin n → F,
        (Set.ncard {r : Fin n → F | hammingDist c r = e} : ℚ) =
          (n.choose e : ℚ) * ((Fintype.card F : ℚ) - 1) ^ e := by
      intro c
      rw [sphere_ncard c e]
      push_cast [hcast]
      rfl
    rw [double_count (fun c r => hammingDist c r = e) hsphere hRS]
