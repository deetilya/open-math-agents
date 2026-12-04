import OMAStatements.S_arxiv_2609_19692

-- Credit: @deetilya

open OMA.S_arxiv_2609_19692

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19692.main := by
  intro m n hm hmn
  have hk : n - m ≠ 0 := (Nat.sub_pos_of_lt hmn).ne'
  have hn : n ≠ 0 := (hm.trans hmn).ne'
  have splitPow (z : ℂ) : z ^ (n - m) * z ^ m = z ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hmn.le]
  have closedCurve : IsClosed {p : ℂ × ℂ | p.2 ^ (n - m) = p.1 ^ n} :=
    isClosed_eq (continuous_snd.pow _) (continuous_fst.pow _)
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ closedCurve
    rintro _ ⟨⟨x, y⟩, ⟨hx, hxy⟩, rfl⟩
    change y ^ (n - m) = (y / x) ^ n
    change y ^ m = x ^ n at hxy
    rw [div_pow, eq_div_iff (pow_ne_zero n hx), ← hxy, splitPow]
  · -- Away from the origin the tangent-coordinate map is inverted by division.
    have liftPoint (a b : ℂ) (ha : a ≠ 0) (h : b ^ (n - m) = a ^ n) :
        (a, b) ∈ normalizedTangents m n := by
      have hb : b ≠ 0 := by
        intro hb
        exact pow_ne_zero n ha (by simpa only [hb, zero_pow hk] using h.symm)
      refine ⟨(b / a, b), ⟨div_ne_zero hb ha, ?_⟩, ?_⟩
      · change b ^ m = (b / a) ^ n
        rw [div_pow, eq_div_iff (pow_ne_zero n ha), ← h, mul_comm, splitPow]
      · change (b / (b / a), b) = (a, b)
        rw [div_div_cancel₀ hb]
    rintro ⟨a, b⟩ h
    change b ^ (n - m) = a ^ n at h
    by_cases ha : a = 0
    · have hb : b = 0 := eq_zero_of_pow_eq_zero (by simpa only [ha, zero_pow hn] using h)
      subst a
      subst b
      -- The parametrized punctured curve approaches the origin.
      let curve (t : ℂ) : ℂ × ℂ := (t ^ (n - m), t ^ n)
      have hc : Continuous curve := (continuous_id.pow _).prodMk (continuous_id.pow _)
      have hzero : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := dense_compl_singleton 0 0
      have hmaps : Set.MapsTo curve ({0}ᶜ : Set ℂ) (normalizedTangents m n) := by
        intro t ht
        have ht' : t ≠ 0 := ht
        apply liftPoint _ _ (pow_ne_zero _ ht')
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      simpa only [curve, zero_pow hk, zero_pow hn] using map_mem_closure hc hzero hmaps
    · exact subset_closure (liftPoint a b ha h)
