/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 7965ac0c9f701f617ce6fb16fd82973ee893b02e).
Proof from @asieke (PR #260921, commit 3cfabeed2da672b99d7ebb928ac5bb9382e1f20e).
Source: https://github.com/lefttosolve2/open-math-agents/blob/3cfabeed2da672b99d7ebb928ac5bb9382e1f20e/proofs/arxiv-2412.06557.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2412_06557

/-!
# Hitting cycles through prescribed vertices

Choose a packing covering as many prescribed vertices as possible. If
every optimum uses a particular vertex, delete it and induct, including
that vertex in the transversal. Otherwise, for each vertex choose an
optimum omitting it. Their average has degree strictly below two everywhere.

A cycle through the prescribed set avoiding its covered vertices would
give an improvement by symmetric difference with an optimum. The resulting
even graph may have degree four. Mix one copy with the vertex-indexed
optima so the mean degree at each vertex is at most two. To round the
mixture, lift each even graph to signed weights on a perfect matching
gadget. The weights satisfy the odd cut inequalities before averaging,
and are nonnegative after averaging. Edmonds' theorem then supplies an
integral packing improving the optimum, a contradiction.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3b563052807326cec22558bec1b9ff80793acbf8/proofs/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit to @zepedroc for the following proof of Edmonds’ perfect matching theorem.

open Finset SimpleGraph
open scoped Classical Topology

namespace BJJH1
section Fractional

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

def valid (g : E → V × V) (W : Finset V) (e : E) : Prop :=
  (g e).1 ∈ W ∧ (g e).2 ∈ W ∧ (g e).1 ≠ (g e).2

def star (g : E → V × V) (v : V) : Finset E :=
  univ.filter (fun e => (g e).1 = v ∨ (g e).2 = v)

def border (g : E → V × V) (U : Finset V) : Finset E :=
  univ.filter (fun e => ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U))

def inside (g : E → V × V) (U : Finset V) : Finset E :=
  univ.filter (fun e => (g e).1 ∈ U ∧ (g e).2 ∈ U)

def weight (S : Finset E) (x : E → ℝ) : ℝ := ∑ e ∈ S, x e

noncomputable def indicator (M : Finset E) : E → ℝ := fun e => if e ∈ M then 1 else 0

def Feasible (g : E → V × V) (W : Finset V) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ e, ¬ valid g W e → x e = 0) ∧
    (∀ v ∈ W, weight (star g v) x = 1) ∧
    (∀ U ⊆ W, Odd U.card → 1 ≤ weight (border g U) x)

def Matching (g : E → V × V) (W : Finset V) (M : Finset E) : Prop :=
  (∀ e ∈ M, valid g W e) ∧ (∀ v ∈ W, (M ∩ star g v).card = 1)

omit [Fintype E] in
lemma weight_indicator (S M : Finset E) :
    weight S (indicator M) = ((M ∩ S).card : ℝ) := by
  simp [weight, indicator, inter_comm]

omit [Fintype E] [DecidableEq E] in
lemma weight_add (S : Finset E) (x y : E → ℝ) :
    weight S (x + y) = weight S x + weight S y := sum_add_distrib

omit [Fintype E] [DecidableEq E] in
lemma weight_smul (S : Finset E) (a : ℝ) (x : E → ℝ) :
    weight S (a • x) = a * weight S x := (mul_sum ..).symm

omit [DecidableEq E] in
lemma sum_stars (g : E → V × V) (U : Finset V) (x : E → ℝ)
    (hloop : ∀ e, (g e).1 = (g e).2 → x e = 0) :
    ∑ v ∈ U, weight (star g v) x = 2 * weight (inside g U) x + weight (border g U) x := by
  simp only [weight, star, border, inside, sum_filter, ← sum_add_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : (g e).1 = (g e).2
  · simp [hloop e h]
  have hp (v : V) : ((g e).1 = v ∨ (g e).2 = v) ↔ v ∈ ({(g e).1, (g e).2} : Finset V) := by
    simp only [mem_insert, mem_singleton]
    exact or_congr eq_comm eq_comm
  simp_rw [hp, ← sum_filter]
  change ((∑ _v ∈ U.filter (· ∈ ({(g e).1, (g e).2} : Finset V)), x e)) = _
  rw [show (U.filter (· ∈ ({(g e).1, (g e).2} : Finset V))) = U ∩ {(g e).1, (g e).2} by
    ext v
    simp]
  rw [sum_const, nsmul_eq_mul]
  by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U
  · have hh : ({(g e).1, (g e).2} : Finset V) ⊆ U := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ha
      · rwa [mem_singleton.mp hv]
    rw [inter_eq_right.mpr hh]
    simp [ha, hb, h]
  · rw [show U ∩ {(g e).1, (g e).2} = {(g e).1} by ext; simp; aesop]
    simp [ha, hb]
  · rw [show U ∩ {(g e).1, (g e).2} = {(g e).2} by ext; simp; aesop]
    simp [ha, hb]
  · rw [disjoint_iff_inter_eq_empty.mp (by simp [ha, hb])]
    simp [ha, hb]

lemma matching_border (g : E → V × V) (W : Finset V) (M : Finset E)
    (hM : Matching g W M) (U : Finset V) (hU : U ⊆ W) :
    U.card % 2 = (M ∩ border g U).card % 2 := by
  have h := sum_stars g U (indicator M) (fun e he => by
    have hn : e ∉ M := fun hm => (hM.1 e hm).2.2 he
    simp [indicator, hn])
  have hs : ∑ v ∈ U, weight (star g v) (indicator M) = (U.card : ℝ) := by
    rw [show ∑ v ∈ U, weight (star g v) (indicator M) = ∑ _v ∈ U, (1 : ℝ) by
      apply sum_congr rfl
      intro v hv
      simp [weight_indicator, hM.2 v (hU hv)]]
    simp
  rw [hs, weight_indicator, weight_indicator] at h
  have hn : U.card = 2 * (M ∩ inside g U).card + (M ∩ border g U).card := by
    exact_mod_cast h
  omega

lemma matching_feasible (g : E → V × V) (W : Finset V) (M : Finset E)
    (hM : Matching g W M) : Feasible g W (indicator M) := by
  refine ⟨fun e => by simp [indicator, apply_ite], fun e he => ?_, fun v hv => ?_,
    fun U hU hodd => ?_⟩
  · have hn : e ∉ M := fun hm => he (hM.1 e hm)
    simp [indicator, hn]
  · simp [weight_indicator, hM.2 v hv]
  · have h := matching_border g W M hM U hU
    rw [Nat.odd_iff] at hodd
    rw [weight_indicator]
    exact_mod_cast (show 1 ≤ (M ∩ border g U).card by omega)

def matchingPoints (g : E → V × V) (W : Finset V) : Set (E → ℝ) :=
  {y | ∃ M, Matching g W M ∧ y = indicator M}

omit [Fintype E] [DecidableEq E] in
lemma continuous_weight (S : Finset E) : Continuous (weight S) := by
  unfold weight
  fun_prop

omit [DecidableEq E] in
lemma feasible_le_one (g : E → V × V) (W : Finset V) {x : E → ℝ}
    (hx : Feasible g W x) (e : E) : x e ≤ 1 := by
  by_cases hv : valid g W e
  · rw [← hx.2.2.1 _ hv.1]
    exact single_le_sum (fun f _ => hx.1 f) (by simp [star])
  · simp [hx.2.1 e hv]

omit [DecidableEq E] in
lemma feasible_compact (g : E → V × V) (W : Finset V) :
    IsCompact {x | Feasible g W x} := by
  have hclosed : IsClosed {x | Feasible g W x} := by
    simpa only [Feasible, Set.ofPred_and, Set.ofPred_forall] using
      (isClosed_iInter fun e : E => isClosed_le continuous_const (continuous_apply e)).inter
        ((isClosed_iInter fun e : E => isClosed_iInter fun _ : ¬ valid g W e =>
          isClosed_eq (continuous_apply e) continuous_const).inter
          ((isClosed_iInter fun v : V => isClosed_iInter fun _ : v ∈ W =>
            isClosed_eq (continuous_weight (star g v)) continuous_const).inter
            (isClosed_iInter fun U : Finset V => isClosed_iInter fun _ : U ⊆ W =>
              isClosed_iInter fun _ : Odd U.card =>
                isClosed_le continuous_const (continuous_weight (border g U)))))
  exact (isCompact_Icc (α := E → ℝ)).of_isClosed_subset hclosed
    (fun _ hx => ⟨hx.1, feasible_le_one g W hx⟩)

omit [DecidableEq E] in
lemma feasible_convex (g : E → V × V) (W : Finset V) :
    Convex ℝ {x | Feasible g W x} := by
  intro x hx y hy a b ha hb hab
  change Feasible g W x at hx
  change Feasible g W y at hy
  refine ⟨fun e => add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)),
    fun e he => ?_, fun v hv => ?_, fun U hU hodd => ?_⟩
  · change a * x e + b * y e = 0
    simp [hx.2.1 e he, hy.2.1 e he]
  · rw [weight_add, weight_smul, weight_smul, hx.2.2.1 v hv, hy.2.2.1 v hv]
    simpa using hab
  · rw [weight_add, weight_smul, weight_smul, ← hab]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left (hx.2.2.2 U hU hodd) ha)
      (by simpa using mul_le_mul_of_nonneg_left (hy.2.2.2 U hU hodd) hb)

omit [DecidableEq E] in
lemma border_compl_weight (g : E → V × V) (W U : Finset V) (x : E → ℝ)
    (hzero : ∀ e, ¬ valid g W e → x e = 0) :
    weight (border g (W \ U)) x = weight (border g U) x := by
  unfold weight border
  simp only [sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : valid g W e
  · by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
      simp [ha, hb, h.1, h.2.1]
  · simp [hzero e h]

omit [DecidableEq E] in
lemma border_singleton_weight (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hzero : ∀ e, ¬ valid g W e → x e = 0) (v : V) :
    weight (border g {v}) x = weight (star g v) x := by
  unfold weight border star
  simp only [sum_filter, mem_singleton]
  apply sum_congr rfl
  intro e _
  by_cases h : valid g W e
  · by_cases ha : (g e).1 = v <;> by_cases hb : (g e).2 = v
    · exact (h.2.2 (ha.trans hb.symm)).elim
    all_goals simp [ha, hb]
  · simp [hzero e h]

lemma exists_matching_of_feasible (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : Feasible g W x) :
    ∃ M, Matching g W M ∧ ∀ e ∈ M, 0 < x e := by
  let H : SimpleGraph W :=
    { Adj := fun a b => ∃ e, 0 < x e ∧ s((g e).1, (g e).2) = s(a.val, b.val)
      symm := ⟨fun _ _ ⟨e, he, hab⟩ => ⟨e, he, hab.trans Sym2.eq_swap⟩⟩
      loopless := ⟨by
        rintro a ⟨e, he, haa⟩
        have hv : valid g W e := by
          by_contra hn
          exact he.ne' (hx.2.1 e hn)
        apply hv.2.2
        apply Sym2.mk_isDiag_iff.mp
        rw [haa]
        exact Sym2.mk_isDiag_iff.mpr rfl⟩ }
  have hv (e : E) (he : 0 < x e) : valid g W e := by
    by_contra hn
    exact he.ne' (hx.2.1 e hn)
  have hmatch : ∃ K : H.Subgraph, K.IsPerfectMatching := by
    rw [tutte]
    intro S
    let D := (⊤ : H.Subgraph).deleteVerts S
    let incl : D.verts ↪ V := Function.Embedding.subtype _ |>.trans (Function.Embedding.subtype _)
    let T := S.toFinset.map (Function.Embedding.subtype (· ∈ W))
    let Q (c : D.coe.oddComponents) := c.val.supp.toFinset.map incl
    have hT : T ⊆ W := by
      intro v h
      obtain ⟨a, _, rfl⟩ := mem_map.mp h
      exact a.property
    have hQ (c : D.coe.oddComponents) : Q c ⊆ W := by
      intro v h
      obtain ⟨a, _, rfl⟩ := mem_map.mp h
      exact a.val.property
    have hQodd (c : D.coe.oddComponents) : Odd (Q c).card := by
      rw [show (Q c).card = c.val.supp.ncard by
        exact (card_map incl).trans (Set.ncard_eq_toFinset_card' _).symm]
      exact c.property
    have hmem {a : W} : a.val ∈ T ↔ a ∈ S := by
      change (Function.Embedding.subtype (· ∈ W)) a ∈
        S.toFinset.map (Function.Embedding.subtype (· ∈ W)) ↔ a ∈ S
      simp only [mem_map, Set.mem_toFinset]
      exact ⟨fun ⟨b, hb, hba⟩ => (Subtype.val_injective hba) ▸ hb, fun h => ⟨a, h, rfl⟩⟩
    have hin {c : D.coe.oddComponents} {a : D.verts} : a.val.val ∈ Q c ↔ a ∈ c.val.supp := by
      change incl a ∈ Q c ↔ _
      simp [Q]
    have hnot {c : D.coe.oddComponents} {a : W} (ha : a.val ∈ Q c) : a ∉ S := by
      obtain ⟨b, hb, heq⟩ := mem_map.mp ha
      have hba : b.val = a := Subtype.ext heq
      have hb' : b.val ∈ (⊤ : H.Subgraph).verts \ S := b.property
      exact hba ▸ hb'.2
    have hstay {c : D.coe.oddComponents} {a b : W} (ha : a.val ∈ Q c)
        (hb : b ∉ S) (hab : H.Adj a b) : b.val ∈ Q c := by
      let a' : D.verts := ⟨a, by simpa [D, Subgraph.deleteVerts_verts] using hnot ha⟩
      let b' : D.verts := ⟨b, by simpa [D, Subgraph.deleteVerts_verts] using hb⟩
      have ha' : a' ∈ c.val.supp := hin.mp ha
      have hab' : D.coe.Adj a' b' := by
        change D.Adj a b
        simp [D, hnot ha, hb, hab]
      apply (hin (a := b')).mpr
      exact c.val.mem_supp_congr_adj hab' |>.mp ha'
    have hQdisj {c d : D.coe.oddComponents} (hcd : c ≠ d) {v : V} (hc : v ∈ Q c)
        (hd : v ∈ Q d) : False := by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hc
      have hc' : a ∈ c.val.supp := Set.mem_toFinset.mp ha
      have hd' : a ∈ d.val.supp := hin.mp hd
      exact hcd (Subtype.ext (hc'.symm.trans hd'))
    let B (c : D.coe.oddComponents) := (border g (Q c)).filter (fun e => 0 < x e)
    have hB (c : D.coe.oddComponents) (e : E) (he : e ∈ B c) :
        e ∈ border g T ∧ (if (g e).1 ∈ T then (g e).2 ∈ Q c else (g e).1 ∈ Q c) := by
      obtain ⟨hcut, hp⟩ := mem_filter.mp he
      let a : W := ⟨(g e).1, (hv e hp).1⟩
      let b : W := ⟨(g e).2, (hv e hp).2.1⟩
      have hab : H.Adj a b := ⟨e, hp, rfl⟩
      have hcut' : ¬ (a.val ∈ Q c ↔ b.val ∈ Q c) := (mem_filter.mp hcut).2
      by_cases ha : a.val ∈ Q c
      · have hb : b.val ∉ Q c := fun hb => hcut' (iff_of_true ha hb)
        have haT : a.val ∉ T := fun ht => hnot ha (hmem.mp ht)
        have hbT : b.val ∈ T := hmem.mpr (by
          by_contra hn
          exact hb (hstay ha hn hab))
        have hz : e ∈ border g T := by
          exact mem_filter.mpr ⟨mem_univ _, fun h => haT (h.mpr hbT)⟩
        exact ⟨hz, if_neg haT ▸ ha⟩
      · have hb : b.val ∈ Q c := by by_contra hn; exact hcut' (iff_of_false ha hn)
        have hbT : b.val ∉ T := fun ht => hnot hb (hmem.mp ht)
        have haT : a.val ∈ T := hmem.mpr (by
          by_contra hn
          exact ha (hstay hb hn hab.symm))
        have hz : e ∈ border g T := by
          exact mem_filter.mpr ⟨mem_univ _, fun h => hbT (h.mp haT)⟩
        exact ⟨hz, if_pos haT ▸ hb⟩
    have hd : (↑(univ : Finset D.coe.oddComponents) : Set D.coe.oddComponents).PairwiseDisjoint B := by
      intro c _ d _ hcd
      apply Finset.disjoint_left.mpr
      intro e hc hd
      have hc' := (hB c e hc).2
      have hd' := (hB d e hd).2
      by_cases ht : (g e).1 ∈ T <;> simp only [ht, if_true, if_false] at hc' hd'
      · exact hQdisj hcd hc' hd'
      · exact hQdisj hcd hc' hd'
    have hweight (c : D.coe.oddComponents) : weight (B c) x = weight (border g (Q c)) x := by
      unfold weight
      rw [sum_filter]
      apply sum_congr rfl
      intro e _
      by_cases he : 0 < x e
      · simp [he]
      · simp [le_antisymm (le_of_not_gt he) (hx.1 e)]
    have hbound : (Fintype.card D.coe.oddComponents : ℝ) ≤ T.card := by
      calc
        (Fintype.card D.coe.oddComponents : ℝ) = ∑ _c : D.coe.oddComponents, (1 : ℝ) := by simp
        _ ≤ ∑ c, weight (B c) x := sum_le_sum fun c _ => by
          rw [hweight]
          exact hx.2.2.2 (Q c) (hQ c) (hQodd c)
        _ = weight (univ.disjiUnion B hd) x := by unfold weight; rw [sum_disjiUnion]
        _ ≤ weight (border g T) x := sum_le_sum_of_subset_of_nonneg
          (fun e he => by obtain ⟨c, _, hc⟩ := mem_disjiUnion.mp he; exact (hB c e hc).1)
          (fun e _ _ => hx.1 e)
        _ ≤ ∑ v ∈ T, weight (star g v) x := by
          rw [sum_stars g T x (fun e he => hx.2.1 e (fun h => h.2.2 he))]
          have hnon := sum_nonneg (s := inside g T) (fun e _ => hx.1 e)
          change 0 ≤ weight (inside g T) x at hnon
          linarith
        _ = T.card := by
          calc
            _ = ∑ _v ∈ T, (1 : ℝ) := sum_congr rfl (fun v hvT => hx.2.2.1 v (hT hvT))
            _ = _ := by simp
    intro hbad
    apply (not_lt_of_ge (show D.coe.oddComponents.ncard ≤ S.ncard by
      have hh : Fintype.card D.coe.oddComponents ≤ T.card := by exact_mod_cast hbound
      simpa [T, Set.ncard_eq_toFinset_card', Set.toFinset_card] using hh)) hbad
  obtain ⟨K, hK⟩ := hmatch
  let K' := K.spanningCoe
  have hrep (a : K'.edgeFinset) :
      ∃ e, 0 < x e ∧ s((g e).1, (g e).2) = a.val.map Subtype.val := by
    obtain ⟨p, q, hpq⟩ := Sym2.exists.mp (show ∃ a₀ : Sym2 W, a.val = a₀ from ⟨a.val, rfl⟩)
    have hh : K'.Adj p q := mem_edgeFinset.mp (hpq ▸ a.property)
    obtain ⟨e, he, heq⟩ := K.adj_sub hh
    exact ⟨e, he, heq.trans (congrArg (Sym2.map Subtype.val) hpq).symm⟩
  choose f hfpos hfeq using hrep
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    rw [← hfeq a, ← hfeq b, hab]
  let fi : K'.edgeFinset ↪ E := ⟨f, hfinj⟩
  let M := univ.map fi
  have hMpos (e : E) (he : e ∈ M) : 0 < x e := by
    obtain ⟨a, _, rfl⟩ := mem_map.mp he
    exact hfpos a
  refine ⟨M, ⟨fun e he => hv e (hMpos e he), ?_⟩, hMpos⟩
  intro v hvW
  let a : W := ⟨v, hvW⟩
  have hinc (p : K'.edgeFinset) : fi p ∈ star g v ↔ a ∈ p.val := by
    have hh : fi p ∈ star g v ↔ (g (f p)).1 = v ∨ (g (f p)).2 = v := mem_filter_univ _
    rw [hh, or_congr eq_comm eq_comm, ← Sym2.mem_iff, hfeq, Sym2.mem_map]
    exact ⟨fun ⟨b, hb, hba⟩ => (Subtype.val_injective hba : b = a) ▸ hb,
      fun h => ⟨a, h, rfl⟩⟩
  have hm : M ∩ star g v = (univ.filter (fun p : K'.edgeFinset => a ∈ p.val)).map fi := by
    ext e
    simp only [M, mem_inter, mem_map, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (hinc p).mp hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, (hinc p).mpr hp⟩
  rw [hm, card_map]
  have hcard : (univ.filter (fun p : K'.edgeFinset => a ∈ p.val)).card =
      (K'.incidenceFinset a).card := by
    rw [← Fintype.card_coe (univ.filter (fun p : K'.edgeFinset => a ∈ p.val)),
      ← Fintype.card_coe (K'.incidenceFinset a)]
    apply Fintype.card_congr
    rw [incidenceFinset_eq_filter]
    exact ⟨fun p => ⟨p.val.val, mem_filter.mpr ⟨p.val.property, (mem_filter.mp p.property).2⟩⟩,
      fun p => ⟨⟨p.val, (mem_filter.mp p.property).1⟩, mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp p.property).2⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [hcard, card_incidenceFinset_eq_degree]
  exact degree_eq_one_iff_existsUnique_adj.mpr ((Subgraph.isPerfectMatching_iff.mp hK) a)

def shrink (U : Finset V) (r : V) (v : V) : V := if v ∈ U then v else r

lemma tight_cut_contraction (g : E → V × V) (W U : Finset V) (r : V) (x : E → ℝ)
    (hx : Feasible g W x) (hU : U ⊆ W) (hr : r ∈ W \ U)
    (hodd : Odd (W \ U).card) (htight : weight (border g U) x = 1) :
    let g' := fun e => (shrink U r (g e).1, shrink U r (g e).2)
    let x' := fun e => if e ∈ inside g (W \ U) then 0 else x e
    Feasible g' (insert r U) x' := by
  intro g' x'
  have hrU : r ∉ U := (mem_sdiff.mp hr).2
  have hnon (e : E) : 0 ≤ x' e := by
    change 0 ≤ ite _ 0 (x e)
    split <;> first | exact le_rfl | exact hx.1 e
  have hz (e : E) (he : ¬ valid g' (insert r U) e) : x' e = 0 := by
    by_cases hv : valid g W e
    · have hcases : (g e).1 ∉ U ∧ (g e).2 ∉ U := by
        by_contra hn
        apply he
        unfold valid
        dsimp [g', shrink]
        by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U
        · simp [ha, hb, hv.2.2]
        · simp [ha, hb, (show (g e).1 ≠ r from fun h => hrU (h ▸ ha))]
        · simp [ha, hb, (show r ≠ (g e).2 from fun h => hrU (h.symm ▸ hb))]
        · exact (hn ⟨ha, hb⟩).elim
      simp [x', inside, hv.1, hv.2.1, hcases.1, hcases.2]
    · simp [x', hx.2.1 e hv]
  let pre := fun Q : Finset V => if r ∈ Q then Q.erase r ∪ (W \ U) else Q
  have hp (Q : Finset V) (hQ : Q ⊆ insert r U) :
      ∀ v ∈ W, v ∈ pre Q ↔ shrink U r v ∈ Q := by
    intro v hv
    by_cases h : r ∈ Q <;> by_cases hvU : v ∈ U
    · have hvr : v ≠ r := fun hv' => hrU (hv' ▸ hvU)
      simp [pre, shrink, h, hvU, hvr]
    · simp [pre, shrink, h, hvU, hv]
    · simp [pre, shrink, h, hvU]
    · have hnv : v ∉ Q := fun hvQ => by
        rcases mem_insert.mp (hQ hvQ) with rfl | hv'
        · exact h hvQ
        · exact hvU hv'
      simp [pre, shrink, h, hvU, hnv]
  have hborder (Q : Finset V) (hQ : Q ⊆ insert r U) :
      weight (border g' Q) x' = weight (border g (pre Q)) x := by
    simp only [weight, border, sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases hv : valid g W e
    · have ha := hp Q hQ _ hv.1
      have hb := hp Q hQ _ hv.2.1
      change (if ¬ (shrink U r (g e).1 ∈ Q ↔ shrink U r (g e).2 ∈ Q) then x' e else 0)
        = if ¬ ((g e).1 ∈ pre Q ↔ (g e).2 ∈ pre Q) then x e else 0
      by_cases hi : e ∈ inside g (W \ U)
      · have hh := mem_filter.mp hi
        have h₁ := (mem_sdiff.mp hh.2.1).2
        have h₂ := (mem_sdiff.mp hh.2.2).2
        simp [ha, hb, shrink, h₁, h₂]
      · simp [ha, hb, x', hi]
    · simp [x', hx.2.1 e hv]
  refine ⟨hnon, hz, ?_, ?_⟩
  · intro v hv
    rw [← border_singleton_weight g' (insert r U) x' hz v,
      hborder {v} (singleton_subset_iff.mpr hv)]
    rcases mem_insert.mp hv with rfl | hvU
    · have hpre : pre {v} = W \ U := by simp [pre]
      rw [hpre, border_compl_weight g W U x hx.2.1, htight]
    · have hvne : r ≠ v := fun h => hrU (h.symm ▸ hvU)
      rw [show pre {v} = {v} by simp [pre, hvne], border_singleton_weight g W x hx.2.1]
      exact hx.2.2.1 v (hU hvU)
  · intro Q hQ ho
    rw [hborder Q hQ]
    have hQU : Q.erase r ⊆ U := by
      intro v hv
      exact (mem_insert.mp (hQ (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
    by_cases hrQ : r ∈ Q
    · rw [show pre Q = Q.erase r ∪ (W \ U) by simp [pre, hrQ]]
      apply hx.2.2.2 _ (union_subset (hQU.trans hU) sdiff_subset)
      rw [card_union_of_disjoint (disjoint_left.mpr fun v hv₁ hv₂ =>
        (mem_sdiff.mp hv₂).2 (hQU hv₁)), card_erase_of_mem hrQ, Nat.odd_iff]
      rw [Nat.odd_iff] at ho hodd
      have hpos := card_pos.mpr ⟨r, hrQ⟩
      omega
    · have hQU' : Q ⊆ U := erase_eq_of_notMem hrQ ▸ hQU
      simpa [pre, hrQ] using hx.2.2.2 Q (hQU'.trans hU) ho

lemma positive_matching_combination (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (matchingPoints g W)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (M : ι → Finset E),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Matching g W (M i)) ∧
      ∀ e, (∑ i, w i * indicator (M i) e) = x e := by
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hz' (i : ι) : ∃ M, Matching g W M ∧ z i = indicator M := hz i
  choose M hM hzi using hz'
  let S := (univ : Finset ι).filter (fun i => 0 < w i)
  have hz₀ (i : ι) (hi : ¬ 0 < w i) : w i = 0 := le_antisymm (le_of_not_gt hi) (hw₀ i)
  refine ⟨S, inferInstance, fun i => w i.val, fun i => M i.val,
    fun i => (mem_filter.mp i.property).2, ?_, fun i => hM i.val, fun e => ?_⟩
  · rw [sum_coe_sort, show ∑ i ∈ S, w i = ∑ i, w i by
      simp only [S, sum_filter]; apply sum_congr rfl
      intro i _; by_cases hi : 0 < w i <;> simp [hi, hz₀ i], hw₁]
  · change (∑ i : S, (fun j => w j * indicator (M j) e) i.val) = x e
    rw [sum_coe_sort (s := S) (f := fun i => w i * indicator (M i) e),
      show ∑ i ∈ S, w i * indicator (M i) e = ∑ i, w i * indicator (M i) e by
      simp only [S, sum_filter]; apply sum_congr rfl
      intro i _; by_cases hi : 0 < w i <;> simp [hi, hz₀ i]]
    have h := congrFun hsum e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzi] using h

lemma contracted_matching_edge (g : E → V × V) (W U : Finset V) (r : V) (M : Finset E)
    (hr : r ∈ W \ U)
    (hM : Matching (fun e => (shrink U r (g e).1, shrink U r (g e).2)) (insert r U) M)
    (hvalid : ∀ e ∈ M, valid g W e) :
    (∀ e ∈ M, e ∉ inside g (W \ U)) ∧
    (∃ e, M ∩ border g U = {e}) ∧
    (∀ v ∈ U, (M ∩ star g v).card = 1) := by
  have hno (e : E) (he : e ∈ M) : e ∉ inside g (W \ U) := by
    intro hi
    have h := (mem_filter.mp hi).2
    have hne := (hM.1 e he).2.2
    exact hne (by simp [shrink, (mem_sdiff.mp h.1).2, (mem_sdiff.mp h.2).2])
  let g' := fun e => (shrink U r (g e).1, shrink U r (g e).2)
  have hrU : r ∉ U := (mem_sdiff.mp hr).2
  have hrEq : M ∩ star g' r = M ∩ border g U := by
    ext e
    simp only [mem_inter, star, border, mem_filter, mem_univ, true_and, g', shrink]
    by_cases hm : e ∈ M
    · have he := hvalid e hm
      have h := hno e hm
      by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U
      · have ha' : (g e).1 ≠ r := fun t => hrU (t ▸ ha)
        have hb' : (g e).2 ≠ r := fun t => hrU (t ▸ hb)
        simp [hm, ha, hb, ha', hb']
      · simp [hm, ha, hb]
      · simp [hm, ha, hb]
      · exact (h (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨he.1, ha⟩,
          mem_sdiff.mpr ⟨he.2.1, hb⟩⟩)).elim
    · simp [hm]
  refine ⟨hno, card_eq_one.mp (hrEq ▸ hM.2 r (mem_insert_self _ _)), fun v hv => ?_⟩
  have hvne : r ≠ v := fun h => hrU (h.symm ▸ hv)
  have hs : star g' v = star g v := by
    ext e
    have h₁ : e ∈ star g' v ↔ (g' e).1 = v ∨ (g' e).2 = v := mem_filter_univ _
    have h₂ : e ∈ star g v ↔ (g e).1 = v ∨ (g e).2 = v := mem_filter_univ _
    rw [h₁, h₂]
    dsimp [g', shrink]
    by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
      simp [ha, hb, hvne] <;> aesop
  exact hs ▸ hM.2 v (mem_insert_of_mem hv)

lemma glue_matchings (g : E → V × V) (W U : Finset V) (L R : Finset E)
    (hL : ∀ e ∈ L, valid g W e) (hR : ∀ e ∈ R, valid g W e)
    (hl : ∀ e ∈ L, e ∉ inside g (W \ U)) (hr : ∀ e ∈ R, e ∉ inside g U)
    (hcut : L ∩ border g U = R ∩ border g U)
    (hDl : ∀ v ∈ U, (L ∩ star g v).card = 1)
    (hDr : ∀ v ∈ W \ U, (R ∩ star g v).card = 1) :
    Matching g W (L ∪ R) := by
  refine ⟨fun e he => (mem_union.mp he).elim (hL e) (hR e), fun v hv => ?_⟩
  by_cases hvU : v ∈ U
  · suffices hh : (L ∪ R) ∩ star g v = L ∩ star g v by rw [hh]; exact hDl v hvU
    ext e
    simp only [mem_inter, mem_union]
    refine ⟨fun ⟨he, hs⟩ => ⟨he.elim id (fun heR => ?_), hs⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
    have hB : e ∈ border g U := by
      have hs' := (mem_filter.mp hs).2
      have hh := hr e heR
      simp only [border, mem_filter, mem_univ, true_and]
      simp only [inside, mem_filter, mem_univ, true_and] at hh
      rcases hs' with ha | hb
      · exact fun h => hh ⟨ha.symm ▸ hvU, h.mp (ha.symm ▸ hvU)⟩
      · exact fun h => hh ⟨h.mpr (hb.symm ▸ hvU), hb.symm ▸ hvU⟩
    exact (mem_inter.mp (hcut.symm ▸ mem_inter.mpr ⟨heR, hB⟩)).1
  · suffices hh : (L ∪ R) ∩ star g v = R ∩ star g v by
      rw [hh]; exact hDr v (mem_sdiff.mpr ⟨hv, hvU⟩)
    ext e
    simp only [mem_inter, mem_union]
    refine ⟨fun ⟨he, hs⟩ => ⟨he.elim (fun heL => ?_) id, hs⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩
    have hh := hl e heL
    have hval := hL e heL
    have hB : e ∈ border g U := by
      simp only [border, mem_filter, mem_univ, true_and]
      simp only [inside, mem_filter, mem_univ, true_and, mem_sdiff] at hh
      rcases (mem_filter.mp hs).2 with ha | hb
      · have hnot : (g e).1 ∉ U := ha.symm ▸ hvU
        exact fun h => hh ⟨⟨hval.1, hnot⟩, hval.2.1, fun ht => hnot (h.mpr ht)⟩
      · have hnot : (g e).2 ∉ U := hb.symm ▸ hvU
        exact fun h => hh ⟨⟨hval.1, fun ht => hnot (h.mp ht)⟩, hval.2.1, hnot⟩
    exact (mem_inter.mp (hcut ▸ mem_inter.mpr ⟨heL, hB⟩)).1

-- Couple the two distributions by their common marginal on the unique cut edge.
lemma tight_cut_glue (g : E → V × V) (W U : Finset V) (l r : V) (x : E → ℝ)
    (hx : Feasible g W x) (hU : U ⊆ W) (hl : l ∈ U) (hr : r ∈ W \ U)
    (hleft : (fun e => if e ∈ inside g (W \ U) then 0 else x e) ∈
      convexHull ℝ (matchingPoints (fun e => (shrink U r (g e).1, shrink U r (g e).2))
        (insert r U)))
    (hright : (fun e => if e ∈ inside g U then 0 else x e) ∈
      convexHull ℝ (matchingPoints
        (fun e => (shrink (W \ U) l (g e).1, shrink (W \ U) l (g e).2))
        (insert l (W \ U)))) :
    x ∈ convexHull ℝ (matchingPoints g W) := by
  obtain ⟨ι, _, p, L, hp, hp₁, hL, hLE⟩ := positive_matching_combination _ _ _ hleft
  obtain ⟨κ, _, q, R, hq, hq₁, hR, hRE⟩ := positive_matching_combination _ _ _ hright
  have hlpos (i : ι) (e : E) (he : e ∈ L i) : 0 < x e := by
    have h := single_le_sum (s := (univ : Finset ι))
      (f := fun j => p j * indicator (L j) e)
      (fun j _ => mul_nonneg (hp j).le (by simp [indicator, apply_ite])) (mem_univ i)
    rw [hLE, show indicator (L i) e = 1 by simp [indicator, he], mul_one] at h
    split at h
    · exact (not_lt_of_ge h (hp i)).elim
    · exact (hp i).trans_le h
  have hrpos (j : κ) (e : E) (he : e ∈ R j) : 0 < x e := by
    have h := single_le_sum (s := (univ : Finset κ))
      (f := fun k => q k * indicator (R k) e)
      (fun k _ => mul_nonneg (hq k).le (by simp [indicator, apply_ite])) (mem_univ j)
    rw [hRE, show indicator (R j) e = 1 by simp [indicator, he], mul_one] at h
    split at h
    · exact (not_lt_of_ge h (hq j)).elim
    · exact (hq j).trans_le h
  have hv (e : E) (h : 0 < x e) : valid g W e := by
    by_contra hn
    exact h.ne' (hx.2.1 e hn)
  have hvL (i : ι) (e : E) (he : e ∈ L i) := hv e (hlpos i e he)
  have hvR (j : κ) (e : E) (he : e ∈ R j) := hv e (hrpos j e he)
  have hcomp : W \ (W \ U) = U := by ext v; simp; aesop
  have hLc (i : ι) := contracted_matching_edge g W U r (L i) hr (hL i) (hvL i)
  have hRc (j : κ) := contracted_matching_edge g W (W \ U) l (R j) (hcomp.symm ▸ hl)
    (hR j) (hvR j)
  have hRcut (j : κ) : R j ∩ border g (W \ U) = R j ∩ border g U := by
    ext e
    simp only [mem_inter, border, mem_filter, mem_univ, true_and]
    by_cases he : e ∈ R j
    · have h := hvR j e he
      by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
        simp [he, h.1, h.2.1, ha, hb]
    · simp [he]
  choose a ha using fun i => (hLc i).2.1
  choose b hb using fun j => (hRcut j).symm ▸ (hRc j).2.1
  have hamem (i : ι) : a i ∈ L i ∩ border g U := by rw [ha]; simp
  have hbmem (j : κ) : b j ∈ R j ∩ border g U := by rw [hb]; simp
  have ha_pos (i : ι) : 0 < x (a i) := hlpos i _ (mem_inter.mp (hamem i)).1
  have hb_pos (j : κ) : 0 < x (b j) := hrpos j _ (mem_inter.mp (hbmem j)).1
  have hnotin (e : E) (he : e ∈ border g U) :
      e ∉ inside g U ∧ e ∉ inside g (W \ U) := by
    have he' := (mem_filter.mp he).2
    constructor <;> intro hi
    · have hh := (mem_filter.mp hi).2
      exact he' (iff_of_true hh.1 hh.2)
    · have hh := (mem_filter.mp hi).2
      exact he' (iff_of_false (mem_sdiff.mp hh.1).2 (mem_sdiff.mp hh.2).2)
  have hma (e : E) (he : e ∈ border g U) : (∑ i, if a i = e then p i else 0) = x e := by
    calc
      _ = ∑ i, p i * indicator (L i) e := by
        apply sum_congr rfl
        intro i _
        have hm : e ∈ L i ↔ a i = e := by
          rw [show (a i = e) ↔ e = a i from eq_comm, ← mem_singleton, ← ha, mem_inter]
          exact ⟨fun h => ⟨h, he⟩, And.left⟩
        simp [indicator, hm, mul_ite]
      _ = x e := by rw [hLE, if_neg (hnotin e he).2]
  have hmb (e : E) (he : e ∈ border g U) : (∑ j, if b j = e then q j else 0) = x e := by
    calc
      _ = ∑ j, q j * indicator (R j) e := by
        apply sum_congr rfl
        intro j _
        have hm : e ∈ R j ↔ b j = e := by
          rw [show (b j = e) ↔ e = b j from eq_comm, ← mem_singleton, ← hb, mem_inter]
          exact ⟨fun h => ⟨h, he⟩, And.left⟩
        simp [indicator, hm, mul_ite]
      _ = x e := by rw [hRE, if_neg (hnotin e he).1]
  let w (i : ι) (j : κ) := if a i = b j then p i * q j / x (a i) else 0
  have hrow (i : ι) : (∑ j, w i j) = p i := by
    calc
      _ = p i / x (a i) * ∑ j, if b j = a i then q j else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        by_cases h : a i = b j <;> simp [w, h, eq_comm, mul_div_right_comm]
      _ = p i := by rw [hmb _ (mem_inter.mp (hamem i)).2]; field_simp [(ha_pos i).ne']
  have hcol (j : κ) : (∑ i, w i j) = q j := by
    calc
      _ = q j / x (b j) * ∑ i, if a i = b j then p i else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        by_cases h : a i = b j
        · simp [w, h, mul_div_right_comm]
          ring
        · simp [w, h]
      _ = q j := by rw [hma _ (mem_inter.mp (hbmem j)).2]; field_simp [(hb_pos j).ne']
  have hsum : (∑ i, ∑ j, w i j) = 1 := by simp [hrow, hp₁]
  have hex : ∃ i j, a i = b j := by
    by_contra hn
    push Not at hn
    simp [w, hn] at hsum
  obtain ⟨i₀, j₀, h₀⟩ := hex
  have hglue {i j} (h : a i = b j) : Matching g W (L i ∪ R j) :=
    glue_matchings g W U (L i) (R j) (hvL i) (hvR j) (hLc i).1
      (fun e he => hcomp ▸ (hRc j).1 e he) (by rw [ha, hb, h]) (hLc i).2.2 (hRc j).2.2
  let M (ij : ι × κ) :=
    if a ij.1 = b ij.2 then L ij.1 ∪ R ij.2 else L i₀ ∪ R j₀
  refine mem_convexHull_of_exists_fintype (fun ij : ι × κ => w ij.1 ij.2)
    (fun ij => indicator (M ij)) ?_ ?_ ?_ ?_
  · intro ij
    by_cases h : a ij.1 = b ij.2 <;> simp [w, h]
    exact div_nonneg (mul_nonneg (hp _).le (hq _).le) (hb_pos _).le
  · simpa only [Fintype.sum_prod_type] using hsum
  · intro ij
    refine ⟨M ij, ?_, rfl⟩
    by_cases h : a ij.1 = b ij.2
    · simpa [M, h] using hglue h
    · simpa [M, h] using hglue h₀
  · ext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    by_cases he : e ∈ inside g (W \ U)
    · calc
        _ = ∑ i, ∑ j, w i j * indicator (R j) e := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          by_cases h : a i = b j
          · have hn : e ∉ L i := fun hmem => (hLc i).1 e hmem he
            simp [M, h, indicator, hn]
          · simp [w, h]
        _ = ∑ j, q j * indicator (R j) e := by
          rw [sum_comm]
          simp only [← sum_mul, hcol]
        _ = x e := by
          rw [hRE, if_neg]
          intro hi
          exact (mem_sdiff.mp (mem_filter.mp he).2.1).2 (mem_filter.mp hi).2.1
    · calc
        _ = ∑ i, ∑ j, w i j * indicator (L i) e := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          by_cases h : a i = b j
          · have himp (hm : e ∈ R j) : e ∈ L i := by
              have hv' := hvR j e hm
              have hout : e ∉ inside g U := hcomp ▸ (hRc j).1 e hm
              have hB : e ∈ border g U := by
                simp only [border, mem_filter, mem_univ, true_and]
                intro heq
                by_cases he₁ : (g e).1 ∈ U
                · exact hout (mem_filter.mpr ⟨mem_univ _, he₁, heq.mp he₁⟩)
                · exact he (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hv'.1, he₁⟩,
                    mem_sdiff.mpr ⟨hv'.2.1, fun h₂ => he₁ (heq.mpr h₂)⟩⟩)
              have heq : L i ∩ border g U = R j ∩ border g U := by rw [ha, hb, h]
              exact (mem_inter.mp (heq.symm ▸ mem_inter.mpr ⟨hm, hB⟩)).1
            simp [M, h, indicator, or_iff_left_of_imp himp]
          · simp [w, h]
        _ = _ := by simp only [← sum_mul, hrow, hLE, if_neg he]

omit [DecidableEq E] in
lemma feasible_even (g : E → V × V) (W : Finset V) {x : E → ℝ}
    (hx : Feasible g W x) : Even W.card := by
  by_contra hn
  have ho := hx.2.2.2 W Subset.rfl (Nat.not_even_iff_odd.mp hn)
  have hz : weight (border g W) x = 0 := by
    unfold weight
    apply sum_eq_zero
    intro e he
    apply hx.2.1 e
    intro hv
    exact (mem_filter.mp he).2 (iff_of_true hv.1 hv.2.1)
  linarith

lemma odd_compl {W U : Finset V} (hU : U ⊆ W) (hW : Even W.card)
    (ho : Odd U.card) : Odd (W \ U).card := by
  rw [card_sdiff_of_subset hU, Nat.odd_iff]
  have hle := card_le_card hU
  rw [Nat.even_iff] at hW
  rw [Nat.odd_iff] at ho
  omega

-- When all nontrivial odd cuts are slack, extend the segment from a supported matching
-- through the fractional point. Extremality forces the two points to coincide.
lemma extreme_of_slack [Fintype V] (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : x ∈ ({x | Feasible g W x} : Set (E → ℝ)).extremePoints ℝ)
    (hslack : ∀ U ⊆ W, Odd U.card → 1 < U.card → 1 < (W \ U).card →
      1 < weight (border g U) x) :
    x ∈ matchingPoints g W := by
  rw [mem_extremePoints_iff_left] at hx
  have hx' : Feasible g W x := hx.1
  obtain ⟨M, hM, hpos⟩ := exists_matching_of_feasible g W x hx'
  let m := indicator M
  have hm : Feasible g W m := matching_feasible g W M hM
  let z : ℝ → E → ℝ := fun t => (1 + t) • x + (-t) • m
  have hz0 : z 0 = x := by simp [z]
  have hcont : Continuous z := by unfold z; fun_prop
  have hzero (t : ℝ) (e : E) (he : ¬ valid g W e) : z t e = 0 := by
    change (1 + t) * x e + (-t) * m e = 0
    simp [hx'.2.1 e he, hm.2.1 e he]
  have hdeg (t : ℝ) (v : V) (hv : v ∈ W) : weight (star g v) (z t) = 1 := by
    simp only [z, weight_add, weight_smul, hx'.2.2.1 v hv, hm.2.2.1 v hv]
    ring
  have hcoord : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, 0 ≤ z t e := by
    suffices h : ∀ᶠ t : ℝ in 𝓝 0, ∀ e ∈ (univ : Finset E), 0 ≤ z t e by simpa using h
    apply (Filter.eventually_all_finset _).mpr
    intro e _
    by_cases h : x e = 0
    · have hnot : e ∉ M := fun he => (hpos e he).ne' h
      filter_upwards [] with t
      change 0 ≤ (1 + t) * x e + (-t) * m e
      simp [h, m, indicator, hnot]
    · have ht : 0 < z 0 e := by rw [hz0]; exact lt_of_le_of_ne (hx'.1 e) (Ne.symm h)
      exact (continuous_const.continuousAt.eventually_lt
        (((continuous_apply e).comp hcont).continuousAt) ht).mono
        (fun _ h => le_of_lt h)
  have hcut : ∀ᶠ t : ℝ in 𝓝 0, ∀ U ⊆ W, Odd U.card → 1 ≤ weight (border g U) (z t) := by
    suffices h : ∀ᶠ t : ℝ in 𝓝 0, ∀ U ∈ (univ : Finset (Finset V)), U ⊆ W →
        Odd U.card → 1 ≤ weight (border g U) (z t) by simpa using h
    apply (Filter.eventually_all_finset _).mpr
    intro U _
    by_cases h : U ⊆ W ∧ Odd U.card
    · have ho := odd_compl h.1 (feasible_even g W hx') h.2
      by_cases hs : 1 < U.card ∧ 1 < (W \ U).card
      · have ht : 1 < weight (border g U) (z 0) := by
          rw [hz0]; exact hslack U h.1 h.2 hs.1 hs.2
        filter_upwards [continuous_const.continuousAt.eventually_lt
          (((continuous_weight (border g U)).comp hcont).continuousAt) ht] with t ht _ _
        exact ht.le
      · filter_upwards [] with t _ _
        have hcase : U.card = 1 ∨ (W \ U).card = 1 := by
          have h₁ := h.2.pos
          have h₂ := ho.pos
          omega
        rcases hcase with h₁ | h₂
        · obtain ⟨v, rfl⟩ := card_eq_one.mp h₁
          rw [border_singleton_weight g W _ (hzero t), hdeg t v (h.1 (by simp))]
        · obtain ⟨v, hv⟩ := card_eq_one.mp h₂
          have hmem : v ∈ W \ U := by rw [hv]; simp
          rw [← border_compl_weight g W U _ (hzero t), hv,
            border_singleton_weight g W _ (hzero t), hdeg t v (mem_sdiff.mp hmem).1]
    · filter_upwards [] with _ h₁ h₂
      exact (h ⟨h₁, h₂⟩).elim
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, Feasible g W (z t) := by
    filter_upwards [hcoord, hcut] with t ha hb
    exact ⟨ha, hzero t, hdeg t, hb⟩
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  obtain ⟨t, ht, htε⟩ := exists_between hε
  have hzt : Feasible g W (z t) := hnear (by simpa [Real.dist_eq, abs_of_pos ht])
  have hp : 0 < 1 + t := by positivity
  have hseg : x ∈ openSegment ℝ m (z t) := by
    refine ⟨t / (1 + t), 1 / (1 + t), div_pos ht hp, div_pos one_pos hp, ?_, ?_⟩
    · field_simp
      ring
    · ext e
      change t / (1 + t) * m e + 1 / (1 + t) * ((1 + t) * x e + (-t) * m e) = x e
      field_simp
      ring
  exact ⟨M, hM, (hx.2 m hm (z t) hzt hseg).symm⟩

/-- Edmonds' perfect matching polytope theorem for a graph with labelled edges. -/
theorem fractional_matching [Fintype V] (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : Feasible g W x) :
    x ∈ convexHull ℝ (matchingPoints g W) := by
  classical
  suffices h : ∀ (n : ℕ) (W : Finset V), W.card = n → ∀ g : E → V × V,
      {x | Feasible g W x} ⊆ convexHull ℝ (matchingPoints g W) from h W.card W rfl g hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hW g
    have hfin : (matchingPoints g W).Finite := by
      refine (Set.finite_range (indicator (E := E))).subset ?_
      rintro y ⟨M, _, rfl⟩
      exact ⟨M, rfl⟩
    rw [← closure_convexHull_extremePoints (feasible_compact g W) (feasible_convex g W)]
    apply closure_minimal _ (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
    apply convexHull_min (𝕜 := ℝ) _ (convex_convexHull ℝ _)
    intro y hy
    by_cases hs : ∀ U ⊆ W, Odd U.card → 1 < U.card → 1 < (W \ U).card →
        1 < weight (border g U) y
    · exact subset_convexHull ℝ _ (extreme_of_slack g W y hy hs)
    · push Not at hs
      obtain ⟨U, hU, ho, hc, hcc, ht⟩ := hs
      have hfeas : Feasible g W y := hy.1
      have he := feasible_even g W hfeas
      have hco := odd_compl hU he ho
      have ht' := le_antisymm ht (hfeas.2.2.2 U hU ho)
      obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < U.card)
      obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < (W \ U).card)
      have hrU : r ∉ U := (mem_sdiff.mp hr).2
      have hlU : l ∉ W \ U := by simp [hl]
      have hh := card_sdiff_of_subset hU
      refine tight_cut_glue g W U l r y hfeas hU hl hr ?_ ?_
      · apply ih (insert r U).card (by rw [card_insert_of_notMem hrU]; omega) _ rfl
        exact tight_cut_contraction g W U r y hfeas hU hr hco ht'
      · apply ih (insert l (W \ U)).card (by rw [card_insert_of_notMem hlU]; omega) _ rfl
        have hcompl : W \ (W \ U) = U := by ext v; simp; aesop
        have hh' := tight_cut_contraction g W (W \ U) l y hfeas sdiff_subset
          (hcompl.symm ▸ hl) (hcompl.symm ▸ ho)
          ((border_compl_weight g W U y hfeas.2.1).trans ht')
        simpa only [Set.mem_ofPred_eq, hcompl] using hh'

omit [Fintype E] in
lemma weight_expectation {ι : Type} [Fintype ι] (S : Finset E)
    (w : ι → ℝ) (M : ι → Finset E) :
    weight S (∑ i, w i • indicator (M i)) =
      ∑ i, w i * ((M i ∩ S).card : ℝ) := by
  simp only [weight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  exact weight_indicator S (M i)

-- Adapted conclusion to retain the support condition.
lemma choose_matching_of_convex_combination (g : E → V × V) (W : Finset V)
    (x : E → ℝ) (C : Finset E) (hx : x ∈ convexHull ℝ (matchingPoints g W)) :
    ∃ M, Matching g W M ∧ ((M ∩ C).card : ℝ) ≤ weight C x ∧
      ∀ e ∈ M, x e ≠ 0 := by
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hz' (i : ι) : ∃ M, Matching g W M ∧ z i = indicator M := hz i
  choose M hM hzi using hz'
  simp_rw [hzi] at hsum
  have havg (S : Finset E) :
      weight S x = ∑ i, w i * ((M i ∩ S).card : ℝ) := by
    rw [← hsum, weight_expectation]
  have hsome : ∃ i, 0 < w i := by
    by_contra hn
    push Not at hn
    have hzero (i : ι) : w i = 0 := le_antisymm (hn i) (hw₀ i)
    simp [hzero] at hw₁
  have hsmall : ∃ i, 0 < w i ∧ ((M i ∩ C).card : ℝ) ≤ weight C x := by
    by_contra hn
    push Not at hn
    obtain ⟨k, hk⟩ := hsome
    have hb (i : ι) : w i * weight C x ≤ w i * ((M i ∩ C).card : ℝ) := by
      rcases (hw₀ i).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hn i h).le (hw₀ i)
    have hlt : ∑ i, w i * weight C x < ∑ i, w i * ((M i ∩ C).card : ℝ) :=
      sum_lt_sum (fun i _ => hb i)
        ⟨k, mem_univ _, mul_lt_mul_of_pos_left (hn k hk) hk⟩
    rw [← sum_mul, hw₁, one_mul, ← havg] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨k, hk, hkC⟩ := hsmall
  refine ⟨M k, hM k, hkC, ?_⟩
  intro e he
  have hp : 0 < weight {e} x := by
    rw [havg]
    refine sum_pos' (fun i _ => mul_nonneg (hw₀ i) (Nat.cast_nonneg _)) ?_
    exact ⟨k, mem_univ _, mul_pos hk (by simp [he])⟩
  simpa [weight] using hp.ne'

end Fractional
end BJJH1


/-!
A gadget for the even degree problem. Each vertex has two slots joined by
a twin edge. For every unordered pair, its two darts are joined to each
other and each dart has links to the two slots of its initial vertex.
Diagonal darts are excluded. The ordering just chooses one label for
the edge joining opposite darts.
-/
open Finset SimpleGraph BJJH1
open scoped Classical
namespace CycHit

abbrev Node (V : Type) := V ⊕ V ⊕ (V × V)
abbrev Label (V : Type) := V ⊕ (V × V) ⊕ (V × V) ⊕ (V × V)

variable {V : Type}

def a (u : V) : Node V := .inl u
def b (u : V) : Node V := .inr (.inl u)
def d (u v : V) : Node V := .inr (.inr (u,v))
def t (u : V) : Label V := .inl u
def l (u v : V) : Label V := .inr (.inl (u,v))
def r (u v : V) : Label V := .inr (.inr (.inl (u,v)))
def p (u v : V) : Label V := .inr (.inr (.inr (u,v)))

def ends : Label V → Node V × Node V
  | .inl u => (a u,b u)
  | .inr (.inl (u,v)) => (a u,d u v)
  | .inr (.inr (.inl (u,v))) => (b u,d u v)
  | .inr (.inr (.inr (u,v))) => (d u v,d v u)

variable [Fintype V]

noncomputable def nodes : Finset (Node V) :=
  univ.filter (fun z => Sum.elim (fun _ => True)
    (Sum.elim (fun _ => True) (fun w : V × V => w.1 ≠ w.2)) z)

lemma ma (u : V) : a u ∈ nodes := by simp [nodes,a]
lemma mb (u : V) : b u ∈ nodes := by simp [nodes,b]
lemma md (u v : V) : d u v ∈ nodes ↔ u ≠ v := by simp [nodes,d]

lemma labels_sum (x : Label V → ℝ) :
    ∑ e, x e = (∑ u, x (t u)) +
      ((∑ u, ∑ v, x (l u v)) + ((∑ u, ∑ v, x (r u v)) + ∑ u, ∑ v, x (p u v))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, t,l,r,p]

variable [LinearOrder V]

lemma wa (x : Label V → ℝ) (u : V) :
    weight (star ends (a u)) x = x (t u) + ∑ v, x (l u v) := by
  simp only [weight, BJJH1.star, sum_filter, labels_sum]
  simp [ends, a,b,d,t,l,r,p, sum_ite_irrel]

lemma wb (x : Label V → ℝ) (u : V) :
    weight (star ends (b u)) x = x (t u) + ∑ v, x (r u v) := by
  simp only [weight, BJJH1.star, sum_filter, labels_sum]
  simp [ends, a,b,d,t,l,r,p, sum_ite_irrel]

lemma wd (x : Label V → ℝ) (u v : V) (huv : u ≠ v) :
    weight (star ends (d u v)) x =
    x (l u v) + (x (r u v) + (x (p u v) + x (p v u))) := by
  have h (i j : V) :
      (if (i = u ∧ j = v) ∨ (j = u ∧ i = v) then x (p i j) else 0) =
      (if i = u then if j = v then x (p i j) else 0 else 0) +
      (if i = v then if j = u then x (p i j) else 0 else 0) := by
    by_cases hi : i = u
    · subst i; simp [huv]
    · by_cases hj : i = v
      · subst i; simp [huv.symm]
      · simp [hi,hj]
  simp only [weight, BJJH1.star, sum_filter, labels_sum]
  simp only [ends, a,b,d,t,l,r,p, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
    false_or, or_false, if_false, Finset.sum_const_zero, zero_add]
  change (∑ i, ∑ j, if i = u ∧ j = v then x (l i j) else 0) +
    ((∑ i, ∑ j, if i = u ∧ j = v then x (r i j) else 0) +
    (∑ i, ∑ j, if (i = u ∧ j = v) ∨ (j = u ∧ i = v) then x (p i j) else 0)) = _
  simp_rw [h]
  simp [ite_and, sum_add_distrib, sum_ite_irrel, l,r,p]



lemma group_weight (S : Finset (Label V)) (x : Label V → ℝ) :
    weight S x = ∑ u, ((if t u ∈ S then x (t u) else 0) +
      ∑ v, (((if l u v ∈ S then x (l u v) else 0) +
      (if r u v ∈ S then x (r u v) else 0)) + (if p u v ∈ S then x (p u v) else 0))) := by
  have h := labels_sum (fun e => if e ∈ S then x e else 0)
  have he : weight S x = ∑ e, if e ∈ S then x e else 0 := by
    simp [weight]
  rw [he, h]
  simp only [sum_add_distrib, add_assoc]

end CycHit

open Finset SimpleGraph BJJH1
open scoped Classical
namespace CycHit

variable {V : Type}
abbrev Family (V : Type) := V → Finset V

structure EvenSub (G : SimpleGraph V) (T : Finset V) (A : Family V) : Prop where
  sym : ∀ u v, v ∈ A u ↔ u ∈ A v
  sub : ∀ u v, v ∈ A u → G.Adj u v
  live : ∀ u v, v ∈ A u → u ∈ T
  even : ∀ u, Even (A u).card

def Pack (G : SimpleGraph V) (T : Finset V) (A : Family V) : Prop :=
  EvenSub G T A ∧ ∀ u, (A u).card ≤ 2

variable {G : SimpleGraph V} {T : Finset V} {A : Family V}

lemma EvenSub.no_loop (h : EvenSub G T A) (u : V) : u ∉ A u := by
  intro hu
  exact (h.sub u u hu).ne rfl

lemma Pack.deg (h : Pack G T A) (u : V) :
    (A u).card = 0 ∨ (A u).card = 2 := by
  obtain ⟨n,hn⟩ := h.1.even u
  have := h.2 u
  omega

variable [LinearOrder V]

/-- This vector may have negative twin coordinates for degrees over two. -/
noncomputable def flow (A : Family V) : Label V → ℝ
  | .inl u => 1 - ((A u).card : ℝ) / 2
  | .inr (.inl (u,v)) => if v ∈ A u then 1 / 2 else 0
  | .inr (.inr (.inl (u,v))) => if v ∈ A u then 1 / 2 else 0
  | .inr (.inr (.inr (u,v))) => if u < v ∧ v ∉ A u then 1 else 0

lemma flow_pair (h : EvenSub G T A) (u v : V) (huv : u ≠ v) :
    flow A (l u v) + (flow A (r u v) + (flow A (p u v) + flow A (p v u))) = 1 := by
  rcases lt_or_gt_of_ne huv with hu | hu <;> by_cases ha : v ∈ A u <;>
    norm_num [flow,l,r,p,hu,not_lt_of_ge hu.le, ← h.sym u v,ha]

variable [Fintype V]

lemma flow_a (A : Family V) (u : V) :
    flow A (t u) + ∑ v, flow A (l u v) = 1 := by
  have h : ∑ v, flow A (l u v) = ((A u).card : ℝ) * (1 / 2) := by
    simp [flow,l]
  rw [h]
  simp only [t,flow]
  ring

lemma flow_star (h : EvenSub G T A) (w : Node V) (hw : w ∈ nodes) :
    weight (BJJH1.star ends w) (flow A) = 1 := by
  rcases w with u | u | ⟨u,v⟩
  · exact (wa (flow A) u).trans (flow_a A u)
  · exact (wb (flow A) u).trans (flow_a A u)
  · have huv := (md u v).mp hw
    exact (wd (flow A) u v huv).trans (flow_pair h u v huv)

lemma flow_valid (h : EvenSub G T A) (e : Label V) (he : ¬valid ends nodes e) :
    flow A e = 0 := by
  rcases e with u | ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
  · exact (he ⟨ma u,mb u,by simp [ends,a,b]⟩).elim
  · by_cases hu : u = v
    · subst v; simp [flow,h.no_loop u]
    · exact (he ⟨ma u,(md u v).mpr hu,by simp [ends,a,d]⟩).elim
  · by_cases hu : u = v
    · subst v; simp [flow,h.no_loop u]
    · exact (he ⟨mb u,(md u v).mpr hu,by simp [ends,b,d]⟩).elim
  · by_cases hu : u = v
    · subst v; simp [flow]
    · exact (he ⟨(md u v).mpr hu,(md v u).mpr (Ne.symm hu),by simp [ends,d,hu]⟩).elim

end CycHit

open Finset SimpleGraph BJJH1
open scoped Classical
namespace CycHit

lemma border_iff {X Y : Type} [DecidableEq X] [Fintype Y] (g : Y → X × X) (U : Finset X)
    (e : Y) : e ∈ border g U ↔ ¬((g e).1 ∈ U ↔ (g e).2 ∈ U) := by
  simp [border]

lemma inside_iff {X Y : Type} [DecidableEq X] [Fintype Y] (g : Y → X × X) (U : Finset X)
    (e : Y) : e ∈ inside g U ↔ (g e).1 ∈ U ∧ (g e).2 ∈ U := by
  simp [inside]

variable {V : Type} [LinearOrder V] [Fintype V]
variable {G : SimpleGraph V} {T : Finset V} {A : Family V}

noncomputable def part (A : Family V) (S : Finset (Label V)) (u : V) : ℝ :=
  (if t u ∈ S then flow A (t u) else 0) +
      ∑ v, (((if l u v ∈ S then flow A (l u v) else 0) +
      (if r u v ∈ S then flow A (r u v) else 0)) +
      (if p u v ∈ S then flow A (p u v) else 0))

/-- Each separated pair of twins costs at least one in the cut, even
with the signed twin weight. Unseparated pairs contribute nonnegatively. -/
lemma cut_bound (A : Family V) (U : Finset (Node V)) :
    (∑ u : V, if a u ∈ U ↔ b u ∈ U then (0:ℝ) else 1) ≤
       weight (border ends U) (flow A) := by
  rw [group_weight]
  refine sum_le_sum ?_
  intro u _
  change _ ≤ part A (border ends U) u
  have ht : t u ∈ border ends U ↔ ¬(a u ∈ U ↔ b u ∈ U) := by
    rw [border_iff]
    rfl
  unfold part
  by_cases he : a u ∈ U ↔ b u ∈ U
  · rw [if_pos he, if_neg (fun hh => ht.mp hh he),zero_add]
    apply sum_nonneg
    intro v _
    refine add_nonneg (add_nonneg (ite_nonneg ?_ le_rfl) (ite_nonneg ?_ le_rfl))
        (ite_nonneg ?_ le_rfl)
    all_goals simp only [l,r,p,flow]; split <;> norm_num
  · rw [if_neg he, if_pos (ht.mpr he), ← flow_a A u]
    refine add_le_add le_rfl (sum_le_sum ?_)
    intro v _
    have hl : l u v ∈ border ends U ↔ ¬(a u ∈ U ↔ d u v ∈ U) := by
      rw [border_iff]
      rfl
    have hr : r u v ∈ border ends U ↔ ¬(b u ∈ U ↔ d u v ∈ U) := by
      rw [border_iff]
      rfl
    have hp : 0 ≤ (if p u v ∈ border ends U then flow A (p u v) else 0) := by
      refine ite_nonneg ?_ le_rfl
      simp only [p,flow]; split <;> norm_num
    refine le_add_of_le_of_nonneg ?_ hp
    have hnon : 0 ≤ flow A (l u v) := by simp only [l,flow]; split <;> norm_num
    have hsame : flow A (r u v) = flow A (l u v) := rfl
    rw [hsame]
    by_cases hv : l u v ∈ border ends U
    · rw [if_pos hv]; exact le_add_of_nonneg_right (ite_nonneg hnon le_rfl)
    · have hh : r u v ∈ border ends U := hr.mpr (fun hb =>
        hv (hl.mpr (fun ha => he (ha.trans hb.symm))))
      rw [if_neg hv,if_pos hh,zero_add]

def Whole (x : ℝ) := ∃ k : ℤ, x = (k:ℝ)

lemma wh_add {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact ⟨i+j, by simp⟩

lemma wh_sum {ι : Type} [Fintype ι] (f : ι → ℝ) (h : ∀ i, Whole (f i)) :
    Whole (∑ i, f i) := by
  unfold Whole at h
  choose k hk using h
  exact ⟨∑ i, k i, by simp [hk]⟩

lemma wh_zero : Whole 0 := ⟨0,by simp⟩
lemma wh_one : Whole 1 := ⟨1,by simp⟩

lemma wh_inside (h : EvenSub G T A) (U : Finset (Node V))
    (he : ∀ u, a u ∈ U ↔ b u ∈ U) :
    Whole (weight (inside ends U) (flow A)) := by
  rw [group_weight]
  apply wh_sum
  intro u
  apply wh_add
  · split
    · obtain ⟨k,hk⟩ := h.even u
      refine ⟨1 - (k : ℤ), ?_⟩
      simp only [t,flow,hk]
      push_cast
      ring
    · exact wh_zero
  · apply wh_sum
    intro v
    apply wh_add
    · have hm : l u v ∈ inside ends U ↔ r u v ∈ inside ends U := by
        rw [inside_iff,inside_iff]
        exact and_congr (he u) Iff.rfl
      by_cases hv : l u v ∈ inside ends U
      · rw [if_pos hv, if_pos (hm.mp hv)]
        simp only [l,r,flow]
        split <;> norm_num <;> first | exact wh_zero | exact wh_one
      · rw [if_neg hv, if_neg (mt hm.mpr hv),zero_add]
        exact wh_zero
    · split
      · simp only [p,flow]
        split <;> first | exact wh_zero | exact wh_one
      · exact wh_zero

lemma flow_cut (h : EvenSub G T A) (U : Finset (Node V))
    (hU : U ⊆ nodes) (ho : Odd U.card) :
    1 ≤ weight (border ends U) (flow A) := by
  have hb := cut_bound A U
  by_cases he : ∀ u, a u ∈ U ↔ b u ∈ U
  · simp only [he, iff_self, if_true,sum_const_zero] at hb
    have hs := sum_stars ends U (flow A)
      (fun e heq => flow_valid h e (fun hv => hv.2.2 heq))
    have hw : ∑ v ∈ U, weight (BJJH1.star ends v) (flow A) = (U.card:ℝ) := by
      calc
        _ = ∑ _v ∈ U, (1:ℝ) := sum_congr rfl (fun v hv => flow_star h v (hU hv))
        _ = _ := by simp
    obtain ⟨j,hj⟩ := wh_inside h U he
    obtain ⟨k,hk⟩ := ho
    rw [hw,hj,hk] at hs
    push_cast at hs
    have hkj : (j:ℝ) < (k:ℝ) + 1 := by linarith
    have hkj' : j < (k:ℤ) + 1 := by exact_mod_cast hkj
    have hkj'' : (j:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show j ≤ (k:ℤ) by omega)
    linarith
  · obtain ⟨u,hu⟩ := not_forall.mp he
    refine le_trans ?_ hb
    have h1 := single_le_sum (f := fun w => if a w ∈ U ↔ b w ∈ U then (0:ℝ) else 1)
      (fun w _ => by split <;> norm_num) (mem_univ u)
    rwa [if_neg hu] at h1

end CycHit

open Finset SimpleGraph BJJH1
open scoped Classical
namespace CycHit

variable {V : Type} [LinearOrder V] [Fintype V]
variable {G : SimpleGraph V} {T : Finset V} {M : Finset (Label V)}

noncomputable def used (M : Finset (Label V)) (u : V) : Finset V :=
  univ.filter (fun v => l u v ∈ M ∨ r u v ∈ M)

lemma used_iff (M : Finset (Label V)) (u v : V) :
    v ∈ used M u ↔ l u v ∈ M ∨ r u v ∈ M := by simp [used]

lemma mstar (h : Matching ends nodes M) (z : Node V) (hz : z ∈ nodes) :
    weight (BJJH1.star ends z) (indicator M) = 1 := by
  rw [weight_indicator,h.2 z hz,Nat.cast_one]

lemma used_row (h : Matching ends nodes M) (u v : V) (huv : u ≠ v) :
    indicator M (l u v) + indicator M (r u v) =
      1 - (indicator M (p u v) + indicator M (p v u)) := by
  have hd := mstar h _ ((md u v).mpr huv)
  rw [wd _ u v huv] at hd
  linarith only [hd]

lemma used_sym (h : Matching ends nodes M) (u v : V) :
    v ∈ used M u ↔ u ∈ used M v := by
  by_cases huv : u = v
  · subst v; rfl
  have he := used_row h u v huv
  have hf := used_row h v u (Ne.symm huv)
  have h1 (i j : V) : j ∈ used M i ↔ 0 < indicator M (l i j) + indicator M (r i j) := by
    rw [used_iff]
    by_cases hl : l i j ∈ M <;> by_cases hr : r i j ∈ M <;> norm_num [indicator,hl,hr]
  rw [h1,h1 v u,he,hf,add_comm (indicator M (p u v))]

lemma used_ind (h : Matching ends nodes M) (u v : V) :
    indicator M (l u v) + indicator M (r u v) =
      if v ∈ used M u then 1 else 0 := by
  have hne : l u v ∈ M → r u v ∉ M := by
    intro hl hr
    have huv := (md u v).mp (h.1 _ hl).2.1
    have he := used_row h u v huv
    have hn (e : Label V) : 0 ≤ indicator M e := by unfold indicator; split <;> norm_num
    rw [show indicator M (l u v) = 1 by simp [indicator,hl],
        show indicator M (r u v) = 1 by simp [indicator,hr]] at he
    linarith only [he,hn (p u v),hn (p v u)]
  by_cases hl : l u v ∈ M
  · simp [indicator,used_iff,hl,hne hl]
  · simp [indicator,used_iff,hl]

lemma used_card (h : Matching ends nodes M) (u : V) :
    ((used M u).card : ℝ) = 2 - 2 * indicator M (t u) := by
  have ha := mstar h _ (ma u)
  have hb := mstar h _ (mb u)
  rw [wa] at ha
  rw [wb] at hb
  calc
    _ = ∑ v, (indicator M (l u v) + indicator M (r u v)) := by
      simp_rw [used_ind h]
      simp
    _ = _ := by rw [sum_add_distrib]; linarith only [ha,hb]

lemma used_degree (h : Matching ends nodes M) (u : V) :
    (used M u).card = 0 ∨ (used M u).card = 2 := by
  have he := used_card h u
  by_cases ht : t u ∈ M
  · left; norm_num [indicator,ht] at he; exact card_eq_zero.mpr he
  · right; norm_num [indicator,ht] at he; exact_mod_cast he

lemma used_pack (h : Matching ends nodes M)
    (hlive : ∀ u v, v ∈ used M u → G.Adj u v ∧ u ∈ T) : Pack G T (used M) := by
  refine ⟨⟨used_sym h, fun u v hv => (hlive u v hv).1, fun u v hv => (hlive u v hv).2,
    fun u => ?_⟩,fun u => ?_⟩
  · rcases used_degree h u with he|he <;> rw [he] <;> decide
  · rcases used_degree h u with he|he <;> omega

end CycHit

open Finset SimpleGraph BJJH1
open scoped Classical
namespace CycHit
variable {V : Type}
variable {G : SimpleGraph V} {T : Finset V} {A : Family V}

def hit (A : Family V) (S : Finset V) : Finset V := S.filter (fun u => (A u).card ≠ 0)
lemma hit_iff (A : Family V) (S : Finset V) (u : V) :
    u ∈ hit A S ↔ u ∈ S ∧ (A u).card ≠ 0 := mem_filter

variable [LinearOrder V]
def twins (S : Finset V) : Finset (Label V) := S.image t

lemma twins_weight (S : Finset V) (x : Label V → ℝ) :
    weight (twins S) x = ∑ u ∈ S, x (t u) := by
  apply sum_image
  intro u _ v _ h
  exact Sum.inl.inj h

lemma pack_cost (h : Pack G T A) (S : Finset V) :
    weight (twins S) (flow A) = (S.card:ℝ) - ((hit A S).card:ℝ) := by
  rw [twins_weight]
  calc
    _ = ∑ u ∈ S, ((1:ℝ) - if (A u).card ≠ 0 then 1 else 0) := by
      apply sum_congr rfl
      intro u _
      rcases h.deg u with e|e <;> norm_num [t,flow,e]
    _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_boole]; rfl

variable [Fintype V]

lemma matching_cost {M : Finset (Label V)} (h : Matching ends nodes M) (S : Finset V) :
    weight (twins S) (flow (used M)) = ((M ∩ twins S).card:ℝ) := by
  rw [← weight_indicator,twins_weight,twins_weight]
  apply sum_congr rfl
  intro u _
  change 1 - ((used M u).card:ℝ) / 2 = indicator M (t u)
  rw [used_card h]
  ring

variable {I : Type} [Fintype I]
noncomputable def avg (B : I → Family V) (e : Label V) : ℝ :=
  (∑ i, flow (B i) e) / Fintype.card I

omit [Fintype V] in
lemma avg_weight (B : I → Family V) (C : Finset (Label V)) :
    weight C (avg B) = (∑ i, weight C (flow (B i))) / Fintype.card I := by
  simp only [weight, avg, ← sum_div]
  rw [sum_comm]

lemma avg_feasible [Nonempty I] (B : I → Family V) (h : ∀ i, EvenSub G T (B i))
    (hn : ∀ u, 0 ≤ ∑ i, flow (B i) (t u)) :
    Feasible ends nodes (avg B) := by
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun e => ?_, fun e he => ?_, fun w hw => ?_, fun U hU ho => ?_⟩
  · refine div_nonneg ?_ hi.le
    rcases e with u | ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩
    · exact hn u
    all_goals
      apply sum_nonneg
      intro i _
      simp only [flow]
      split <;> norm_num
  · unfold avg
    rw [sum_eq_zero (fun i _ => flow_valid (h i) e he), zero_div]
  · rw [avg_weight, div_eq_iff hi.ne']
    simp_rw [fun i => flow_star (h i) w hw]
    simp
  · rw [avg_weight, le_div_iff₀ hi]
    calc
      _ = ∑ _i : I, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum (fun i _ => flow_cut (h i) U hU ho)

lemma round_pack [Nonempty I] (B : I → Family V) (h : ∀ i, EvenSub G T (B i))
    (hn : ∀ u, 0 ≤ ∑ i, flow (B i) (t u)) (S : Finset V) :
    ∃ D, Pack G T D ∧ weight (twins S) (flow D) ≤ weight (twins S) (avg B) := by
  obtain ⟨M,hM,hle,hs⟩ := choose_matching_of_convex_combination ends nodes (avg B) (twins S)
    (fractional_matching ends nodes (avg B) (avg_feasible B h hn))
  refine ⟨used M, used_pack hM ?_, (matching_cost hM S).le.trans hle⟩
  intro u v hv
  by_contra hno
  have hmiss (i : I) : v ∉ B i u := fun hi => hno ⟨(h i).sub u v hi,(h i).live u v hi⟩
  rcases (used_iff _ _ _).mp hv with hl | hr
  · apply hs _ hl
    simp [avg,l,flow,hmiss]
  · apply hs _ hr
    simp [avg,r,flow,hmiss]

end CycHit

open Finset SimpleGraph BJJH1
open scoped Classical
namespace CycHit

variable {V : Type} [LinearOrder V]
variable {G : SimpleGraph V} {S T : Finset V} {A C : Family V}

def delta (A C : Family V) (u : V) : Finset V :=
  (A u \ C u) ∪ (C u \ A u)

lemma delta_card (A C : Family V) (u : V) :
    (delta A C u).card + 2 * (A u ∩ C u).card = (A u).card + (C u).card := by
  have hd : Disjoint (A u \ C u) (C u \ A u) := by
    refine disjoint_left.mpr ?_
    intro v h1 h2
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  have h1 := card_sdiff_add_card_inter (A u) (C u)
  have h2 := card_sdiff_add_card_inter (C u) (A u)
  rw [inter_comm] at h2
  rw [delta,card_union_of_disjoint hd]
  omega

lemma delta_even (ha : Pack G T A) (hc : Pack G T C) :
    EvenSub G T (delta A C) := by
  refine ⟨fun u v => ?_, fun u v hv => ?_, fun u v hv => ?_, fun u => ?_⟩
  · simp only [delta,mem_union,mem_sdiff,ha.1.sym u v,hc.1.sym u v]
  · rcases mem_union.mp hv with hv|hv
    · exact ha.1.sub u v (mem_sdiff.mp hv).1
    · exact hc.1.sub u v (mem_sdiff.mp hv).1
  · rcases mem_union.mp hv with hv|hv
    · exact ha.1.live u v (mem_sdiff.mp hv).1
    · exact hc.1.live u v (mem_sdiff.mp hv).1
  · have h := delta_card A C u
    obtain ⟨i,hi⟩ := ha.1.even u
    obtain ⟨j,hj⟩ := hc.1.even u
    rw [Nat.even_iff]
    omega

lemma delta_gain
    (hfree : ∀ u ∈ hit A S, C u = ∅) (hex : ∃ u ∈ S, (C u).card = 2) :
    weight (twins S) (flow (delta A C)) < weight (twins S) (flow A) := by
  have hsum (u : V) (hu : u ∈ S) :
      (delta A C u).card = (A u).card + (C u).card := by
    by_cases hx : (A u).card = 0
    · simp [delta,card_eq_zero.mp hx]
    · simp [delta,hfree u ((hit_iff _ _ _).mpr ⟨hu,hx⟩)]
  rw [twins_weight,twins_weight]
  apply sum_lt_sum
  · intro u hu
    simp only [flow,t,hsum u hu,Nat.cast_add]
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · obtain ⟨u,hu,he⟩ := hex
    refine ⟨u,hu,?_⟩
    simp only [flow,t,hsum u hu,he,Nat.cast_add]
    norm_num
    linarith

variable [Fintype V]

def Best (G : SimpleGraph V) (T S : Finset V) (A : Family V) : Prop :=
  Pack G T A ∧ ∀ C, Pack G T C → (hit C S).card ≤ (hit A S).card

/-- If there is an optimum omitting each particular vertex, the covered
vertices of S in any one optimum meet every other packing through S. -/
lemma no_improvement (ha : Best G T S A)
    (avoid : ∀ v, ∃ B, Best G T S B ∧ B v = ∅)
    (hc : Pack G T C) (hfree : ∀ u ∈ hit A S, C u = ∅)
    (hex : ∃ u ∈ S, (C u).card = 2) : False := by
  choose B hB hb using avoid
  let D : Option V → Family V := fun i => Option.elim i (delta A C) B
  have hD : ∀ i, EvenSub G T (D i) := by
    rintro (_|i)
    · exact delta_even ha.1 hc
    · exact (hB i).1.1
  have hn (u : V) : 0 ≤ ∑ i, flow (D i) (t u) := by
    rw [Fintype.sum_option]
    change 0 ≤ flow (delta A C) (t u) + ∑ i, flow (B i) (t u)
    have hbound : (delta A C u).card ≤ 4 := by
      have := delta_card A C u
      have h1 := ha.1.2 u
      have h2 := hc.2 u
      omega
    have hlow : -1 ≤ flow (delta A C) (t u) := by
      simp only [t,flow]
      linarith [(show ((delta A C u).card:ℝ) ≤ 4 by exact_mod_cast hbound)]
    have hnn (i : V) (_ : i ∈ univ) : 0 ≤ flow (B i) (t u) := by
      rcases (hB i).1.deg u with hi|hi <;> norm_num [t,flow,hi]
    have hu := single_le_sum hnn (mem_univ u)
    rw [show flow (B u) (t u) = 1 by simp [t,flow,hb]] at hu
    linarith
  obtain ⟨E,hE,hle⟩ := round_pack D hD hn S
  have hlt : weight (twins S) (avg D) < weight (twins S) (flow A) := by
    rw [avg_weight,div_lt_iff₀ (by positivity : (0:ℝ) < Fintype.card (Option V)),
      Fintype.sum_option,Fintype.card_option]
    change weight (twins S) (flow (delta A C)) + ∑ i, weight (twins S) (flow (B i)) < _
    have he (i : V) : weight (twins S) (flow (B i)) = weight (twins S) (flow A) := by
      rw [pack_cost (hB i).1,pack_cost ha.1,
        le_antisymm (ha.2 _ (hB i).1) ((hB i).2 _ ha.1)]
    simp only [he,sum_const,card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    linarith only [delta_gain hfree hex]
  have he := hle.trans_lt hlt
  rw [pack_cost hE,pack_cost ha.1] at he
  have hn' : ((hit E S).card:ℝ) ≤ ((hit A S).card:ℝ) := by exact_mod_cast ha.2 E hE
  linarith only [he,hn']

end CycHit

open Finset SimpleGraph
open scoped Classical
namespace CycHit

variable {V : Type} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} {S T : Finset V} {A : Family V}

lemma exists_best (G : SimpleGraph V) (T S : Finset V) : ∃ A, Best G T S A := by
  let F : Finset (Family V) := univ.filter (Pack G T)
  have hf (B : Family V) : B ∈ F ↔ Pack G T B := by simp [F]
  have hempty : Pack G T (fun _ => ∅) := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> simp
  obtain ⟨A,ha,hm⟩ := exists_max_image F (fun B => (hit B S).card)
    ⟨_, (hf _).mpr hempty⟩
  exact ⟨A,(hf _).mp ha, fun B hb => hm B ((hf _).mpr hb)⟩

omit [Fintype V] [LinearOrder V] in
lemma pack_mono {T' : Finset V} (h : Pack G T A) (hs : T ⊆ T') :
    Pack G T' A :=
  ⟨⟨h.1.sym,h.1.sub,fun u v hv => hs (h.1.live u v hv),h.1.even⟩,h.2⟩

omit [Fintype V] [LinearOrder V] in
lemma pack_empty (h : Pack G T A) {v : V} (hv : v ∉ T) : A v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  exact fun u hu => hv (h.1.live v u hu)

/-- The packing bound holds already for a set hitting every nonempty
packing meeting S within the permitted vertex set T. -/
lemma cover (G : SimpleGraph V) (S T : Finset V) :
    ∀ A, Best G T S A →
    ∃ X : Finset V, X.card ≤ (hit A S).card ∧
      ∀ C, Pack G T C → (∃ u ∈ S, (C u).card = 2) → ∃ u ∈ X, C u ≠ ∅ := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro A ha
    by_cases h : ∀ v, ∃ B, Best G T S B ∧ B v = ∅
    · refine ⟨hit A S,le_rfl,?_⟩
      intro C hc hex
      by_contra hn
      push Not at hn
      exact no_improvement ha h hc hn hex
    obtain ⟨v,hv⟩ := not_forall.mp h
    have hvt : v ∈ T := by
      by_contra hnot
      exact hv ⟨A,ha,pack_empty ha.1 hnot⟩
    obtain ⟨B,hb⟩ := exists_best G (T.erase v) S
    have hb' := pack_mono hb.1 (erase_subset _ _)
    have hlt : (hit B S).card < (hit A S).card := by
      refine lt_of_le_of_ne (ha.2 _ hb') ?_
      intro heq
      have hopt : Best G T S B := ⟨hb',fun C hc => (ha.2 C hc).trans heq.ge⟩
      exact hv ⟨B,hopt,pack_empty hb.1 (notMem_erase _ _)⟩
    obtain ⟨X,hx,hcover⟩ := ih (T.erase v) (erase_ssubset hvt) B hb
    refine ⟨insert v X, (card_insert_le _ _).trans (by omega),?_⟩
    intro C hc hex
    by_cases hcv : C v = ∅
    · have hpack : Pack G (T.erase v) C := by
        refine ⟨⟨hc.1.sym,hc.1.sub,?_,hc.1.even⟩,hc.2⟩
        intro u w hw
        refine mem_erase.mpr ⟨?_,hc.1.live u w hw⟩
        intro heq
        subst u
        simp [hcv] at hw
      obtain ⟨u,hu,hne⟩ := hcover C hpack hex
      exact ⟨u,mem_insert_of_mem hu,hne⟩
    · exact ⟨v,mem_insert_self _ _,hcv⟩

end CycHit

open Finset SimpleGraph
open scoped Classical
namespace CycHit

variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma from_cycle {w : V} (q : G.Walk w w) (hq : q.IsCycle) :
    ∃ C, Pack G univ C ∧ (∀ u ∈ q.support, (C u).card = 2) ∧
      ∀ u, C u ≠ ∅ → u ∈ q.support := by
  let C : Family V := fun u => (q.toSubgraph.neighborSet u).toFinset
  have hm (u v : V) : v ∈ C u ↔ q.toSubgraph.Adj u v := by
    exact Set.mem_toFinset.trans (q.toSubgraph.mem_neighborSet _ _)
  have hd (u : V) (hu : u ∈ q.support) : (C u).card = 2 := by
    rw [← Set.ncard_coe_finset, show (↑(C u) : Set V) = q.toSubgraph.neighborSet u from
      Set.coe_toFinset _]
    exact hq.ncard_neighborSet_toSubgraph_eq_two hu
  have hv (u : V) (hu : C u ≠ ∅) : u ∈ q.support := by
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hu
    exact q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert ((hm u v).mp hv))
  have hc (u : V) : (C u).card = 0 ∨ (C u).card = 2 := by
    by_cases hu : C u = ∅
    · exact Or.inl (card_eq_zero.mpr hu)
    · exact Or.inr (hd u (hv u hu))
  refine ⟨C,⟨⟨?_,?_,fun u _ _ => mem_univ u,?_⟩,?_⟩,hd,hv⟩
  · intro u v
    rw [hm,hm]
    exact ⟨fun h => h.symm,fun h => h.symm⟩
  · exact fun u v h => q.toSubgraph.adj_sub ((hm u v).mp h)
  · intro u
    rcases hc u with he|he <;> rw [he] <;> decide
  · intro u
    rcases hc u with he|he <;> omega

end CycHit

open CycHit

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_06557.main := by
  intro V hfin G S
  let _ := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨A,ha⟩ := exists_best G univ S.toFinset
  obtain ⟨X,hx,hcover⟩ := cover G S.toFinset univ A ha
  let H : G.Subgraph := {
    verts := {u | (A u).card ≠ 0}
    Adj := fun u v => v ∈ A u
    adj_sub := fun {u v} h => ha.1.1.sub u v h
    edge_vert := fun {u v} h => (card_pos.mpr ⟨v,h⟩).ne'
    symm := ⟨fun u v h => (ha.1.1.sym u v).mp h⟩ }
  refine ⟨H,(X : Set V),?_,?_,?_⟩
  · intro u hu
    have he : H.neighborSet u = (A u : Set V) := rfl
    rw [he,Set.ncard_coe_finset]
    exact (ha.1.deg u).resolve_left hu
  · have he : S ∩ H.verts = (hit A S.toFinset : Set V) := by
      ext u
      change (u ∈ S ∧ (A u).card ≠ 0) ↔ u ∈ hit A S.toFinset
      rw [hit_iff,Set.mem_toFinset]
    rw [he,Set.ncard_coe_finset,Set.ncard_coe_finset]
    exact hx
  · intro w q hq hs
    obtain ⟨s,hs,hsq⟩ := hs
    obtain ⟨C,hc,hd,hv⟩ := from_cycle q hq
    obtain ⟨u,hu,hne⟩ := hcover C hc ⟨s,Set.mem_toFinset.mpr hs,hd s hsq⟩
    exact ⟨u,hu,hv u hne⟩
