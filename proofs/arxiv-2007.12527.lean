import OMAStatements.S_arxiv_2007_12527

/-!
# An ordered ample completion for complexes of oriented matroids

Source problem: Chepoi, Knauer and Philibert, arXiv:2007.12527, Conjecture 1.
Credit: @asieke.

We construct a completion preserving the whole family of shattered sets.
A trace on a nonempty set C is called stalled below if every sign vector of
the complex that agrees with the trace wherever nonzero on C vanishes on C.
Keep precisely the total sign patterns satisfying the following condition.
For every stalled restriction there must be a vector zero on the restriction,
and its least coordinate must be positive in the total pattern.

A minimal missing restriction is stalled, by composition. If the completion
shattered its support, face symmetry would make the opposite restriction
stalled too, requiring opposite signs to be positive at the same place.
For the converse, on any shattered set D use strong elimination to obtain
a zero vector on D and negative unit vectors on D. Use the former to fix
the first batch of signs outside D. At the remaining coordinates take the
first nonzero prescription in increasing order of indices, with the negative
unit vector at each index of D and a positive default at each outside index.
This gives a full cube on D. Indeed, if a stalled restriction starts with
a negative sign, some negative unit vector acts by that index. The first one
acting on the restriction agrees everywhere it acts, which is impossible.
-/

namespace OrderedCompletion

open OMA.S_arxiv_2007_12527

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → SignType

def signs (T : Finset (Fin n)) : Vec n :=
  fun i => if i ∈ T then 1 else -1

theorem signs_ne (T : Finset (Fin n)) (i : Fin n) : signs T i ≠ 0 := by
  unfold signs
  split <;> decide

theorem signs_flip (T : Finset (Fin n)) (i : Fin n) :
    signs Tᶜ i = -signs T i := by
  by_cases hi : i ∈ T <;> simp [signs, hi]

theorem signs_iff {S T : Finset (Fin n)} {i : Fin n} :
    signs S i = signs T i ↔ (i ∈ S ↔ i ∈ T) := by
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [signs, hs, ht]

theorem mem_topes {L : Set (Vec n)} {T : Finset (Fin n)} :
    T ∈ topes L ↔ signs T ∈ L := by
  unfold signs
  simp [topes]

variable {L : Set (Vec n)} {C D T : Finset (Fin n)}

theorem composition (h : IsCOM L) {V W : Vec n} (hv : V ∈ L) (hw : W ∈ L) :
    comp V W ∈ L := by
  have hx := h.2.1 V hv _ (h.2.1 V hv W hw)
  convert hx using 1
  funext i
  by_cases hi : V i = 0 <;> simp [comp, hi]

def Stalled (L : Set (Vec n)) (C T : Finset (Fin n)) : Prop :=
  ∀ V ∈ L, (∀ i ∈ C, V i ≠ 0 → V i = signs T i) → ∀ i ∈ C, V i = 0

def Allowed (L : Set (Vec n)) (T : Finset (Fin n)) : Prop :=
  ∀ C : Finset (Fin n), ∀ hc : C.Nonempty, Stalled L C T →
    (∃ V ∈ L, ∀ i ∈ C, V i = 0) ∧ C.min' hc ∈ T

open Classical in
noncomputable def completion (L : Set (Vec n)) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (Allowed L)

theorem mem_completion : T ∈ completion L ↔ Allowed L T := by
  simp [completion]

theorem contains_topes (L : Set (Vec n)) : topes L ⊆ completion L := by
  intro T ht
  apply mem_completion.mpr
  intro C hc hb
  obtain ⟨i, hi⟩ := hc
  exact (signs_ne T i (hb _ (mem_topes.mp ht) (fun _ _ _ => rfl) i hi)).elim

theorem trace {A : Finset (Finset (Fin n))} (hs : A.Shatters C) (T : Finset (Fin n)) :
    ∃ U ∈ A, ∀ i ∈ C, signs U i = signs T i := by
  obtain ⟨U, hu, he⟩ := hs (show C ∩ T ⊆ C from Finset.inter_subset_left)
  refine ⟨U, hu, fun i hi => signs_iff.mpr ?_⟩
  have hi' : i ∈ C ∩ U ↔ i ∈ C ∩ T := by rw [he]
  simpa [hi] using hi'

theorem stalled_trace (hs : (completion L).Shatters C) (hc : C.Nonempty)
    (hb : Stalled L C T) :
    (∃ V ∈ L, ∀ i ∈ C, V i = 0) ∧ C.min' hc ∈ T := by
  obtain ⟨U, hu, he⟩ := trace hs T
  have hu' : Stalled L C U := by
    intro V hv hp
    exact hb V hv fun i hi hn => (hp i hi hn).trans (he i hi)
  obtain ⟨hv, hm⟩ := mem_completion.mp hu C hc hu'
  exact ⟨hv, (signs_iff.mp (he _ (C.min'_mem hc))).mp hm⟩

theorem no_stall (h : IsCOM L) (hs : (completion L).Shatters C)
    (hc : C.Nonempty) (T : Finset (Fin n)) : ¬ Stalled L C T := by
  intro hb
  obtain ⟨⟨V, hv, hz⟩, hm⟩ := stalled_trace hs hc hb
  have hop : Stalled L C Tᶜ := by
    intro W hw ha
    have hf : ∀ i ∈ C, comp V (-W) i = -W i := by
      intro i hi
      simp [comp, hz i hi]
    have hk : ∀ i ∈ C, comp V (-W) i = 0 := by
      apply hb _ (h.2.1 _ hv _ hw)
      intro i hi hn
      have hn' : W i ≠ 0 := by
        intro he
        exact hn (by rw [hf i hi, he, neg_zero])
      rw [hf i hi, ha i hi hn', signs_flip, neg_neg]
    intro i hi
    have hn : -W i = 0 := (hf i hi).symm.trans (hk i hi)
    simpa only [neg_neg, neg_zero] using congrArg Neg.neg hn
  exact Finset.mem_compl.mp (stalled_trace hs hc hop).2 hm

/-- Turn every trace shattered by the completion back into a trace of the complex. -/
theorem realizes (h : IsCOM L) (hs : (completion L).Shatters C) (T : Finset (Fin n)) :
    ∃ V ∈ L, ∀ i ∈ C, V i = signs T i := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hc : C.Nonempty
    · have hb := no_stall h hs hc T
      unfold Stalled at hb
      push Not at hb
      obtain ⟨V, hv, ha, i, hi, hn⟩ := hb
      obtain ⟨W, hw, he⟩ := ih (C.erase i) (Finset.erase_ssubset hi)
        (hs.mono_right (Finset.erase_subset i C))
      refine ⟨comp V W, composition h hv hw, fun j hj => ?_⟩
      by_cases hz : V j = 0
      · have hji : j ≠ i := by rintro rfl; exact hn hz
        simpa [comp, hz] using he j (Finset.mem_erase.mpr ⟨hji, hj⟩)
      · simpa [comp, hz] using ha j hj hz
    · obtain ⟨V, hv⟩ := h.1
      exact ⟨V, hv, fun i hi => (hc ⟨i, hi⟩).elim⟩

theorem preserved (h : IsCOM L) (ht : (topes L).Nonempty)
    (hs : (completion L).Shatters C) : (topes L).Shatters C := by
  obtain ⟨U, hu⟩ := ht
  intro T ht'
  obtain ⟨V, hv, he⟩ := realizes h hs T
  let W := comp V (signs U)
  have hw : W ∈ L := composition h hv (mem_topes.mp hu)
  let S := Finset.univ.filter fun i => W i = 1
  have hw' : signs S = W := by
    funext i
    have hn : W i ≠ 0 := by
      by_cases hz : V i = 0
      · simpa [W, comp, hz] using signs_ne U i
      · simp [W, comp, hz]
    simp only [signs, S, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize W i = w at *
    cases w <;> first | rfl | contradiction
  refine ⟨S, mem_topes.mpr (hw'.symm ▸ hw), ?_⟩
  ext i
  by_cases hi : i ∈ C
  · have he' : signs S i = signs T i := by
      rw [hw']
      simp [W, comp, he i hi, signs_ne]
    simp [hi, signs_iff.mp he']
  · have hn : i ∉ T := fun hi' => hi (ht' hi')
    simp [hi, hn]

end OrderedCompletion

/-! ## Realizing partial sign vectors -/

namespace OrderedCompletion

open OMA.S_arxiv_2007_12527

variable {n : ℕ} {L : Set (Vec n)} {D : Finset (Fin n)}

theorem equal_not_sep {V W : Vec n} {i : Fin n} (he : V i = W i) :
    ¬ Sep V W i := by
  intro h
  have h' : V i = -V i := he.trans h.2
  have hne := h.1
  generalize V i = v at h' hne
  cases v <;> contradiction

/-- A shattered set admits arbitrary signs and zeros on its coordinates. -/
theorem erase_signs (h : IsCOM L) (hs : (topes L).Shatters D)
    (Z : Finset (Fin n)) (hz : Z ⊆ D) (T : Finset (Fin n)) :
    ∃ V ∈ L, ∀ i ∈ D, V i = if i ∈ Z then 0 else signs T i := by
  induction Z using Finset.induction_on generalizing T with
  | empty =>
    obtain ⟨U, hu, he⟩ := trace hs T
    exact ⟨signs U, mem_topes.mp hu, fun i hi => by simpa using he i hi⟩
  | @insert i Z hi ih =>
    have hid := hz (Finset.mem_insert_self i Z)
    have hzd : Z ⊆ D := fun _ hj => hz (Finset.mem_insert_of_mem hj)
    obtain ⟨V, hv, he⟩ := ih hzd (insert i T)
    obtain ⟨W, hw, hf⟩ := ih hzd (T.erase i)
    have hp : V i = 1 := by simp [he i hid, hi, signs]
    have hn : W i = -1 := by simp [hf i hid, hi, signs]
    have hsep : Sep V W i := by
      rw [OMA.S_arxiv_2007_12527.Sep, hp, hn]
      exact ⟨by decide, rfl⟩
    obtain ⟨X, hx, hxi, hrest⟩ := h.2.2 V hv W hw i hsep
    refine ⟨X, hx, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst j
      simp [hxi]
    · have hsame : V j = W j := by
        rw [he j hj, hf j hj]
        simp [signs, hji]
      rw [hrest j (equal_not_sep hsame)]
      simp [comp, ← hsame, he j hj, signs, hji]

theorem units (h : IsCOM L) (hs : (topes L).Shatters D) :
    ∃ X ∈ L, (∀ i ∈ D, X i = 0) ∧
      ∃ E : Fin n → Vec n, (∀ j, E j ∈ L) ∧
        ∀ j, ∀ i ∈ D, E j i = if i = j then -1 else 0 := by
  obtain ⟨X, hx, hz⟩ := erase_signs h hs D (Finset.Subset.refl D) ∅
  refine ⟨X, hx, fun i hi => by simpa [hi] using hz i hi, ?_⟩
  have u := fun j => erase_signs h hs (D.erase j) (Finset.erase_subset _ _) ∅
  choose E he hu using u
  refine ⟨E, he, fun j i hi => ?_⟩
  rw [hu j i hi]
  by_cases eq : i = j <;> simp [hi, eq, signs]

end OrderedCompletion

/-! ## A common base for all vertices of the cube -/

namespace OrderedCompletion

open OMA.S_arxiv_2007_12527

variable {n : ℕ} {L : Set (Vec n)} {C D Z : Finset (Fin n)}
  {X : Vec n} {E : Fin n → Vec n}

/-- Outside the free set, a negative sign can be prescribed only by the
first vector that acts, and it must act before the positive default. -/
def FirstNeg (D : Finset (Fin n)) (E : Fin n → Vec n) (i : Fin n) : Prop :=
  ∃ j ∈ D, j ≤ i ∧ E j i = -1 ∧ ∀ k ∈ D, k < j → E k i = 0

open Classical in
noncomputable def base (D : Finset (Fin n)) (X : Vec n) (E : Fin n → Vec n) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => i ∉ D ∧ X i ≠ -1 ∧ (X i = 0 → ¬ FirstNeg D E i)

theorem outside {i : Fin n} (hz : Z ⊆ D) (hi : i ∉ D) :
    i ∈ Z ∪ base D X E ↔ X i ≠ -1 ∧ (X i = 0 → ¬ FirstNeg D E i) := by
  have hn : i ∉ Z := fun h => hi (hz h)
  simp [base, hi, hn]

theorem agree {T : Finset (Fin n)} {i : Fin n} {x : SignType}
    (hx : x ≠ 0) (ht : i ∈ T ↔ x ≠ -1) : x = signs T i := by
  simp only [signs, ht]
  cases x <;> first | rfl | contradiction

theorem first_sign {i j : Fin n} (hj : j ∈ D) (hl : j ≤ i)
    (hn : E j i ≠ 0) (hf : ∀ k ∈ D, k < j → E k i = 0) :
    FirstNeg D E i ↔ E j i = -1 := by
  constructor
  · rintro ⟨k, hk, _, he, hk'⟩
    rcases lt_trichotomy k j with h | h | h
    · rw [hf k hk h] at he
      contradiction
    · exact h ▸ he
    · exact (hn (hk' j hj h)).elim
  · exact fun he => ⟨j, hj, hl, he, hf⟩

theorem stalled_vanishes (hx : X ∈ L) (hd : ∀ i ∈ D, X i = 0)
    (hz : Z ⊆ D) (hb : Stalled L C (Z ∪ base D X E)) :
    ∀ i ∈ C, X i = 0 := by
  apply hb X hx
  intro i _ hn
  have hi : i ∉ D := fun h => hn (hd i h)
  apply agree hn
  rw [outside hz hi]
  simp [hn]

/-- If a stalled restriction had a negative sign at its first coordinate,
some unit vector with index at most this coordinate would act on it. -/
theorem active (hu : ∀ j, ∀ i ∈ D, E j i = if i = j then -1 else 0)
    (hz : Z ⊆ D) (hc : C.Nonempty) (hv : ∀ i ∈ C, X i = 0)
    (hm : C.min' hc ∉ Z ∪ base D X E) :
    ∃ j ∈ D, j ≤ C.min' hc ∧ ∃ i ∈ C, E j i ≠ 0 := by
  let a := C.min' hc
  have ha : a ∈ C := C.min'_mem hc
  by_cases hd : a ∈ D
  · refine ⟨a, hd, le_rfl, a, ha, ?_⟩
    simp [hu a a hd]
  · have hn : FirstNeg D E a := by
      by_contra he
      apply hm
      rw [outside hz hd]
      exact ⟨by rw [hv a ha]; decide, fun _ => he⟩
    obtain ⟨j, hj, hle, he, _⟩ := hn
    exact ⟨j, hj, hle, a, ha, by rw [he]; decide⟩

theorem allowed_vertex (hx : X ∈ L) (hd : ∀ i ∈ D, X i = 0)
    (he : ∀ j, E j ∈ L) (hu : ∀ j, ∀ i ∈ D, E j i = if i = j then -1 else 0)
    (hz : Z ⊆ D) : Allowed L (Z ∪ base D X E) := by
  classical
  intro C hc hb
  have hv := stalled_vanishes hx hd hz hb
  refine ⟨⟨X, hx, hv⟩, ?_⟩
  by_contra hm
  obtain ⟨k, hk, hle, hp⟩ := active hu hz hc hv hm
  let A := D.filter fun j => ∃ i ∈ C, E j i ≠ 0
  have hk' : k ∈ A := Finset.mem_filter.mpr ⟨hk, hp⟩
  have ha : A.Nonempty := ⟨k, hk'⟩
  let j := A.min' ha
  obtain ⟨hj, v, hv', hn⟩ := Finset.mem_filter.mp (A.min'_mem ha)
  have hja : j ≤ C.min' hc := (A.min'_le k hk').trans hle
  apply hn
  apply hb _ (he j) _ v hv'
  intro i hi hni
  have hji : j ≤ i := hja.trans (C.min'_le i hi)
  by_cases hid : i ∈ D
  · have hij : i = j := by
      by_contra hne
      exact hni (by simp [hu j i hid, hne])
    have hi' : i = C.min' hc := le_antisymm (hij.le.trans hja) (C.min'_le i hi)
    have hi'' : i ∉ Z ∪ base D X E := hi'.symm ▸ hm
    simp [hu j i hid, if_pos hij, signs, hi'']
  · have hf : ∀ t ∈ D, t < j → E t i = 0 := by
      intro t ht hlt
      by_contra hnt
      have ht' : t ∈ A := Finset.mem_filter.mpr ⟨ht, i, hi, hnt⟩
      exact (not_lt_of_ge (A.min'_le t ht')) hlt
    apply agree hni
    rw [outside hz hid, first_sign hj hji hni hf, hv i hi]
    simp [j]

theorem cube (h : IsCOM L) (hs : (topes L).Shatters D) :
    StronglyShatters (completion L) D := by
  obtain ⟨X, hx, hd, E, he, hu⟩ := units h hs
  refine ⟨base D X E, Finset.disjoint_left.mpr ?_, fun _ hz =>
    mem_completion.mpr (allowed_vertex hx hd he hu hz)⟩
  intro i hi hi'
  classical
  exact (Finset.mem_filter.mp hi').2.1 hi

end OrderedCompletion

/-! ## Ample completion -/

open OrderedCompletion OMA.S_arxiv_2007_12527

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_12527.main := by
  intro n L h
  by_cases ht : (topes L).Nonempty
  · refine ⟨completion L, fun _ hs => cube h (preserved h ht hs), contains_topes L, ?_⟩
    apply Finset.sup_le
    intro D hd
    exact (preserved h ht (Finset.mem_shatterer.mp hd)).card_le_vcDim
  · exact ⟨topes L, fun _ hs => (ht hs.nonempty).elim, Finset.Subset.refl _, le_rfl⟩
