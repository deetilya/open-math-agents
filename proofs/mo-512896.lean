/-
SPDX-License-Identifier: Apache-2.0
Formal statement by AkiRA-COM-FP (upstream commit 075e3e47aa4bab70a6e49cf9746a8e58b1ad0318).
Proof from @asieke (PR #262137, commit fec272b58e6678b0215ffd03fb40bca3ddf3de70).
Source: https://github.com/lefttosolve2/open-math-agents/blob/fec272b58e6678b0215ffd03fb40bca3ddf3de70/proofs/mo-512896.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_512896

/-!
# Compact subsets closed under pairs of intersections

A point is a long word with a natural number rank. A stem fixes the word on
an initial segment, and the corresponding cylinder is called a cone. Closed
sets in a subbase impose three types of limit conditions in addition to these
cones. The conditions for bounded ranks select a unique limit. For ranks
escaping to infinity, the key is that any two compact sets containing the
same sequence must meet in a suitable cone, though no particular point has
to belong to every compact set containing that sequence.

The combinatorial input is isolated in Branches.Tree. The proof of the
topological assertion using that input ends at Branches.counterexample.
-/
open Set Filter
noncomputable section
namespace Branches
abbrev Symbol := ℕ × Set ℕ
abbrev Label (J : Type) := J → Symbol
abbrev Pt (J : Type) := Label J × ℕ

structure Stem (J : Type) [LinearOrder J] where
  dom : Set J
  low : IsLowerSet dom
  val : Label J
  zero : ∀ j ∉ dom, val j = (0,∅)

variable {J : Type} [LinearOrder J]
def cone (s : Stem J) : Set (Pt J) := {x | ∀ j ∈ s.dom, x.1 j = s.val j}

def arm (s : Stem J) (j : J) (k : ℕ) : Set (Pt J) :=
  {x | x ∈ cone s ∧ (x.1 j).1 = k}

/-- A splitting tree is available above each bounded stem. -/
structure Tree (J : Type) [LinearOrder J] where
  active : Set (Set ℕ)
  start : ∃ t ∈ active, t.Infinite
  node : Stem J → Set ℕ → Stem J
  ext : ∀ s t, t ∈ active → cone (node s t) ⊆ cone s
  compat : ∀ s t u, t ∈ active → u ∈ active → (t ∩ u).Infinite →
    (cone (node s t) ∩ cone (node s u)).Nonempty
  split : ∀ s : Stem J, s.dom ≠ univ → ∀ (e : Set ℕ), e.Infinite → ∀ k : ℕ,
    ∃ (b : Stem J) (j : J) (t : ℕ → Set ℕ),
      b.dom = Iio j ∧
      (∀ i, t i ∈ active ∧ (t i ∩ e).Infinite ∧
        cone (node s (t i)) ⊆ arm b j k) ∧
      (∀ i l : ℕ, ∀ x ∈ cone (node s (t i)), ∀ y ∈ cone (node s (t l)),
        x.1 j = y.1 j → i = l)

open Classical in
def cut (b : Label J) (d : Set J) (h : IsLowerSet d) : Stem J where
  dom := d
  low := h
  val j := if j ∈ d then b j else (0, ∅)
  zero _ hj := if_neg hj

lemma cut_mem {b : Label J} {d : Set J} {h : IsLowerSet d} {x : Pt J} :
    x ∈ cone (cut b d h) ↔ ∀ j ∈ d, x.1 j = b j := by
  change (∀ j, j ∈ d → x.1 j = (cut b d h).val j) ↔ _
  simp +contextual [cut]

lemma cut_eq (b : Label J) (d : Set J) (h : IsLowerSet d) {i : J} (hi : i ∈ d) :
    (cut b d h).val i = b i := by simp [cut, hi]

lemma stem_eq {s t : Stem J} (hd : s.dom = t.dom)
    (he : ∀ j ∈ s.dom, s.val j = t.val j) : s = t := by
  have hv : s.val = t.val := funext fun j => by
    by_cases hj : j ∈ s.dom
    · exact he _ hj
    · rw [s.zero _ hj, t.zero _ (hd ▸ hj)]
  cases s; cases t; congr

lemma cone_compat {s t : Stem J} (h : (cone s ∩ cone t).Nonempty) :
    ∀ j ∈ s.dom, j ∈ t.dom → s.val j = t.val j := by
  obtain ⟨x,hx,hy⟩ := h
  exact fun j hj hj' => (hx _ hj).symm.trans (hy _ hj')

/-- Pairwise compatible stems fit together on the union of their domains. -/
lemma bundle (S : Set (Stem J))
    (hS : ∀ s ∈ S, ∀ t ∈ S, (cone s ∩ cone t).Nonempty) :
    ∃ b : Stem J, (∀ s ∈ S, cone b ⊆ cone s) ∧
      ∀ i ∈ b.dom, ∃ s ∈ S, i ∈ s.dom := by
  classical
  let d := {i | ∃ s ∈ S, i ∈ s.dom}
  have hd : IsLowerSet d := by
    rintro i j hji ⟨s,hs,hi⟩
    exact ⟨s,hs,s.low hji hi⟩
  have good : ∀ i : J, ∃ z : Symbol, ∀ s ∈ S, i ∈ s.dom → z = s.val i := by
    intro i
    by_cases hi : i ∈ d
    · obtain ⟨s,hs,hsi⟩ := hi
      exact ⟨s.val i, fun t ht hti => cone_compat (hS s hs t ht) _ hsi hti⟩
    · exact ⟨(0,∅), fun s hs hsi => (hi ⟨s,hs,hsi⟩).elim⟩
  choose f hf using good
  refine ⟨cut f d hd, ?_, fun i hi => hi⟩
  intro s hs x hx j hj
  exact (cut_mem.mp hx _ ⟨s,hs,hj⟩).trans (hf _ _ hs hj)

lemma bundleU (u : Ultrafilter (Pt J)) :
    ∃ b : Stem J, (∀ s, cone s ∈ u → cone b ⊆ cone s) ∧
      (∀ i ∈ b.dom, {x : Pt J | ∀ j ≤ i, x.1 j = b.val j} ∈ u) ∧
      ∀ s, cone s ∈ u → s.dom ⊆ b.dom := by
  obtain ⟨b,hb,hu⟩ := bundle {s : Stem J | cone s ∈ u}
    (fun _ hs _ ht => Filter.nonempty_of_mem (inter_mem hs ht))
  have sub : ∀ s, cone s ∈ u → s.dom ⊆ b.dom := by
    intro s hs i hi
    by_contra h
    let f : Label J := fun j => if j = i then ((s.val i).1+1,∅) else b.val j
    have hf : (f,0) ∈ cone b := by
      intro j hj
      simp [f, show j ≠ i from fun e => h (e ▸ hj)]
    have he := congrArg Prod.fst (hb s hs hf i hi)
    simp [f] at he
  refine ⟨b,hb,?_,sub⟩
  intro i hi
  obtain ⟨s,hs,hsi⟩ := hu i hi
  apply Filter.mem_of_superset (show cone s ∈ u from hs)
  intro x hx j hj
  have hs' : (b.val,0) ∈ cone s := hb s hs (show (b.val,0) ∈ cone b from fun _ _ => rfl)
  exact (hx _ (s.low hj hsi)).trans (hs' _ (s.low hj hsi)).symm

def Free {α : Type} (u : Ultrafilter α) := ∀ z : Set α, z ∈ u → z.Infinite

lemma exclude {α : Type} {u : Ultrafilter α} (hu : Free u) {s : Set α} (hs : s.Finite) :
    sᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.mpr (fun h => hu _ h hs)

lemma mem_or {α : Type} {u : Ultrafilter α} {s t : Set α} (h : s ∪ t ∈ u) :
    s ∈ u ∨ t ∈ u := by
  by_cases hs : s ∈ u
  · exact .inl hs
  · exact .inr (Filter.mem_of_superset (inter_mem h
      (Ultrafilter.compl_mem_iff_notMem.mpr hs)) (fun _ hx => hx.1.resolve_left hx.2))

lemma free_map {α : Type} (f : ℕ → α)
    (hf : ∀ z, ∀ᶠ n in atTop, f n ≠ z) :
    Free ((Ultrafilter.of atTop).map f) := by
  intro s hs hfin
  obtain ⟨z,_,hz⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hs
  have hm : {a | a ≠ z} ∈ (Ultrafilter.of atTop).map f :=
    Ultrafilter.mem_map.mpr (Ultrafilter.of_le atTop (hf z))
  rw [hz] at hm
  exact hm rfl

lemma map_event {α : Type} (f : ℕ → α) {s : Set α}
    (h : ∀ᶠ n in atTop, f n ∈ s) :
    s ∈ (Ultrafilter.of atTop).map f :=
  Ultrafilter.mem_map.mpr (Ultrafilter.of_le atTop h)

lemma inj_event {α : Type} {f : ℕ → α} (hf : Function.Injective f) (z : α) :
    ∀ᶠ n in atTop, f n ≠ z := by
  by_cases h : ∃ i, f i = z
  · obtain ⟨i,rfl⟩ := h
    exact (eventually_gt_atTop i).mono fun _ hn e => hn.ne' (hf e)
  exact Eventually.of_forall (fun i hi => h ⟨i,hi⟩)

def front (b : Label J) (i : J) : Set (Pt J) :=
  {x | ∀ j ≤ i, x.1 j = b j}

def ray (b : Label J) (i : J) : Set (Pt J) :=
  {x | (∀ j < i, x.1 j = b j) ∧ x.1 i ≠ b i}

/-- The stem recording every initial segment fixed by an ultrafilter. -/
def Route (u : Ultrafilter (Pt J)) (b : Stem J) : Prop :=
  (∀ i ∈ b.dom, front b.val i ∈ u) ∧
  ∀ f i, front f i ∈ u → i ∈ b.dom

lemma route_exists (u : Ultrafilter (Pt J)) : ∃ b, Route u b := by
  obtain ⟨b,_,h,k⟩ := bundleU u
  refine ⟨b,h,fun f i hi => k (cut f (Iic i) (isLowerSet_Iic i)) ?_ (le_refl _)⟩
  exact Filter.mem_of_superset hi (fun _ hx => cut_mem.mpr hx)

lemma route_cone {u : Ultrafilter (Pt J)} {b s : Stem J} (hb : Route u b)
    (hs : cone s ∈ u) : cone b ⊆ cone s := by
  intro x hx i hi
  have h : front s.val i ∈ u :=
    Filter.mem_of_superset hs fun _ hz j hj => hz j (s.low hj hi)
  have hib := hb.2 _ _ h
  obtain ⟨y,hy,hy'⟩ := Filter.nonempty_of_mem (inter_mem (hb.1 _ hib) hs)
  exact (hx i hib).trans ((hy i le_rfl).symm.trans (hy' i hi))

def level (J : Type) (n : ℕ) := {x : Pt J | x.2 = n}

/-!
A fan branches at a single position j with a fixed color k, using any
given symbol there only finitely often. Its extra limit has rank max(n,k).
A rail branches at varying positions, with only finitely many points having
any particular first disagreement. It includes the default continuations of
initial segments as potential limits, all at the original rank.

A data set has distinct ranks and agrees eventually with each shorter
segment of the stem, yet never extends the full stem. For each active set
of ranks, attach an entire cone to that part of the data set.
-/
structure Fan (s : Stem J) (j : J) (n k : ℕ) (L : Set (Pt J)) : Prop where
  dom : s.dom = Iio j
  rank : L ⊆ level J n
  face : L ⊆ arm s j k
  thin : ∀ c, {x ∈ L | x.1 j = c}.Finite

def spines (s : Stem J) (n : ℕ) : Set (Pt J) :=
  {x | x.2 = n ∧ ∃ (d : Set J) (hd : IsLowerSet d), d ⊆ s.dom ∧
    x.1 = (cut s.val d hd).val}

structure Rail (s : Stem J) (n : ℕ) (L : Set (Pt J)) : Prop where
  rank : L ⊆ level J n
  away : ∀ x ∈ L, x ∉ cone s
  thin : ∀ i, (L ∩ ray s.val i).Finite

structure Data (s : Stem J) (D : Set (Pt J)) : Prop where
  bounded : s.dom ≠ univ
  rank : InjOn Prod.snd D
  away : ∀ x ∈ D, x ∉ cone s
  near : ∀ i ∈ s.dom, (D \ front s.val i).Finite

def traceD (D : Set (Pt J)) (e : Set ℕ) := {x ∈ D | x.2 ∈ e}

inductive Tag (T : Tree J) : Set (Pt J) → Prop
  | cyl (s : Stem J) : Tag T (cone s)
  | line {s j n k L} (h : Fan s j n k L) :
      Tag T (L ∪ {(s.val,max n k)})
  | steps {s n L} (h : Rail s n L) :
      Tag T (L ∪ spines s n)
  | thread {s D e} (h : Data s D) (he : e ∈ T.active) :
      Tag T (traceD D e ∪ cone (T.node s e))

abbrev space (T : Tree J) : TopologicalSpace (Pt J) :=
  TopologicalSpace.generateFrom {a | Tag T aᶜ}

/-- Membership in every closed subbasic set belonging to the ultrafilter. -/
def Lim (T : Tree J) (u : Ultrafilter (Pt J)) (x : Pt J) : Prop :=
  ∀ a, Tag T a → a ∈ u → x ∈ a

def Cp (T : Tree J) (C : Set (Pt J)) : Prop :=
  ∀ u : Ultrafilter (Pt J), Free u → C ∈ u → ∃ x ∈ C, Lim T u x

lemma cp_iff (T : Tree J) (C : Set (Pt J)) :
    @IsCompact _ (space T) C ↔ Cp T C := by
  classical
  let := space T
  rw [isCompact_iff_ultrafilter_le_nhds]
  constructor
  · intro h u _ hu
    obtain ⟨x,hx,hp⟩ := h u (le_principal_iff.mpr hu)
    refine ⟨x,hx,fun a ha hua => ?_⟩
    by_contra hn
    unfold space at hp
    rw [TopologicalSpace.nhds_generateFrom] at hp
    have hq : aᶜ ∈ u := le_principal_iff.mp
      ((le_iInf₂_iff.mp hp) aᶜ ⟨hn,by simpa using ha⟩)
    exact Ultrafilter.compl_mem_iff_notMem.mp hq hua
  · intro h u hu
    by_cases hf : Free u
    · obtain ⟨x,hx,hp⟩ := h _ hf (le_principal_iff.mp hu)
      refine ⟨x,hx,?_⟩
      unfold space
      rw [TopologicalSpace.nhds_generateFrom]
      refine le_iInf₂ fun a ha => le_principal_iff.mpr ?_
      by_contra hn
      exact (hp aᶜ ha.2 (Ultrafilter.compl_mem_iff_notMem.mpr hn)) ha.1
    · unfold Free Set.Infinite at hf
      push Not at hf
      obtain ⟨a,ha,hf⟩ := hf
      obtain ⟨x,_,rfl⟩ := Ultrafilter.eq_pure_of_finite_mem hf ha
      exact ⟨x,le_principal_iff.mp hu,pure_le_nhds _⟩

lemma Data.route {u : Ultrafilter (Pt J)} {s b : Stem J} {D : Set (Pt J)}
    (h : Data s D) (hu : Free u) (hb : Route u b) (hD : D ∈ u) : s = b := by
  have all : ∀ i ∈ s.dom, front s.val i ∈ u := by
    intro i hi
    exact Filter.mem_of_superset (inter_mem hD (exclude hu (h.near i hi)))
      (fun _ ha => by_contra fun ht => ha.2 ⟨ha.1,ht⟩)
  have sub : s.dom ⊆ b.dom := fun i hi => hb.2 _ _ (all i hi)
  have he : ∀ i ∈ s.dom, s.val i = b.val i := by
    intro i hi
    obtain ⟨x,hx,hy⟩ := Filter.nonempty_of_mem (inter_mem (all i hi) (hb.1 _ (sub hi)))
    exact (hx i le_rfl).symm.trans (hy i le_rfl)
  refine stem_eq (Subset.antisymm sub ?_) he
  intro j hj
  by_contra hn
  obtain ⟨x,hx,hy⟩ := Filter.nonempty_of_mem (inter_mem hD (hb.1 _ hj))
  apply h.away x hx
  intro i hi
  exact (hy i (le_of_not_gt fun hji => hn (s.low hji.le hi))).trans (he _ hi).symm

lemma Data.no_level {u : Ultrafilter (Pt J)} {s : Stem J} {D : Set (Pt J)}
    (h : Data s D) (hu : Free u) (hD : D ∈ u) {n : ℕ} (hn : level J n ∈ u) :
    False := by
  apply hu _ (inter_mem hD hn)
  apply Set.Subsingleton.finite
  exact fun _ hx _ hy => h.rank hx.1 hy.1
    ((show _ = n from hx.2).trans (show _ = n from hy.2).symm)

/-!
Deleting one point from a fan, rail, or data set preserves its defining
properties. Hence the extra points attached to the tag must contain the
limit of a free ultrafilter carried by the original set.
-/
lemma Fan.force {u : Ultrafilter (Pt J)} {T : Tree J}
    {s : Stem J} {j : J} {n k : ℕ} {L : Set (Pt J)}
    (h : Fan s j n k L) (hu : Free u) (hL : L ∈ u)
    {x} (hx : Lim T u x) : x = (s.val,max n k) := by
  let M := L ∩ {x}ᶜ
  have hm : Fan s j n k M :=
    ⟨h.dom,fun _ ha => h.rank ha.1,fun _ ha => h.face ha.1,
      fun c => (h.thin c).subset fun _ ha => ⟨ha.1.1,ha.2⟩⟩
  have he := hx _ (.line hm) (Filter.mem_of_superset
    (inter_mem hL (exclude hu (finite_singleton x))) subset_union_left)
  exact he.resolve_left fun h' => h'.2 rfl

lemma Rail.force {u : Ultrafilter (Pt J)} {T : Tree J}
    {s : Stem J} {n : ℕ} {L : Set (Pt J)}
    (h : Rail s n L) (hu : Free u) (hL : L ∈ u)
    {x} (hx : Lim T u x) : x ∈ spines s n := by
  let M := L ∩ {x}ᶜ
  have hm : Rail s n M :=
    ⟨fun _ ha => h.rank ha.1,fun _ ha => h.away _ ha.1,
      fun i => (h.thin i).subset fun _ ha => ⟨ha.1.1,ha.2⟩⟩
  have he := hx _ (.steps hm) (Filter.mem_of_superset
    (inter_mem hL (exclude hu (finite_singleton x))) subset_union_left)
  exact he.resolve_left fun h' => h'.2 rfl

lemma Data.force {u : Ultrafilter (Pt J)} {T : Tree J}
    {s : Stem J} {D : Set (Pt J)} {e}
    (h : Data s D) (hu : Free u) (he : e ∈ T.active) (hL : traceD D e ∈ u)
    {x} (hx : Lim T u x) : x ∈ cone (T.node s e) := by
  let M := D ∩ {x}ᶜ
  have hm : Data s M :=
    ⟨h.bounded,h.rank.mono inter_subset_left,fun _ ha => h.away _ ha.1,
      fun i hi => (h.near i hi).subset fun _ ha => ⟨ha.1.1,ha.2⟩⟩
  have he' := hx _ (.thread hm he) (Filter.mem_of_superset
    (inter_mem hL (exclude hu (finite_singleton x)))
      (fun _ ha => Or.inl ⟨⟨ha.1.1,ha.2⟩,ha.1.2⟩))
  exact he'.resolve_left fun h' => h'.1.2 rfl

lemma Lim.fixed {u : Ultrafilter (Pt J)} {T : Tree J} {s : Stem J} {x}
    (hx : Lim T u x) (hs : Route u s) : x ∈ cone s := by
  intro i hi
  have h : cone (cut s.val (Iic i) (isLowerSet_Iic i)) ∈ u :=
    Filter.mem_of_superset (hs.1 i hi) (fun _ hy => cut_mem.mpr hy)
  exact cut_mem.mp (hx _ (.cyl _) h) i le_rfl

lemma spine_unique {s : Stem J} {n : ℕ} {x}
    (h : x ∈ spines s n) (hx : x ∈ cone s) : x = (s.val,n) := by
  refine Prod.ext ?_ h.1
  obtain ⟨d,hd,hds,hx'⟩ := h.2
  change x.1 = s.val
  funext i
  by_cases hi : i ∈ s.dom
  · exact hx i hi
  rw [hx', (cut s.val d hd).zero i (fun hm => hi (hds hm)), s.zero i hi]

lemma spine_ray {s : Stem J} {n : ℕ} {x} {i : J}
    (h : x ∈ spines s n) (hx : x ∈ ray s.val i) :
    x = ((cut s.val (Iio i) (isLowerSet_Iio i)).val,n) := by
  refine Prod.ext ?_ h.1
  obtain ⟨d,hd,_,hxd⟩ := h.2
  change x.1 = (cut s.val (Iio i) (isLowerSet_Iio i)).val
  have hi : i ∉ d := fun hh => hx.2 ((congrFun hxd i).trans (cut_eq _ _ _ hh))
  funext j
  by_cases hj : j < i
  · exact (hx.1 j hj).trans (cut_eq s.val (Iio i) (isLowerSet_Iio i) hj).symm
  rw [hxd,(cut s.val d hd).zero j (fun hm => hi (hd (le_of_not_gt hj) hm)),
    (cut s.val (Iio i) (isLowerSet_Iio i)).zero j hj]

lemma steps_rail {u : Ultrafilter (Pt J)} {s : Stem J} {n : ℕ} {L}
    (h : Rail s n L) (hu : Free u) (ha : L ∪ spines s n ∈ u) :
    ∃ M, Rail s n M ∧ M ∈ u := by
  rcases mem_or ha with h'|h'
  · exact ⟨_,h,h'⟩
  let M := spines s n ∩ {(s.val,n)}ᶜ
  refine ⟨M,⟨fun _ hm => hm.1.1,fun _ hm he => hm.2 (spine_unique hm.1 he),?_⟩,
    inter_mem h' (exclude hu (finite_singleton _))⟩
  intro i
  apply Set.Subsingleton.finite
  exact fun _ hx _ hy => (spine_ray hx.1.1 hx.2).trans (spine_ray hy.1.1 hy.2).symm

lemma Fan.route {u : Ultrafilter (Pt J)} {s b : Stem J} {j : J} {n k : ℕ} {L}
    (h : Fan s j n k L) (hu : Free u) (hb : Route u b) (hL : L ∈ u) : s = b := by
  have hc : cone s ∈ u := Filter.mem_of_superset hL fun _ hx => (h.face hx).1
  have hd : s.dom ⊆ b.dom := fun i hi => hb.2 s.val i
    (Filter.mem_of_superset hc fun _ hx l hl => hx l (s.low hl hi))
  refine stem_eq (Subset.antisymm hd ?_) (fun i hi => (route_cone hb hc
    (show (b.val,0) ∈ cone b from fun _ _ => rfl) i hi).symm)
  intro i hi
  rw [h.dom]
  by_contra hn
  have hj : j ∈ b.dom := b.low (le_of_not_gt hn) hi
  exact hu _ (inter_mem hL (hb.1 _ hj)) ((h.thin (b.val j)).subset
    fun _ hx => ⟨hx.1,hx.2 _ le_rfl⟩)

variable [WellFoundedLT J]

lemma first_bad {s : Stem J} {x : Pt J} (h : x ∉ cone s) :
    ∃ i ∈ s.dom, x ∈ ray s.val i := by
  have hn : {i ∈ s.dom | x.1 i ≠ s.val i}.Nonempty := by
    by_contra hf
    exact h fun i hi => by_contra fun e => hf ⟨i,hi,e⟩
  let i := wellFounded_lt.min _ hn
  have hi := wellFounded_lt.min_mem _ hn
  refine ⟨i,hi.1,fun j hj => ?_,hi.2⟩
  by_contra he
  exact wellFounded_lt.not_lt_min {i ∈ s.dom | x.1 i ≠ s.val i} ⟨s.low hj.le hi.1,he⟩ hj

/-- A rail determines a limit at its original rank. Its route agrees with
the given stem as far as it goes. The rail can be restricted to one based
at this route because no whole cone of the route lies in the ultrafilter. -/
lemma Rail.route {u : Ultrafilter (Pt J)} {s b : Stem J} {n : ℕ} {L}
    (h : Rail s n L) (hu : Free u) (hb : Route u b) (hL : L ∈ u) :
    (b.val,n) ∈ spines s n ∧ cone b ∉ u ∧ ∃ M, Rail b n M ∧ M ∈ u := by
  have hdiff : ∀ i ∈ b.dom, i ∈ s.dom ∧ b.val i = s.val i := by
    intro i hi
    have hsub : i ∈ s.dom := by
      by_contra hn
      obtain ⟨x,hx,hf⟩ := Filter.nonempty_of_mem (inter_mem hL (hb.1 _ hi))
      obtain ⟨j,hj,hj'⟩ := first_bad (h.away _ hx)
      have hji : j < i := lt_of_not_ge fun hge => hn (s.low hge hj)
      apply hu _ (inter_mem hL (hb.1 _ hi))
      apply (h.thin j).subset
      intro y hy
      have he : ∀ l ≤ j, y.1 l = x.1 l :=
        fun l hl => (hy.2 l (hl.trans hji.le)).trans (hf l (hl.trans hji.le)).symm
      exact ⟨hy.1,fun l hl => (he l hl.le).trans (hj'.1 _ hl),
        fun e => hj'.2 ((he _ le_rfl).symm.trans e)⟩
    refine ⟨hsub,?_⟩
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := first_bad
      (s := cut s.val (Iic i) (isLowerSet_Iic i)) (x := (b.val,n))
      (fun he => hn (cut_mem.mp he i le_rfl))
    have hji : j ≤ i := hj
    apply hu _ (inter_mem hL (hb.1 _ hi))
    exact (h.thin j).subset fun _ hy =>
      ⟨hy.1,fun l hl => (hy.2 l (hl.le.trans hji)).trans
        ((hj'.1 l hl).trans (cut_eq s.val (Iic i) (isLowerSet_Iic i) (hl.le.trans hji))),
        fun e => hj'.2 (((hy.2 _ hji).symm.trans e).trans (cut_eq s.val (Iic i) (isLowerSet_Iic i) hji).symm)⟩
  have hn : cone b ∉ u := by
    intro he
    obtain ⟨x,hx,hf⟩ := Filter.nonempty_of_mem (inter_mem hL he)
    obtain ⟨j,hj,hj'⟩ := first_bad (h.away _ hx)
    have hjb : j ∉ b.dom := fun h' => hj'.2 ((hf j h').trans (hdiff _ h').2)
    have hz : {l ∈ s.dom | l ∉ b.dom}.Nonempty := ⟨j,hj,hjb⟩
    let k := wellFounded_lt.min _ hz
    have hk := wellFounded_lt.min_mem _ hz
    have hpre : {y : Pt J | ∀ l < k, y.1 l = s.val l} ∈ u :=
      Filter.mem_of_superset he fun _ hy l hlt => by
        have h' : l ∈ b.dom := by_contra fun hz' =>
          wellFounded_lt.not_lt_min {l ∈ s.dom | l ∉ b.dom} ⟨s.low hlt.le hk.1,hz'⟩ hlt
        exact (hy _ h').trans (hdiff _ h').2
    apply hk.2
    apply hb.2 s.val k
    apply Filter.mem_of_superset (inter_mem (inter_mem hL hpre) (exclude hu (h.thin k)))
    intro y hy i hi
    rcases hi.eq_or_lt with rfl|hl'
    · exact by_contra fun hz' => hy.2 ⟨hy.1.1,hy.1.2,hz'⟩
    exact hy.1.2 _ hl'
  refine ⟨⟨rfl,b.dom,b.low,fun i hi => (hdiff i hi).1,?_⟩,hn,
    L ∩ (cone b)ᶜ,⟨fun _ hy => h.rank hy.1,fun _ hy => hy.2,?_⟩,
    inter_mem hL (Ultrafilter.compl_mem_iff_notMem.mpr hn)⟩
  · change b.val = _
    funext i
    by_cases hi : i ∈ b.dom
    · exact (hdiff _ hi).2.trans (cut_eq _ _ _ hi).symm
    rw [b.zero i hi,(cut s.val b.dom b.low).zero i hi]
  intro i
  by_cases hi : i ∈ b.dom
  · exact (h.thin i).subset fun _ hy =>
      ⟨hy.1.1,fun l hl => (hy.2.1 _ hl).trans (hdiff _ (b.low hl.le hi)).2,
        fun he => hy.2.2 (he.trans (hdiff _ hi).2.symm)⟩
  apply (Set.finite_empty).subset
  intro x hx
  exact (hx.1.2 fun j hj => hx.2.1 j (lt_of_not_ge fun he => hi (b.low he hj))).elim

def HasFan (u : Ultrafilter (Pt J)) (k : ℕ) : Prop :=
  ∃ s j n L, Fan s j n k L ∧ L ∈ u

def HasRail (u : Ultrafilter (Pt J)) : Prop :=
  ∃ s n L, Rail s n L ∧ L ∈ u

omit [WellFoundedLT J] in
lemma HasFan.joint {u : Ultrafilter (Pt J)} {k} (h : HasFan u k) (hu : Free u)
    {b} (hb : Route u b) : cone b ∈ u := by
  obtain ⟨s,j,n,L,h,hL⟩ := h
  rw [← h.route hu hb hL]
  exact Filter.mem_of_superset hL fun _ hx => (h.face hx).1

omit [WellFoundedLT J] in
lemma HasFan.unique {u : Ultrafilter (Pt J)} {k l} (h : HasFan u k) (g : HasFan u l)
    (hu : Free u) : k = l := by
  obtain ⟨b,hb⟩ := route_exists u
  obtain ⟨s,i,n,L,h,hL⟩ := h
  obtain ⟨t,j,m,M,g,hM⟩ := g
  have hij : Iio i = Iio j := by
    rw [← h.dom,← g.dom,h.route hu hb hL,g.route hu hb hM]
  obtain rfl : i = j := by
    rcases lt_trichotomy i j with hh|hh|hh
    · exact absurd (show i ∈ Iio j from hh) (by rw [← hij]; simp)
    · exact hh
    exact absurd (show j ∈ Iio i from hh) (by rw [hij]; simp)
  obtain ⟨x,hx,hy⟩ := Filter.nonempty_of_mem (inter_mem hL hM)
  exact (h.face hx).2.symm.trans (g.face hy).2

lemma level_limit {T : Tree J} {u : Ultrafilter (Pt J)} {n : ℕ}
    (hu : Free u) (hn : level J n ∈ u) :
    ∃ x, n ≤ x.2 ∧ Lim T u x := by
  obtain ⟨b,hb⟩ := route_exists u
  have select : ∃ r : ℕ, n ≤ r ∧ (∀ k, HasFan u k → r = max n k) ∧
      (HasRail u → r = n) := by
    by_cases h : ∃ k, HasFan u k
    · obtain ⟨k,hk⟩ := h
      refine ⟨max n k,le_max_left _ _,fun l hl => by rw [hk.unique hl hu],?_⟩
      rintro ⟨s,m,M,hm,hM⟩
      exact ((hm.route hu hb hM).2.1 (hk.joint hu hb)).elim
    · exact ⟨n,le_rfl,fun k hk => (h ⟨k,hk⟩).elim,fun _ => rfl⟩
  obtain ⟨r,hr,hf,hs⟩ := select
  refine ⟨(b.val,r),hr,fun A hA he => ?_⟩
  have rank : ∀ {m : ℕ} {L}, L ⊆ level J m → L ∈ u → n = m := by
    intro m L h hL
    obtain ⟨x,hx,hy⟩ := Filter.nonempty_of_mem (inter_mem hn hL)
    exact (show x.2 = n from hx).symm.trans (h hy)
  cases hA with
  | cyl s => exact route_cone hb he (fun _ _ => rfl)
  | @line s j m k L h =>
    have hL := (mem_or he).resolve_right fun hh => hu _ hh (finite_singleton _)
    right
    exact Prod.ext (congrArg Stem.val (h.route hu hb hL).symm)
      ((hf k ⟨s,j,m,L,h,hL⟩).trans (congrArg (fun z => max z k) (rank h.rank hL)))
  | @steps s m L h =>
    obtain ⟨M,hm,hM⟩ := steps_rail h hu he
    right
    rw [hs ⟨s,m,M,hm,hM⟩,rank hm.rank hM]
    exact (hm.route hu hb hM).1
  | thread h ht =>
    rcases mem_or he with h'|h'
    · exact (h.no_level hu (Filter.mem_of_superset h' fun _ hx => hx.1) hn).elim
    right; exact route_cone hb h' (show (b.val,r) ∈ cone b from fun _ _ => rfl)

/-- All cones required by the ordinary cylinder tags and the data tags. -/
def wants (T : Tree J) (u : Ultrafilter (Pt J)) (b : Stem J) : Set (Stem J) :=
  {s | cone s ∈ u ∨ ∃ (D : Set (Pt J)) (e : Set ℕ),
    Data b D ∧ e ∈ T.active ∧ traceD D e ∈ u ∧ s = T.node b e}

omit [WellFoundedLT J] in
lemma wants_compat (T : Tree J) {u : Ultrafilter (Pt J)} {b}
    (hu : Free u) (hb : Route u b) :
    ∀ s ∈ wants T u b, ∀ t ∈ wants T u b, (cone s ∩ cone t).Nonempty := by
  have sub : ∀ s ∈ wants T u b, cone s ∈ u ∨ cone s ⊆ cone b := by
    rintro s (hs|⟨D,e,_,he,_,rfl⟩)
    · exact .inl hs
    · exact .inr (T.ext b e he)
  have ne : ∀ s : Stem J, (cone s).Nonempty := fun s => ⟨(s.val,0),fun _ _ => rfl⟩
  intro s hs t ht
  rcases hs with hs|⟨D,e,hd,he,hD,rfl⟩
  · rcases sub t ht with ht|ht
    · exact Filter.nonempty_of_mem (inter_mem hs ht)
    obtain ⟨x,hx⟩ := ne t
    exact ⟨x,route_cone hb hs (ht hx),hx⟩
  rcases ht with ht|⟨F,g,_,hg,hF,rfl⟩
  · obtain ⟨x,hx⟩ := ne (T.node b e)
    exact ⟨x,hx,route_cone hb ht (T.ext _ _ he hx)⟩
  apply T.compat b e g he hg
  have hi := (hu _ (inter_mem hD hF)).image (hd.rank.mono (fun _ h => h.1.1))
  exact hi.mono (by rintro n ⟨x,hx,rfl⟩; exact ⟨hx.1.2,hx.2.2⟩)

omit [WellFoundedLT J] in
lemma limit_of_wants (T : Tree J) {u : Ultrafilter (Pt J)} {b} {x : Pt J}
    (hu : Free u) (hb : Route u b) (hf : ∀ k, ¬HasFan u k) (hr : ¬HasRail u)
    (hx : ∀ s ∈ wants T u b, x ∈ cone s) : Lim T u x := by
  intro A hA he
  cases hA with
  | cyl s => exact hx _ (.inl he)
  | line h =>
    exact (hf _ ⟨_,_,_,_,h,(mem_or he).resolve_right
      fun hh => hu _ hh (finite_singleton _)⟩).elim
  | steps h =>
    obtain ⟨M,hm,hM⟩ := steps_rail h hu he
    exact (hr ⟨_,_,_,hm,hM⟩).elim
  | @thread s D e h ht =>
    right
    rcases mem_or he with h'|h'
    · have hsb := h.route hu hb (Filter.mem_of_superset h' fun _ hy => hy.1)
      subst s
      exact hx _ (.inr ⟨D,e,h,ht,h',rfl⟩)
    · exact hx _ (.inl h')

/-- At stage N keep the diagonal Y and every point of rank at least N. -/
def tower (Y : Set (Pt J)) (N : ℕ) := {x : Pt J | N ≤ x.2} ∪ Y

lemma cp_tower (T : Tree J) {Y : Set (Pt J)} (hy : InjOn Prod.snd Y)
    (N : ℕ) : Cp T (tower Y N) := by
  intro u hu h
  by_cases hlev : ∃ n, level J n ∈ u
  · obtain ⟨n,hn⟩ := hlev
    obtain ⟨x,hx,hlim⟩ := level_limit (T := T) hu hn
    refine ⟨x,.inl (le_trans ?_ hx),hlim⟩
    rcases mem_or h with h|h
    · obtain ⟨y,h1,h2⟩ := Filter.nonempty_of_mem (inter_mem h hn)
      exact (show y.2 = n from h2) ▸ (show N ≤ y.2 from h1)
    · exfalso
      apply hu _ (inter_mem h hn)
      exact Set.Subsingleton.finite fun _ ha _ hb => hy ha.1 hb.1
        ((show _ = n from ha.2).trans (show _ = n from hb.2).symm)
  obtain ⟨b,hb⟩ := route_exists u
  obtain ⟨s,hs,_⟩ := bundle _ (wants_compat T hu hb)
  refine ⟨(s.val,N),.inl (show N ≤ N from le_rfl),limit_of_wants T hu hb ?_ ?_
    (fun t ht => hs t ht (show (s.val,N) ∈ cone s from fun _ _ => rfl))⟩
  · rintro k ⟨s,j,n,L,h,hL⟩
    exact hlev ⟨n,Filter.mem_of_superset hL h.rank⟩
  · rintro ⟨s,n,L,h,hL⟩
    exact hlev ⟨n,Filter.mem_of_superset hL h.rank⟩

/-!
## Binary intersections

If a compact set has points of bounded rank in infinitely many arms with
the same color k, and all those ranks are at most k, the default continuation
at rank k belongs to that compact set. Take an infinite subfamily at one rank
and use the fan condition.
-/
omit [WellFoundedLT J] in
lemma Cp.fan {T : Tree J} {H : Set (Pt J)} (hH : Cp T H)
    {s : Stem J} {j : J} {k} (hj : s.dom = Iio j)
    (f : ℕ → Pt J) (hf : ∀ i, f i ∈ H)
    (hc : ∀ i, f i ∈ arm s j k)
    (hr : ∀ i, (f i).2 ≤ k)
    (hd : ∀ i l, (f i).1 j = (f l).1 j → i = l) :
    (s.val,k) ∈ H := by
  let r : ℕ → Fin (k+1) := fun i => ⟨(f i).2,Nat.lt_succ_of_le (hr i)⟩
  obtain ⟨n,hn⟩ := Finite.exists_infinite_fiber r
  let e := Set.Infinite.natEmbedding _ (infinite_coe_iff.mp hn)
  let g := fun i => f (e i).val
  have dg : ∀ i l, (g i).1 j = (g l).1 j → i = l :=
    fun _ _ h => e.injective (Subtype.ext (hd _ _ h))
  have hg : Function.Injective g := fun _ _ h => dg _ _ (congrArg (fun x : Pt J => x.1 j) h)
  have hl : Fan s j n.val k (range g) := by
    refine ⟨hj,?_,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact congrArg Fin.val (show r (e i).val = n from (e i).property)
    · rintro _ ⟨i,rfl⟩
      exact hc _
    intro c
    apply Set.Subsingleton.finite
    rintro _ ⟨⟨i,rfl⟩,hi⟩ _ ⟨⟨l,rfl⟩,hl⟩
    exact congrArg g (dg _ _ (hi.trans hl.symm))
  have hu := free_map g (inj_event hg)
  obtain ⟨x,hx,hy⟩ := hH _ hu (map_event _ (Eventually.of_forall (fun _ => hf _)))
  have he := hl.force hu (map_event _ (Eventually.of_forall mem_range_self)) hy
  rw [he,max_eq_right (Nat.le_of_lt_succ n.isLt)] at hx
  exact hx

/- If the compact sets have no common point in a given cone, one can refine
the infinite set of data ranks so that one compact set has no low ranks
in the cone attached to this refinement. -/
omit [WellFoundedLT J] in
lemma Cp.filter_step {T : Tree J} {H G : Set (Pt J)} (hH : Cp T H) (hG : Cp T G)
    {s : Stem J} (hs : s.dom ≠ univ)
    {e : Set ℕ} (he : e.Infinite) (k : ℕ)
    {w : Stem J} (comp : ∀ t ∈ T.active, (t ∩ e).Infinite →
      (cone (T.node s t) ∩ cone w).Nonempty)
    (bad : ∀ x ∈ H ∩ G, x ∉ cone w) :
    ∃ t ∈ T.active, (t ∩ e).Infinite ∧
      ((∀ x ∈ H, x ∈ cone (T.node s t) → k < x.2) ∨
       (∀ x ∈ G, x ∈ cone (T.node s t) → k < x.2)) := by
  obtain ⟨b,j,a,hb,ha,hd⟩ := T.split s hs e he k
  by_contra h
  have force : ∀ K, Cp T K →
      (∀ i, ¬∀ x ∈ K, x ∈ cone (T.node s (a i)) → k < x.2) → (b.val,k) ∈ K := by
    intro K hK hm
    push Not at hm
    choose f hf hc hr using hm
    exact hK.fan hb f hf (fun i => (ha i).2.2 (hc i)) hr
      (fun i l => hd i l _ (hc i) _ (hc l))
  have h' : (b.val,k) ∈ H ∩ G :=
    ⟨force _ hH (fun i hi => h ⟨a i,(ha i).1,(ha i).2.1,Or.inl hi⟩),
     force _ hG (fun i hi => h ⟨a i,(ha i).1,(ha i).2.1,Or.inr hi⟩)⟩
  have hm : ∀ i, (cone (T.node s (a i)) ∩ cone w).Nonempty :=
    fun i => comp _ (ha i).1 (ha i).2.1
  obtain ⟨x,hx,hx'⟩ := hm 0
  obtain ⟨y,hy,hy'⟩ := hm 1
  apply bad _ h'
  intro i hi
  have hlt : i < j := by
    by_contra hn
    have hwj := w.low (show j ≤ i from le_of_not_gt hn) hi
    exact Nat.zero_ne_one (hd 0 1 _ hx _ hy ((hx' j hwj).trans (hy' j hwj).symm))
  exact (((ha 0).2.2 hx).1 i (by rw [hb]; exact hlt)).symm.trans (hx' i hi)

omit [WellFoundedLT J] [LinearOrder J] in
lemma rank_free {f : ℕ → Pt J} (hf : ∀ k, k < (f k).2) :
    Free ((Ultrafilter.of atTop).map f) := by
  apply free_map
  intro z
  exact (eventually_ge_atTop z.2).mono fun k hk he =>
    (hk.trans_lt (hf k)).ne (congrArg Prod.snd he.symm)

/- Refine successively with increasing bounds k. A diagonal sequence gives
a free ultrafilter on the common data. A limit in H and a limit in G would
have to lie in every selected cone, contradicting the step with k at least
as large as both of their ranks. -/
omit [WellFoundedLT J] in
lemma Cp.joint {T : Tree J} {H G : Set (Pt J)} (hH : Cp T H) (hG : Cp T G)
    {s : Stem J} {D : Set (Pt J)} (hD : Data s D) {w : Stem J}
    {e : Set ℕ} (he : e.Infinite)
    (hits : ∀ n ∈ e, ∃ x ∈ H ∩ G, x ∈ D ∧ x.2 = n)
    (comp : ∀ t ∈ T.active, (t ∩ e).Infinite →
      (cone (T.node s t) ∩ cone w).Nonempty) :
    ∃ x ∈ H ∩ G, x ∈ cone w := by
  by_contra hn
  let Q := {A : Set ℕ // A.Infinite ∧ A ⊆ e}
  have step : ∀ (k : ℕ) (A : Q), ∃ t ∈ T.active, (t ∩ A.val).Infinite ∧
      ((∀ x ∈ H, x ∈ cone (T.node s t) → k < x.2) ∨
       (∀ x ∈ G, x ∈ cone (T.node s t) → k < x.2)) :=
    fun k A => hH.filter_step hG hD.bounded A.property.1 k
      (fun t ht hi => comp t ht (hi.mono (inter_subset_inter_right t A.property.2)))
      (fun x hx h => hn ⟨x,hx,h⟩)
  choose t ht hi hl using step
  let A : ℕ → Q := Nat.rec ⟨e,he,Subset.rfl⟩
    (fun k z => ⟨t k z ∩ z.val,hi k z,inter_subset_right.trans z.property.2⟩)
  have ha : Antitone (fun n => (A n).val) :=
    antitone_nat_of_succ_le (fun _ => inter_subset_right)
  have grab : ∀ k : ℕ, ∃ x ∈ H ∩ G, x ∈ D ∧ x.2 ∈ (A k).val ∧ k < x.2 := by
    intro k
    obtain ⟨n,hk,hkn⟩ := (A k).property.1.exists_gt k
    obtain ⟨x,hx,hx',rfl⟩ := hits n ((A k).property.2 hk)
    exact ⟨x,hx,hx',hk,hkn⟩
  choose f hf hd hm hr using grab
  have hu := rank_free hr
  have hall : ∀ k, traceD D (t k (A k)) ∈ (Ultrafilter.of atTop).map f := by
    intro k
    apply map_event
    filter_upwards [eventually_ge_atTop (k+1)] with n hn'
    exact ⟨hd n,(show (f n).2 ∈ t k (A k) ∩ (A k).val from ha hn' (hm n)).1⟩
  obtain ⟨x,hx,hx'⟩ := hH _ hu (map_event _ (Eventually.of_forall fun i => (hf i).1))
  obtain ⟨y,hy,hy'⟩ := hG _ hu (map_event _ (Eventually.of_forall fun i => (hf i).2))
  let k := max x.2 y.2
  rcases hl k (A k) with h|h
  · exact (not_lt_of_ge (le_max_left _ _)) (h _ hx (hD.force hu (ht _ _) (hall k) hx'))
  · exact (not_lt_of_ge (le_max_right _ _)) (h _ hy (hD.force hu (ht _ _) (hall k) hy'))

omit [WellFoundedLT J] in
lemma Cp.want_hit {T : Tree J} {H G : Set (Pt J)} (hH : Cp T H) (hG : Cp T G)
    {u : Ultrafilter (Pt J)} (hu : Free u) (hc : H ∩ G ∈ u) {b s : Stem J}
    (hs : s ∈ wants T u b) :
    ∃ x ∈ H ∩ G, x ∈ cone s := by
  rcases hs with hs|⟨D,e,hD,he,h,rfl⟩
  · exact Filter.nonempty_of_mem (inter_mem hc hs)
  have hi := (hu _ (inter_mem h hc)).image
    (hD.rank.mono fun _ ha => ha.1.1)
  apply hH.joint hG hD hi
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx.2,hx.1.1,rfl⟩
  intro t ht hm
  apply T.compat b _ _ ht he
  apply hm.mono
  rintro _ ⟨hx,⟨x,hy,rfl⟩⟩
  exact ⟨hx,hy.1.2⟩

omit [WellFoundedLT J] in
lemma ray_single {b : Label J} {i j : J} {x : Pt J}
    (hi : x ∈ ray b i) (hj : x ∈ ray b j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2 (hj.1 _ h)).elim
  · exact h
  exact (hj.2 (hi.1 _ h)).elim

/-- If a fixed rank suffices arbitrarily far along a stem, one representative
per first disagreement forms a rail forcing a common limit. -/
lemma Cp.bounded_branch {T : Tree J} {H G : Set (Pt J)} (hH : Cp T H) (hG : Cp T G)
    {s : Stem J} (hs : s.dom.Nonempty)
    (bad : ∀ x ∈ H ∩ G, x ∉ cone s)
    {n : ℕ} (hits : ∀ i ∈ s.dom, ∃ x ∈ H ∩ G, x ∈ front s.val i ∧ x.2 = n) :
    False := by
  classical
  let C := H ∩ G ∩ level J n
  let d := {i ∈ s.dom | (C ∩ ray s.val i).Nonempty}
  have cofinal : ∀ i ∈ s.dom, ∃ j ∈ d, i < j := by
    intro i hi
    obtain ⟨x,hx,hf,hr⟩ := hits i hi
    obtain ⟨j,hj,hj'⟩ := first_bad (bad _ hx)
    exact ⟨j,⟨hj,x,⟨hx,hr⟩,hj'⟩,lt_of_not_ge fun he => hj'.2 (hf _ he)⟩
  have sel : ∀ j : d, ∃ x ∈ C, x ∈ ray s.val j.val :=
    fun j => j.property.2
  choose f hf hg using sel
  have hr : Rail s n (range f) := by
    constructor
    · rintro _ ⟨j,rfl⟩; exact (hf j).2
    · rintro _ ⟨j,rfl⟩; exact bad _ (hf j).1
    intro i
    apply Set.Subsingleton.finite
    rintro _ ⟨⟨j,rfl⟩,hj⟩ _ ⟨⟨k,rfl⟩,hk⟩
    exact congrArg f (Subtype.ext ((ray_single (hg j) hj).trans (ray_single hk (hg k))))
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj,_⟩ := cofinal i hi
  let : Nonempty d := ⟨⟨j,hj⟩⟩
  let u := (Ultrafilter.of (atTop : Filter d)).map f
  have hm : range f ∈ u := Ultrafilter.mem_map.mpr
    (Filter.univ_mem' fun i => mem_range_self i)
  have ha : ∀ i ∈ s.dom, front s.val i ∈ u := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := cofinal i hi
    apply Ultrafilter.mem_map.mpr
    apply Ultrafilter.of_le atTop
    filter_upwards [eventually_ge_atTop (⟨j,hj⟩ : d)] with l hl
    exact fun k hk => (hg l).1 k (hk.trans_lt (hij.trans_le hl))
  have hu : Free u := by
    intro a h hf'
    obtain ⟨x,_,he⟩ := Ultrafilter.eq_pure_of_finite_mem hf' h
    have hx : x ∈ range f := by have heq := hm; rw [he] at heq; exact heq
    refine hr.away x hx fun i hi => ?_
    have hf'' := ha i hi
    rw [he] at hf''
    exact hf'' i le_rfl
  have force : ∀ K, Cp T K → H ∩ G ⊆ K → (s.val,n) ∈ K := by
    intro K hK he
    have hk : K ∈ u := Filter.mem_of_superset hm (by
      rintro _ ⟨l,rfl⟩; exact he (hf l).1)
    obtain ⟨x,hx,hx'⟩ := hK u hu hk
    have hc : x ∈ cone s := by
      intro l hl
      have hf' : cone (cut s.val (Iic l) (isLowerSet_Iic l)) ∈ u :=
        Filter.mem_of_superset (ha _ hl) fun _ hy => cut_mem.mpr hy
      exact cut_mem.mp (hx' _ (.cyl _) hf') l le_rfl
    rwa [spine_unique (hr.force hu hm hx') hc] at hx
  exact bad _ ⟨force _ hH inter_subset_left,force _ hG inter_subset_right⟩ (fun _ _ => rfl)

/-- Otherwise a countable sequence of coordinates suffices. Each coordinate
excludes another rank. Extract data of distinct ranks and apply Cp.joint. -/
lemma Cp.close_branch {T : Tree J} (big : ∀ f : ℕ → J, ∃ j, ∀ n, f n < j)
    {H G : Set (Pt J)} (hH : Cp T H) (hG : Cp T G) (hne : (H ∩ G).Nonempty)
    {s : Stem J} (hits : ∀ i ∈ s.dom, ∃ x ∈ H ∩ G, x ∈ front s.val i) :
    ∃ x ∈ H ∩ G, x ∈ cone s := by
  classical
  by_contra hn
  have bad : ∀ x ∈ H ∩ G, x ∉ cone s := fun _ hx he => hn ⟨_,hx,he⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi,_⟩ := first_bad (bad _ hx)
  have miss : ∀ n : ℕ, ∃ j ∈ s.dom, ∀ x ∈ H ∩ G, x ∈ front s.val j → x.2 ≠ n := by
    intro n
    have hh : ¬∀ j ∈ s.dom, ∃ x ∈ H ∩ G, x ∈ front s.val j ∧ x.2 = n := hH.bounded_branch hG ⟨i,hi⟩ bad (n := n)
    push Not at hh
    exact hh
  choose b hb hm using miss
  have bco : ∀ i ∈ s.dom, ∃ n, i < b n := by
    intro i hi
    obtain ⟨x,hx,hf⟩ := hits i hi
    exact ⟨x.2,lt_of_not_ge fun he => hm x.2 _ hx (fun l hl => hf l (hl.trans he)) rfl⟩
  have bounded : s.dom ≠ univ := by
    obtain ⟨j,hj⟩ := big b
    intro he
    obtain ⟨n,hn⟩ := bco j (he.symm ▸ mem_univ j)
    exact hn.not_ge (hj n).le
  have chooseF : ∀ k : ℕ, ∃ x ∈ H ∩ G, ∀ n ≤ k, x ∈ front s.val (b n) := by
    intro k
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.range (k+1)) b
      ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
    obtain ⟨x,hx,hf⟩ := hits _ (hb j)
    exact ⟨x,hx,fun n hn l hl => hf l (hl.trans (hj n
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))))⟩
  choose f hf hg using chooseF
  have hr : ∀ k, k < (f k).2 := fun k => lt_of_not_ge fun hle =>
    hm _ _ (hf k) (hg k _ hle) rfl
  obtain ⟨D,hd,hd',heq⟩ := ((range f).surjOn_image Prod.snd).exists_subset_injOn_image_eq
  have hD : Data s D := by
    refine ⟨bounded,hd',?_,?_⟩
    · intro x hx
      obtain ⟨k,rfl⟩ := hd hx
      exact bad _ (hf k)
    intro i hi
    obtain ⟨n,hn⟩ := bco i hi
    apply ((Set.finite_Iio n).image f).subset
    intro x hx
    obtain ⟨k,rfl⟩ := hd hx.1
    exact ⟨k,lt_of_not_ge fun hle => hx.2 (fun j hj => hg k n hle j (hj.trans hn.le)),rfl⟩
  have hi' : (Prod.snd '' D).Infinite := by
    rw [heq]
    apply Set.infinite_of_not_bddAbove
    rintro ⟨n,hn⟩
    exact (hr n).not_ge (hn ⟨f n,mem_range_self _,rfl⟩)
  have joint : ∃ x ∈ H ∩ G, x ∈ cone s := by
    apply hH.joint hG hD hi'
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨k,rfl⟩ := hd hx
      exact ⟨_,hf k,hx,rfl⟩
    intro t ht _
    have hh : ((T.node s t).val,0) ∈ cone (T.node s t) := fun _ _ => rfl
    exact ⟨_,hh,T.ext _ _ ht hh⟩
  exact hn joint

lemma Cp.inter {T : Tree J} (big : ∀ f : ℕ → J, ∃ j, ∀ n, f n < j)
    {H G : Set (Pt J)} (hH : Cp T H) (hG : Cp T G) : Cp T (H ∩ G) := by
  intro u hu hc
  obtain ⟨b,hb⟩ := route_exists u
  have uniq : (∀ x y, Lim T u x → Lim T u y → x = y) →
      ∃ x ∈ H ∩ G, Lim T u x := by
    intro h
    obtain ⟨x,hx,hx'⟩ := hH u hu (Filter.mem_of_superset hc inter_subset_left)
    obtain ⟨y,hy,hy'⟩ := hG u hu (Filter.mem_of_superset hc inter_subset_right)
    obtain rfl := h _ _ hx' hy'
    exact ⟨x,⟨hx,hy⟩,hx'⟩
  by_cases hf : ∃ k, HasFan u k
  · obtain ⟨k,s,j,n,L,h,hL⟩ := hf
    exact uniq fun _ _ hx hy => (h.force hu hL hx).trans (h.force hu hL hy).symm
  by_cases hr : HasRail u
  · obtain ⟨s,n,L,h,hL⟩ := hr
    obtain ⟨M,hm,hM⟩ := (h.route hu hb hL).2.2
    exact uniq fun _ _ hx hy =>
      (spine_unique (hm.force hu hM hx) (hx.fixed hb)).trans
        (spine_unique (hm.force hu hM hy) (hy.fixed hb)).symm
  obtain ⟨s,hs,hd⟩ := bundle _ (wants_compat T hu hb)
  have hh : ∀ i ∈ s.dom, ∃ x ∈ H ∩ G, x ∈ front s.val i := by
    intro i hi
    obtain ⟨t,ht,hit⟩ := hd i hi
    obtain ⟨x,hx,hx'⟩ := hH.want_hit hG hu hc ht
    have ht' : (s.val,0) ∈ cone t := hs t ht (fun _ _ => rfl)
    exact ⟨x,hx,fun j hj => (hx' _ (t.low hj hit)).trans (ht' _ (t.low hj hit)).symm⟩
  obtain ⟨x,hx,hy⟩ := hH.close_branch big hG (Filter.nonempty_of_mem hc) hh
  exact ⟨x,hx,limit_of_wants T hu hb (fun k hk => hf ⟨k,hk⟩) hr
    (fun t ht => hs t ht hy)⟩

/-!
## Failure of closure under countable intersections

The diagonal Y uses one point of each rank. Its words differ from the
zero word at single positions in a strictly increasing sequence. The
data condition forces a limit outside Y, whereas every tower stage
still contains points of arbitrarily high rank above every word.
-/
def marker (a i : J) : Symbol := if i = a then (1,∅) else (0,∅)

omit [WellFoundedLT J] in
lemma example_data [Nonempty J] (big : ∀ f : ℕ → J, ∃ j, ∀ n, f n < j) :
    ∃ (s : Stem J) (Y : Set (Pt J)), Data s Y ∧ ∀ n, ∃ x ∈ Y, x.2 = n := by
  classical
  have step : ∀ i : J, ∃ j, i < j := fun i =>
    let ⟨j,h⟩ := big (fun _ => i)
    ⟨j,h 0⟩
  choose g hg using step
  let f : ℕ → J := Nat.rec (motive := fun _ => J) (Classical.arbitrary J) (fun _ i => g i)
  have hmono : StrictMono f := strictMono_nat_of_lt_succ (fun i => hg (f i))
  let d := {i | ∃ n, i < f n}
  have hd : IsLowerSet d := by
    rintro i j hj ⟨n,hn⟩
    exact ⟨n,hj.trans_lt hn⟩
  let b := cut (fun _ : J => ((0 : ℕ),(∅ : Set ℕ))) d hd
  have hb : ∀ i ∈ b.dom, b.val i = (0,∅) := fun _ hi => cut_eq _ _ _ hi
  let y : ℕ → Pt J := fun n => (marker (f n),n)
  refine ⟨b,range y,⟨?_,?_,?_,?_⟩,fun n => ⟨y n,mem_range_self _,rfl⟩⟩
  · obtain ⟨j,hj⟩ := big f
    intro he
    have h : j ∈ b.dom := by rw [he]; exact mem_univ _
    obtain ⟨n,hn⟩ := h
    exact hn.not_ge (hj n).le
  · rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ he
    exact congrArg y (show n = m from he)
  · rintro _ ⟨n,rfl⟩ he
    have hi : f n ∈ b.dom := ⟨n+1,hmono (Nat.lt_succ_self n)⟩
    have hn := (he _ hi).trans (hb _ hi)
    simp [y,marker] at hn
  intro i hi
  obtain ⟨n,hn⟩ := (show i ∈ d from hi)
  apply ((Set.finite_Iio n).image y).subset
  rintro _ ⟨⟨m,rfl⟩,hm⟩
  refine ⟨m,mem_Iio.mpr (lt_of_not_ge fun he => hm ?_),rfl⟩
  intro j hj
  have hji := hj.trans_lt (hn.trans_le (hmono.monotone he))
  change marker (f m) j = b.val j
  rw [marker,if_neg hji.ne,hb _ (b.low hj hi)]

omit [WellFoundedLT J] in
lemma not_cp (T : Tree J) {s : Stem J} {Y : Set (Pt J)} (hY : Data s Y)
    (full : ∀ n, ∃ x ∈ Y, x.2 = n) : ¬ Cp T Y := by
  obtain ⟨t,ht,hi⟩ := T.start
  choose f hf hr using full
  let e := hi.natEmbedding t
  let g := fun n => f (e n).val
  have inj : Function.Injective g := by
    intro a b h
    exact e.injective (Subtype.ext
      ((hr _).symm.trans ((congrArg Prod.snd h).trans (hr _))))
  have hu := free_map g (inj_event inj)
  intro hc
  obtain ⟨x,hx,hy⟩ := hc _ hu (map_event _ (Eventually.of_forall fun _ => hf _))
  have hm : traceD Y t ∈ (Ultrafilter.of atTop).map g := by
    apply map_event
    apply Eventually.of_forall
    intro i
    exact ⟨hf _,(hr _).symm ▸ (e i).property⟩
  exact hY.away _ hx (T.ext _ _ ht (hY.force hu ht hm hy))

lemma counterexample [Nonempty J] (big : ∀ f : ℕ → J, ∃ j, ∀ n, f n < j)
    (T : Tree J) : type_of% @OMA.S_mo_512896.main := by
  obtain ⟨s,Y,hY,hfull⟩ := example_data big
  refine ⟨Pt J,space T,?_,tower Y,?_,?_⟩
  · intro A B hA hB
    exact (cp_iff T _).mpr (((cp_iff T _).mp hA).inter big ((cp_iff T _).mp hB))
  · exact fun n => (cp_iff T _).mpr (cp_tower T hY.rank n)
  have eq : (⋂ n, tower Y n) = Y := by
    ext x
    rw [mem_iInter]
    exact ⟨fun h => (h (x.2+1)).resolve_left (Nat.not_succ_le_self _),fun h _ => .inr h⟩
  rw [eq]
  exact fun h => not_cp T hY hfull ((cp_iff T _).mp h)

end Branches
end
/-
Construction of the splitting system. We give a direct ZFC argument.
The goal is related to the base tree theorem (Balcar, Pelant and
Simon, see also Balcar, Doucha and Hrušák, arXiv:1211.3350).
Only the fan property is needed here.

Mark each of a family of subsets of the naturals by a string. Require
that infinite intersection implies agreement on the shared domain.
Suppose fewer than continuum many sets are marked. Inside any infinite
set e we can find an infinite d meeting only mutually compatible marks
in infinite sets. Otherwise recursively split into two subconditions
meeting incompatible marks, and take a diagonal set on each branch.
A conflicting pair meeting such a diagonal set must extend every decision
on that branch. Its first member therefore identifies the entire branch,
contradicting the cardinal bound.

Now enumerate all infinite sets, repeating the universal set as needed,
in continuum many steps. At each step partition an infinite subset of d
into countably many infinite pieces, one per color and index. Extend the
jointly consistent old requirements by one fresh symbol for each piece.
Use the union of the requirements if a piece occurs repeatedly. Finally
apply this same construction in a fresh block above each proper stem in
the lexicographic sum of omega-one many copies of the index order.
-/
section
/- # An extension lemma for small families of labelled infinite sets -/
open Set Cardinal
open scoped Classical
noncomputable section
namespace Fan512

abbrev W := (𝔠 : Cardinal.{0}).ord.ToType
abbrev I := ℕ × ℕ

structure Mark where
  endpt : W
  bits : W → I
  pts : Set ℕ

def agree (a b : Mark) := ∀ l, l ≤ a.endpt → l ≤ b.endpt → a.bits l = b.bits l

lemma agree.sym {a b : Mark} (h : agree a b) : agree b a :=
  fun _ ha hb => (h _ hb ha).symm

/-- Two conflicting strings cannot both agree with a string at least as
long as one of them. -/
lemma longer {a b c : Mark} (h : ¬agree a b) (ha : agree a c) (hb : agree b c) :
    c.endpt < a.endpt ∧ c.endpt < b.endpt := by
  have hnone : ¬ (a.endpt ≤ c.endpt ∨ b.endpt ≤ c.endpt) := by
    intro hh
    apply h
    intro i hi hj
    have hc := hh.elim (hi.trans ·) (hj.trans ·)
    exact (ha i hi hc).trans (hb i hj hc).symm
  exact ⟨lt_of_not_ge (fun h' => hnone (.inl h')),lt_of_not_ge (fun h' => hnone (.inr h'))⟩

def coherent {α : Type} (F : α → Mark) : Prop :=
  ∀ a b, ((F a).pts ∩ (F b).pts).Infinite → agree (F a) (F b)

def hit (e : Set ℕ) (a : Mark) := (e ∩ a.pts).Infinite

lemma pseudo (f : ℕ → Set ℕ) (h : Antitone f) (hi : ∀ n, (f n).Infinite) :
    ∃ d : Set ℕ, d.Infinite ∧ d ⊆ f 0 ∧ ∀ n, (d \ f n).Finite := by
  choose g hg hgt using fun n => (hi n).exists_gt n
  refine ⟨range g,infinite_of_forall_exists_gt (fun n => ⟨g n,mem_range_self n,hgt n⟩),?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact h (Nat.zero_le _) (hg n)
  intro n
  apply ((finite_Iio n).image g).subset
  rintro _ ⟨⟨i,rfl⟩,he⟩
  exact ⟨i,show i < n from lt_of_not_ge (fun h' => he (h h' (hg i))),rfl⟩

/-- A perfect binary splitting argument. A conflicting pair above a branch
must be longer than all the decisions on that branch. -/
theorem thin {α : Type} (small : #α < 𝔠) (F : α → Mark) (hf : coherent F)
    (e : Set ℕ) (he : e.Infinite) :
    ∃ d : Set ℕ, d ⊆ e ∧ d.Infinite ∧
      ∀ a b, hit d (F a) → hit d (F b) → agree (F a) (F b) := by
  by_contra! bad
  let D := {d : Set ℕ // d ⊆ e ∧ d.Infinite}
  have many (d : D) : ∃ f : Bool → α, (∀ b, hit d.val (F (f b))) ∧
      ∀ i j, i ≠ j → ¬agree (F (f i)) (F (f j)) := by
    obtain ⟨a,b,ha,hb,h⟩ := bad d.val d.property.1 d.property.2
    refine ⟨fun i => if i then a else b,?_,?_⟩
    · intro i; cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> assumption
    intro i j hij
    cases i <;> cases j <;> simp_all only [ne_eq,not_true_eq_false,
      Bool.false_eq_true,if_false,if_true]
    · exact fun g => h g.sym
    · exact not_false
  choose fork good disagree using many
  let step (d : D) (b : Bool) : D := ⟨d.val ∩ (F (fork d b)).pts,
    inter_subset_left.trans d.property.1,good d b⟩
  let path (w : ℕ → Bool) : ℕ → D := fun n =>
    Nat.rec (motive := fun _ => D) ⟨e,Subset.rfl,he⟩ (fun m t => step t (w m)) n
  have next (w n) : path w (n+1) = step (path w n) (w n) := rfl
  have prefix_eq {w v} (n : ℕ) (h : ∀ m < n, w m = v m) : path w n = path v n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [next,next, ih (fun m hm => h m (by omega)),h n (by omega)]
  have chain (w) : Antitone (fun n => (path w n).val) :=
    antitone_nat_of_succ_le fun _ => inter_subset_left
  choose d hd hsub htail using fun w =>
    pseudo _ (chain w) (fun n => (path w n).property.2)
  choose a b ha hb no using fun w => bad (d w) (hsub w) (hd w)
  let kid (w : ℕ → Bool) (n : ℕ) := fork (path w n) (w n)
  have ok (w n i) (h : hit (d w) (F i)) : agree (F i) (F (kid w n)) := by
    apply hf
    apply (show (((d w) ∩ (F i).pts) \ (d w \ (path w (n+1)).val)).Infinite from
      Infinite.sdiff h (htail w (n+1))).mono
    rintro x ⟨⟨hx,hy⟩,hz⟩
    have hx' : x ∈ (path w (n+1)).val := by
      by_contra h'
      exact hz ⟨hx,h'⟩
    exact ⟨hy,hx'.2⟩
  have tall (w n) := (longer (no w) (ok w n _ (ha w)) (ok w n _ (hb w))).1
  have inj : Function.Injective a := by
    intro w v heq
    by_contra hne
    have hh : ∃ n, w n ≠ v n := Function.ne_iff.mp hne
    let n := Nat.find hh
    have hp : path w n = path v n := prefix_eq n (fun m hm => not_not.mp (Nat.find_min hh hm))
    have hc : ¬agree (F (kid w n)) (F (kid v n)) := by
      unfold kid
      rw [hp]
      exact disagree _ _ _ (Nat.find_spec hh)
    have hw := (ok w n _ (ha w)).sym
    exact (tall w n).asymm (longer hc hw (by rw [heq]; exact (ok v n _ (ha v)).sym)).1
  have hc := (mk_le_of_injective inj).trans_lt small
  rw [mk_arrow, mk_bool,mk_nat,lift_id,lift_id] at hc
  exact lt_irrefl (𝔠 : Cardinal.{0}) hc

end Fan512
end
end

section
/- # Put one fan into every infinite set -/
open Set Cardinal
open scoped Classical
noncomputable section
namespace Fan512

def enum : W ≃ Set ℕ :=
  Classical.choice (Cardinal.eq.mp (by rw [mk_set_nat]; exact mk_ord_toType _))

def target (w : W) := if (enum w).Infinite then enum w else univ

lemma big (w) : (target w).Infinite := by
  unfold target; split
  · assumption
  exact infinite_univ

structure Fan where
  root : W → I
  piece : I → Set ℕ

def Fan.atKey (R : Fan) (w : W) (i : I) : Mark where
  endpt := w
  bits l := if l = w then i else R.root l
  pts := R.piece i

abbrev Past (w : W) := (Iio w) × I

lemma smallInitial {c : Cardinal.{0}} (i : c.ord.ToType) : #(Iio i) < c := by
  have he : (#c.ord.ToType).ord = Ordinal.type (fun x y : c.ord.ToType => x < y) := by
    rw [mk_ord_toType]
    exact (Ordinal.type_toType _).symm
  simpa only [mk_ord_toType] using mk_Iio_lt i he

lemma little (w : W) : #(Past w) < 𝔠 := by
  unfold Past I
  rw [mk_prod,lift_id,lift_id]
  apply mul_lt_of_lt aleph0_lt_continuum.le (smallInitial w)
  exact mk_le_aleph0.trans_lt aleph0_lt_continuum

lemma parts (d : Set ℕ) (hd : d.Infinite) :
    ∃ f : I → Set ℕ, (∀ i, f i ⊆ d ∧ (f i).Infinite) ∧
      ∀ i j, (f i ∩ f j).Infinite → i = j := by
  let g : I × ℕ → ℕ := fun a => (hd.natEmbedding d (Nat.pair (Nat.pair a.1.1 a.1.2) a.2)).val
  have inj : Function.Injective g := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨u,v⟩,w⟩ h
    have h' := (hd.natEmbedding d).injective (Subtype.ext h)
    simpa only [Nat.pair_eq_pair,Prod.mk.injEq] using h'
  refine ⟨fun i => range (fun n => g (i,n)),?_,?_⟩
  · intro i
    refine ⟨?_,infinite_range_of_injective (fun a b e => congrArg Prod.snd (inj e))⟩
    rintro _ ⟨n,rfl⟩
    exact (hd.natEmbedding d _).property
  intro i j h
  obtain ⟨x,⟨m,hm⟩,⟨n,hn⟩⟩ := h.nonempty
  exact congrArg Prod.fst (inj (hm.trans hn.symm))

def extendsPast (w : W) (F : Past w → Mark) (R : Fan) :=
  (∀ i, R.piece i ⊆ target w ∧ (R.piece i).Infinite) ∧
  (∀ i j, (R.piece i ∩ R.piece j).Infinite → i = j) ∧
  ∀ i a, hit (R.piece i) (F a) → agree (R.atKey w i) (F a)

def earlier (w : W) (P : ∀ v, v < w → Fan) (a : Past w) : Mark :=
  (P a.1 a.1.property).atKey a.1 a.2

lemma stage (w : W) (P : ∀ v, v < w → Fan) :
    ∃ R, coherent (earlier w P) → extendsPast w (earlier w P) R := by
  let F := earlier w P
  by_cases h : coherent F
  swap
  · exact ⟨⟨fun _ => (0,0),fun _ => ∅⟩,fun he => (h he).elim⟩
  obtain ⟨d,hs,hd,hc⟩ := thin (little w) _ h _ (big w)
  obtain ⟨f,hf,hin⟩ := parts d hd
  let Good (l : W) (a : Past w) := hit d (F a) ∧ l ≤ (F a).endpt
  let val (l : W) := if h' : ∃ a, Good l a then (F h'.choose).bits l else (0,0)
  refine ⟨⟨val,f⟩,fun _ => ⟨fun i => ⟨(hf i).1.trans hs,(hf i).2⟩,hin,?_⟩⟩
  intro i a ha l _ hl
  have hd' : hit d (F a) := Infinite.mono (inter_subset_inter_left _ (hf i).1) ha
  have hlt : l < w := lt_of_le_of_lt hl a.1.property
  have he : ∃ b, Good l b := ⟨a,hd',hl⟩
  change (if l = w then i else val l) = (F a).bits l
  rw [if_neg hlt.ne,show val l = _ from dif_pos he]
  exact hc _ a he.choose_spec.1 hd' l he.choose_spec.2 hl

def fan : W → Fan := (wellFounded_lt (α := W)).fix (fun w p => (stage w p).choose)

def allPast (w : W) := earlier w (fun v _ => fan v)

lemma full (w : W) : extendsPast w (allPast w) (fan w) := by
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    have h : coherent (allPast w) := by
      have sorted (a b : Past w) (h : b.1 ≤ a.1)
          (hit' : ((allPast w a).pts ∩ (allPast w b).pts).Infinite) :
          agree (allPast w a) (allPast w b) := by
        rcases h.eq_or_lt with h|h
        · have hh := ih _ a.1.property
          obtain ⟨a,i⟩ := a
          obtain ⟨b,j⟩ := b
          change b = a at h
          subst b
          have hij := hh.2.1 i j hit'
          subst j
          exact fun _ _ _ => rfl
        exact (ih _ a.1.property).2.2 a.2 (⟨b.1,h⟩,b.2) hit'
      intro a b hab
      rcases le_total b.1 a.1 with h|h
      · exact sorted a b h hab
      · exact (sorted b a h (by rwa [inter_comm])).sym
    have he : fan w = (stage w (fun v _ => fan v)).choose := by
      unfold fan
      rw [WellFounded.fix_eq]
    rw [he]
    exact (stage w _).choose_spec h

def mark (a : W × I) := (fan a.1).atKey a.1 a.2

lemma consistent : coherent mark := by
  have sorted (a b : W × I) (h : b.1 ≤ a.1) (hab : hit (mark a).pts (mark b)) :
      agree (mark a) (mark b) := by
    rcases h.eq_or_lt with h|h
    · obtain ⟨a,i⟩ := a
      obtain ⟨b,j⟩ := b
      change b = a at h
      subst b
      have hij := (full a).2.1 i j hab
      subst j
      exact fun _ _ _ => rfl
    exact (full a.1).2.2 a.2 (⟨b.1,h⟩,b.2) hab
  intro a b hab
  rcases le_total b.1 a.1 with h|h
  · exact sorted _ _ h hab
  · exact (sorted b a h (by unfold hit; rwa [inter_comm])).sym
end Fan512
end
end

section
/- # A fresh ordinal block above each proper stem -/
open Set Cardinal Branches
open scoped Classical
noncomputable section
namespace Fan512

abbrev L := (ℵ₁ : Cardinal.{0}).ord.ToType
abbrev J := Lex (L × W)

lemma above (f : ℕ → L) : ∃ j, ∀ n, f n < j := by
  have hf (n) : (Iic (f n)).Countable := by
    have h : (Iio (f n)).Countable :=
      mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp (smallInitial _))
    simpa [Set.Iio_insert] using h.insert (f n)
  have hs := countable_iUnion hf
  by_contra! h
  have he : (⋃ n, Iic (f n)) = Set.univ := eq_univ_of_forall fun j => by
    obtain ⟨n,hn⟩ := h j
    exact mem_iUnion.mpr ⟨n,hn⟩
  rw [he] at hs
  have hc := mk_le_aleph0_iff.mpr hs
  rw [mk_univ, mk_ord_toType] at hc
  exact aleph0_lt_aleph_one.not_ge hc

def w0 := enum.symm ∅
lemma pointL : Nonempty L := by
  by_contra h
  have : IsEmpty L := not_nonempty_iff.mp h
  have hu := mk_ord_toType (ℵ₁ : Cardinal.{0})
  have hz : #L = 0 := mk_eq_zero_iff.mpr inferInstance
  exact aleph0_lt_aleph_one.not_ge (hu ▸ hz.le.trans zero_le)

lemma unbounded (f : ℕ → J) : ∃ j, ∀ n, f n < j := by
  obtain ⟨l,h⟩ := above (fun n => (ofLex (f n)).1)
  exact ⟨toLex (l,w0), fun n => Prod.Lex.lt_iff.mpr (.inl (h n))⟩

lemma after (s : Stem J) (h : s.dom ≠ Set.univ) :
    ∃ l : L, ∀ i ∈ s.dom, (ofLex i).1 < l := by
  obtain ⟨j,hj⟩ := nonempty_compl.mpr h
  obtain ⟨l,hl⟩ := above (fun _ => (ofLex j).1)
  refine ⟨l,fun i hi => ?_⟩
  have hlt : i < j := lt_of_not_ge (fun hle => hj (s.low hle hi))
  exact (show (ofLex i).1 ≤ (ofLex j).1 from
    (Prod.Lex.lt_iff.mp hlt).elim (·.le) (fun h => h.1.le)).trans_lt (hl 0)

def sym (a : I) : Symbol := (a.1,{a.2})

def dom (t : Set ℕ) : Set W :=
  {w | ∃ a, (mark a).pts = t ∧ w ≤ (mark a).endpt}

def dig (t : Set ℕ) (w : W) : Symbol :=
  if h : w ∈ dom t then sym ((mark h.choose).bits w) else (0,∅)

lemma dom_mem (a) (w) (h : w ≤ a.1) : w ∈ dom (mark a).pts := ⟨a,rfl,h⟩

lemma dig_read (a) (w) (h : w ≤ a.1) : dig (mark a).pts w = sym ((mark a).bits w) := by
  let hc := dom_mem a w h
  rw [dig,dif_pos hc]
  have hi : (mark a).pts.Infinite := ((full a.1).1 a.2).2
  have hf : ((mark hc.choose).pts ∩ (mark a).pts).Infinite := by
    rw [hc.choose_spec.1,inter_self]; exact hi
  exact congrArg sym (consistent _ _ hf w hc.choose_spec.2 h)

lemma dig_eq {t u} (hu : (t ∩ u : Set ℕ).Infinite) (w) (ht : w ∈ dom t) (hw : w ∈ dom u) :
    dig t w = dig u w := by
  obtain ⟨a,rfl,ha⟩ := ht
  obtain ⟨b,rfl,hb⟩ := hw
  rw [dig_read a _ ha,dig_read b _ hb,consistent a b hu w ha hb]

def clip (d : Set J) (hd : IsLowerSet d) (g : Label J) : Stem J where
  dom := d
  low := hd
  val i := if i ∈ d then g i else (0,∅)
  zero _ h := if_neg h

def extent (l : L) (t : Set ℕ) : Set J :=
  {i | (ofLex i).1 < l ∨ (ofLex i).1 = l ∧ (ofLex i).2 ∈ dom t}

lemma down (l t) : IsLowerSet (extent l t) := by
  intro i j h hj
  unfold extent at hj ⊢
  simp only [mem_ofPred_eq] at hj ⊢
  rcases Prod.Lex.le_iff.mp h with h|⟨hx,hy⟩
  · exact .inl (h.trans_le (hj.elim (·.le) (fun e => e.1.le)))
  rcases hj with h'|⟨he,a,ha,hb⟩
  · exact .inl (hx.trans_lt h')
  exact .inr ⟨hx.trans he,a,ha,hy.trans hb⟩

def lab (s : Stem J) (l : L) (g : W → Symbol) (i : J) :=
  if (ofLex i).1 = l then g (ofLex i).2 else s.val i

def node (s : Stem J) (t : Set ℕ) : Stem J :=
  if h : s.dom ≠ Set.univ then
    let l := (after s h).choose
    clip (extent l t) (down l t) (lab s l (dig t))
  else s

lemma extnode (s : Stem J) (t : Set ℕ) : cone (node s t) ⊆ cone s := by
  unfold node
  split
  next h =>
    intro x hx i hi
    have hlt := (after s h).choose_spec i hi
    have hm : i ∈ extent (after s h).choose t := .inl hlt
    have he := hx i hm
    simp only [clip,if_pos hm,lab,if_neg hlt.ne] at he
    exact he
  exact Subset.rfl

lemma compat (s : Stem J) (t u : Set ℕ) (hu : (t ∩ u).Infinite) :
    (cone (node s t) ∩ cone (node s u)).Nonempty := by
  by_cases h : s.dom ≠ Set.univ
  swap
  · simp only [node,dif_neg h,inter_self]
    exact ⟨(s.val,0),fun _ _ => rfl⟩
  let l := (after s h).choose
  let g (i : J) := if i ∈ extent l t then lab s l (dig t) i else lab s l (dig u) i
  refine ⟨(g,0),?_,?_⟩
  · rw [node,dif_pos h]
    intro i hi
    change i ∈ extent l t at hi
    change g i = if i ∈ extent l t then lab s l (dig t) i else (0,∅)
    simp only [g,if_pos hi]
  rw [node,dif_pos h]
  intro i hi
  change i ∈ extent l u at hi
  change g i = if i ∈ extent l u then lab s l (dig u) i else (0,∅)
  rw [if_pos hi]
  unfold g
  split
  next hj =>
    unfold lab
    split
    next he =>
      exact dig_eq hu _ ((hj.resolve_left (not_lt_of_ge he.ge)).2)
        ((hi.resolve_left (not_lt_of_ge he.ge)).2)
    rfl
  rfl

end Fan512
end
end

section
/- # Realization of all fan requests -/
open Set Branches
open scoped Classical
noncomputable section
namespace Fan512

lemma witness {s : Stem J} (h : s.dom ≠ univ) (w : W) (i : I) (x : Pt J)
    (hx : x ∈ cone (node s (mark (w,i)).pts)) :
    let l := (after s h).choose
    let j := toLex (l,w)
    x ∈ cone (clip (Iio j) (isLowerSet_Iio j) (lab s l (fun k => sym ((fan w).root k)))) ∧
      x.1 j = sym i := by
  let l := (after s h).choose
  let j := toLex (l,w)
  let t := (mark (w,i)).pts
  have he (a : J) (ha : a ≤ j) : x.1 a = lab s l (dig t) a := by
    have hd : a ∈ extent l t := by
      rcases Prod.Lex.le_iff.mp ha with h|⟨hl,hw⟩
      · exact .inl h
      exact .inr ⟨hl,dom_mem (w,i) _ hw⟩
    rw [node,dif_pos h] at hx
    have ht := hx a hd
    change x.1 a = if a ∈ extent l t then lab s l (dig t) a else (0,∅) at ht
    rwa [if_pos hd] at ht
  constructor
  · intro a ha
    change a ∈ Iio j at ha
    have cv (d : Set J) (hd : IsLowerSet d) (g : Label J) (h : a ∈ d) :
        (clip d hd g).val a = g a := if_pos h
    rw [cv _ _ _ ha,he a (le_of_lt ha)]
    unfold lab
    split
    next he =>
      have ht : (ofLex a).2 < w := ((Prod.Lex.lt_iff.mp (show a < j from ha)).resolve_left
        (not_lt_of_ge he.ge)).2
      rw [show t = (mark (w,i)).pts from rfl, dig_read (w,i) _ ht.le]
      exact congrArg sym (if_neg ht.ne)
    rfl
  · change x.1 j = sym i
    rw [he j le_rfl]
    change (if l = l then dig (mark (w,i)).pts w else s.val j) = sym i
    rw [if_pos rfl,dig_read (w,i) _ le_rfl]
    exact congrArg sym (if_pos rfl)

def tree : Branches.Tree J where
  active := range (fun a => (mark a).pts)
  start := ⟨_,mem_range_self (w0,(0,0)),((full w0).1 _).2⟩
  node := node
  ext s t _ := extnode s t
  compat s t u _ _ := compat s t u
  split s h e he k := by
    let w := enum.symm e
    let l := (after s h).choose
    let j := toLex (l,w)
    have ht : target w = e := by simp [target,w,he]
    refine ⟨clip (Iio j) (isLowerSet_Iio j) (lab s l (fun r => sym ((fan w).root r))),
      j,fun i => (mark (w,k,i)).pts,rfl,?_,?_⟩
    · intro i
      refine ⟨mem_range_self (w,k,i),?_,?_⟩
      · have hs : (mark (w,k,i)).pts ⊆ e := ht ▸ ((full w).1 (k,i)).1
        rw [inter_eq_left.mpr hs]
        exact ((full w).1 (k,i)).2
      intro x hx
      obtain ⟨hm,hd⟩ := witness h w (k,i) x hx
      exact ⟨hm,congrArg Prod.fst hd⟩
    intro i u x hx y hy hxy
    have ha : sym (k,i) = sym (k,u) :=
      (witness h w (k,i) x hx).2.symm.trans (hxy.trans (witness h w (k,u) y hy).2)
    simpa [sym] using ha

theorem exists_tree : ∃ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J),
    Nonempty J ∧ (∀ f : ℕ → J, ∃ j, ∀ n, f n < j) ∧ Nonempty (Branches.Tree J) := by
  obtain ⟨a⟩ := pointL
  exact ⟨J,inferInstance,inferInstance,⟨toLex (a,w0)⟩,unbounded,⟨tree⟩⟩

end Fan512
end
end

theorem OMA.solution : type_of% @OMA.S_mo_512896.main := by
  obtain ⟨J,o,h,w,b,⟨T⟩⟩ := Fan512.exists_tree
  exact Branches.counterexample b T
