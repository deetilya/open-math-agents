/-
SPDX-License-Identifier: Apache-2.0
Proof from @zxcipo753 (PR #246017, commit d7035fb891ad9663feb052c2a72edf0b69ffa26d).
Source: https://github.com/lefttosolve2/open-math-agents/blob/d7035fb891ad9663feb052c2a72edf0b69ffa26d/proofs/TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.lean
Changes: added source attribution and normalized line endings.
-/

import FormalConjectures.Wikipedia.TotalColoringConjecture

-- Problem: Molloy-Reed (1998): chi''(G) <= Delta(G) + C for an absolute constant C.
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/TotalColoringConjecture.lean:91 (declaration TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed)
-- Credit: @zxcipo753

/-!
Deterministic additive-six total colouring proof for all finite simple graphs:
a Vizing edge colouring gives a `Δ + 1` seed, and a finite transport/pseudoforest
rebalancing argument avoids arbitrary single forbidden vertex labels in five
additional colours, yielding `χ''(G) ≤ Δ(G) + 6` for every finite simple graph `G`.
-/

namespace AdditiveFiveTotal

-- === Counting ===
namespace Counting
def total (w : Fin n → Nat) := ((List.finRange n).map w).sum

theorem total_congr {a b : Fin n → Nat} (h : ∀ i, a i = b i) : total a = total b := by
  rw [funext h]

private theorem sum_const (l : List α) (k : Nat) : (l.map (fun _ => k)).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons i l ih => simp [Nat.succ_mul, Nat.add_comm]

theorem total_zero : total (fun _ : Fin n => 0) = 0 := by simp [total]

theorem total_one : total (fun _ : Fin n => 1) = n := by simp [total]

theorem total_add (a b : Fin n → Nat) : total (fun i => a i + b i) = total a + total b := by
  unfold total
  induction List.finRange n with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons] at *; omega

theorem total_mono {a b : Fin n → Nat} (h : ∀ i, a i ≤ b i) : total a ≤ total b := by
  unfold total
  induction List.finRange n with
  | nil => simp
  | cons i _ ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h i) ih

theorem total_comm (w : Fin n → Fin m → Nat) :
    total (fun i => total (w i)) = total (fun j => total (fun i => w i j)) := by
  unfold total
  induction List.finRange n with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    exact (total_add (w i) (fun j => (l.map (fun a => w a j)).sum)).symm

noncomputable def card (p : Fin n → Prop) := by
  classical exact total (fun i => if p i then 1 else 0)

theorem card_congr {p q : Fin n → Prop} (h : ∀ i, p i ↔ q i) : card p = card q := by
  rw [funext fun i => propext (h i)]

theorem card_mono {p q : Fin n → Prop} (h : ∀ i, p i → q i) : card p ≤ card q := by
  classical unfold card; apply total_mono; intro i; by_cases hp : p i <;> simp_all

theorem card_true : card (fun _ : Fin n => True) = n := by simp [card, total_one]
theorem card_false : card (fun _ : Fin n => False) = 0 := by simp [card, total_zero]

theorem card_eq (a : Fin n) : card (fun i => i = a) = 1 := by
  classical
  have h := List.nodup_finRange n
  have mem := List.mem_finRange a
  unfold card total
  generalize List.finRange n = l at h mem ⊢
  induction l with
  | nil => simp at mem
  | cons i l ih =>
    simp only [List.nodup_cons] at h
    simp only [List.mem_cons] at mem
    by_cases hi : i = a
    · subst i
      have : l.map (fun j => @ite Nat (j = a) (Classical.propDecidable _) 1 0) = l.map (fun _ => 0) := by
        apply List.map_congr_left; intro j hj; have : j ≠ a := fun eq => h.1 (eq ▸ hj)
        simp [this]
      have hz := congrArg List.sum this
      simp only [sum_const, Nat.mul_zero] at hz
      simpa using hz
    · simp [hi, ih h.2 (mem.resolve_left (Ne.symm hi))]

theorem card_add {p q : Fin n → Prop} (h : ∀ i, p i → q i → False) :
    card (fun i => p i ∨ q i) = card p + card q := by
  classical unfold card; rw [← total_add]; apply total_congr
  intro i; by_cases hp : p i <;> by_cases hq : q i <;> simp_all

theorem card_split (p q : Fin n → Prop) :
    card p = card (fun i => p i ∧ q i) + card (fun i => p i ∧ ¬q i) := by
  rw [← card_add (fun _ a b => b.2 a.2)]; apply card_congr; grind

theorem card_single {p : Fin n → Prop} (h : ∀ i j, p i → p j → i = j) : card p ≤ 1 := by
  classical
  by_cases he : ∃ i, p i
  · obtain ⟨i, hi⟩ := he
    have hle := card_mono fun j hj => h j i hj hi
    rw [card_eq] at hle; exact hle
  · rw [card_congr (q := fun _ => False) (by grind), card_false]; decide

theorem card_pos {p : Fin n → Prop} : 0 < card p ↔ ∃ i, p i := by
  classical constructor
  · intro h; apply Classical.byContradiction; intro hn
    rw [card_congr (q := fun _ => False) (by grind), card_false] at h; omega
  · rintro ⟨i, hi⟩; have h := card_mono (p := fun j => j = i) (q := p) (by grind)
    rw [card_eq] at h; omega

theorem card_fibers (R : Fin n → Fin m → Prop) :
    total (fun i => card (R i)) = total (fun j => card (fun i => R i j)) := by
  classical exact total_comm _

theorem card_image_bound {R : Fin n → Fin m → Prop} {p : Fin n → Prop} {q : Fin m → Prop}
    (ex : ∀ i, p i → ∃ j, R i j ∧ q j)
    (inj : ∀ j i k, R i j → R k j → i = k) : card p ≤ card q := by
  classical
  let T i j := R i j ∧ q j
  calc
    card p ≤ total (fun i => card (T i)) := by
      apply total_mono; intro i; by_cases hp : p i
      · simp [hp]; exact card_pos.mpr (ex i hp)
      · simp [hp]
    _ = _ := card_fibers T
    _ ≤ card q := by
      apply total_mono; intro j; by_cases hq : q j
      · simp [hq]; exact card_single fun i k hi hk => inj j i k hi.1 hk.1
      · simp [hq]; rw [card_congr (q := fun _ => False) (by simp [T,hq]), card_false]

end Counting

-- === Bounds ===
namespace Counting
theorem card_bound (p : Fin n → Prop) : card p ≤ n := by
  simpa only [card_true] using card_mono (p := p) (q := fun _ => True) (fun _ _ => trivial)

theorem card_union_le (p q : Fin n → Prop) :
    card (fun i => p i ∨ q i) ≤ card p + card q := by
  have h := card_split (fun i => p i ∨ q i) p
  have h₁ := card_mono (p := fun i => (p i ∨ q i) ∧ p i) (q := p) (by grind)
  have h₂ := card_mono (p := fun i => (p i ∨ q i) ∧ ¬p i) (q := q) (by grind)
  omega

theorem card_insert {p : Fin n → Prop} (ha : ¬p a) :
    card (fun i => p i ∨ i = a) = card p + 1 := by
  rw [card_add (by grind), card_eq]

theorem card_remove {p : Fin n → Prop} (ha : p a) :
    card (fun i => p i ∧ i ≠ a) + 1 = card p := by
  rw [← card_insert (p := fun i => p i ∧ i ≠ a) (a := a) (by simp)]
  apply card_congr; grind

theorem card_filter_le (p q : Fin n → Prop) : card (fun i => p i ∧ q i) ≤ card p :=
  card_mono fun _ h => h.1

theorem missing {p : Fin n → Prop} (h : card p < n) : ∃ i, ¬ p i := by
  apply Classical.byContradiction; intro hn
  have := card_congr (p := p) (q := fun _ => True) (by grind)
  rw [card_true] at this; omega

theorem card_union_single_le {p q : Fin n → Prop} (h : ∀ i, q i → p i ∨ i = a) :
    card q ≤ card p + 1 := by
  have h₁ := card_mono h
  have h₂ := card_union_le p (fun i => i = a)
  rw [card_eq] at h₂; omega

/-- Substitute one element in a bounded set. -/
theorem card_replace_le {p q : Fin n → Prop} (hb : p b)
    (h : ∀ i, q i → (p i ∧ i ≠ b) ∨ i = a) : card q ≤ card p := by
  have := card_union_single_le h; have := card_remove hb; omega

end Counting

-- === Search ===
namespace Coloring
open Counting

/-- Each reached head lists two pivots. Ownership makes lists at different heads disjoint. -/
private theorem outside {H U : Fin n → Prop} {C : Fin n → Fin n → Prop}
    (size : card U < card H + card H)
    (many : ∀ h, H h → 2 ≤ card (C h))
    (unique : ∀ u h k, C h u → C k u → h = k) :
    ∃ h u, H h ∧ C h u ∧ ¬U u := by
  classical
  apply Classical.byContradiction; intro no
  let T h u := H h ∧ C h u
  have left : card H + card H ≤ total (fun h => card (T h)) := by
    change total _ + total _ ≤ total _; rw [← total_add]; apply total_mono
    intro h; by_cases hh : H h
    · simp [hh]; simpa [T, hh] using many h hh
    · simp [hh]
  have right : total (fun u => card (fun h => T h u)) ≤ card U := by
    apply total_mono; intro u; by_cases hu : U u
    · simp [hu]; exact card_single fun h k a b => unique u h k a.2 b.2
    · simp [hu]; rw [card_congr (q := fun _ => False) (by dsimp [T]; grind), card_false]
  rw [card_fibers T] at left; omega

/-- Alternating search in a frozen matching. Each head may carry its own live
partial coloring, encoded by `Reach`. The recorded vertices contain whole matched pairs. -/
theorem matching_search {M P : Fin n → Fin n → Prop} {Goal : Prop}
    (sym : ∀ {u x}, M u x → M x u)
    (mate : ∀ {u x y}, M u x → M u y → x = y)
    (owner : ∀ {h k u}, P h u → P k u → h = k)
    (Reach : (Fin n → Prop) → Fin n → Prop)
    (weaken : ∀ {U W h}, (∀ i, U i → W i) → Reach U h → Reach W h)
    (advance : ∀ U h, U h → (∀ {i j}, U i → M i j → U j) → Reach U h → Goal ∨ ∃ C : Fin n → Prop,
      2 ≤ card C ∧ (∀ u, C u → P h u) ∧
      ∀ u, C u → ¬U u → Goal ∨ ∃ x, M u x ∧ Reach (fun i => U i ∨ i = u ∨ i = x) x)
    (s : Fin n) (free : ∀ x, ¬ M s x) (root : Reach (fun i => i = s) s) : Goal := by
  classical
  apply Classical.byContradiction; intro no
  let rec grow (H U : Fin n → Prop) (sub : ∀ i, H i → U i)
      (closed : ∀ {i j}, U i → M i j → U j) (states : ∀ i, H i → Reach U i)
      (size : card U < card H + card H) : False := by
    let C h u := P h u ∧ (¬U u → ∃ x, M u x ∧ Reach (fun i => U i ∨ i = u ∨ i = x) x)
    have many h (hh : H h) : 2 ≤ card (C h) := by
      obtain ⟨D, hd, hp, hs⟩ := (advance U h (sub h hh) closed (states h hh)).resolve_left no
      exact Nat.le_trans hd (card_mono fun u hu => ⟨hp u hu, fun fresh =>
        (hs u hu fresh).resolve_left no⟩)
    obtain ⟨h, u, _, hu, fresh⟩ := outside size many (fun _ _ _ a b => owner a.1 b.1)
    obtain ⟨x, mx, hx⟩ := hu.2 fresh
    have fx : ¬U x := fun a => fresh (closed a (sym mx))
    have fh : ¬H x := fun a => fx (sub _ a)
    let W i := U i ∨ i = u ∨ i = x
    have hsize := card_insert fh
    have uSize := card_insert fresh
    have stepSize : card W ≤ card (fun i => U i ∨ i = u) + 1 :=
      card_union_single_le (a := x) (by dsimp [W]; grind only)
    have inc : card U < card W := by
      have := card_mono (p := fun i => U i ∨ i = u) (q := W) (by dsimp [W]; grind); omega
    apply grow (fun i => H i ∨ i = x) W
    · intro i hi; rcases hi with a | rfl; exact .inl (sub _ a); exact .inr (.inr rfl)
    · intro i j hi mij; rcases hi with a | rfl | rfl
      · exact .inl (closed a mij)
      · exact .inr (.inr (mate mij mx))
      · exact .inr (.inl (mate mij (sym mx)))
    · intro i hi; rcases hi with a | rfl
      · exact weaken (fun _ hU => Or.inl hU) (states i a)
      · exact hx
    · omega
  termination_by n - card U
  decreasing_by change n - card W < n - card U; have := card_bound W; omega
  exact grow (fun i => i = s) (fun i => i = s) (fun _ a => a)
    (by intro i j hi hij; subst i; exact False.elim (free j hij))
    (by intro i hi; subst i; exact root) (by rw [card_eq]; decide)

end Coloring

-- === MainSpec ===
/-- A finite loopless multigraph. Parallel edges have distinct indices. -/
structure LooplessMultigraph (n m : Nat) where
  ep1 : Fin m → Fin n
  ep2 : Fin m → Fin n
  loopless : ∀ e, ep1 e ≠ ep2 e

def incident (G : LooplessMultigraph n m) (v : Fin n) (e : Fin m) : Prop :=
  G.ep1 e = v ∨ G.ep2 e = v

instance (G : LooplessMultigraph n m) (v : Fin n) (e : Fin m) : Decidable (incident G v e) :=
  inferInstanceAs (Decidable (_ ∨ _))

def degree (G : LooplessMultigraph n m) (v : Fin n) : Nat :=
  ((List.finRange m).filter fun e => decide (incident G v e)).length

def ProperEdgeColoring (G : LooplessMultigraph n m) (φ : Fin m → Fin q) : Prop :=
  ∀ e₁ e₂, e₁ ≠ e₂ →
    (G.ep1 e₁ = G.ep1 e₂ ∨ G.ep1 e₁ = G.ep2 e₂ ∨
     G.ep2 e₁ = G.ep1 e₂ ∨ G.ep2 e₁ = G.ep2 e₂) → φ e₁ ≠ φ e₂

def ProperVertexColoring (G : LooplessMultigraph n m) (f : Fin n → Fin q) : Prop :=
  ∀ e, f (G.ep1 e) ≠ f (G.ep2 e)

def AvoidsVertexLabels (G : LooplessMultigraph n m) (f : Fin n → Fin q)
    (ψ : Fin m → Fin q) : Prop :=
  ∀ e, ψ e ≠ f (G.ep1 e) ∧ ψ e ≠ f (G.ep2 e)

def IsSimple (G : LooplessMultigraph n m) : Prop :=
  ∀ e b, incident G (G.ep1 e) b → incident G (G.ep2 e) b → e = b

-- === Multigraph ===
namespace Coloring
open Counting

abbrev V (n : Nat) := Fin n
abbrev E (m : Nat) := Fin m

variable {G : LooplessMultigraph n m}

def other (G : LooplessMultigraph n m) (e : E m) (u : V n) :=
  if G.ep1 e = u then G.ep2 e else G.ep1 e

theorem ends (hu : incident G u e) :
    (G.ep1 e = u ∧ G.ep2 e = other G e u) ∨
    (G.ep2 e = u ∧ G.ep1 e = other G e u) := by
  unfold incident at hu; unfold other; split <;> grind

theorem incidence (hu : incident G u e) : incident G v e ↔ v = u ∨ v = other G e u := by
  have := ends hu; unfold incident; grind

theorem other_ne (hu : incident G u e) : other G e u ≠ u := by
  have := ends hu; have := G.loopless e; grind

theorem color_inj (hp : ProperEdgeColoring G φ) (he : incident G v e)
    (hb : incident G v b) (h : φ e = φ b) : e = b := by
  unfold ProperEdgeColoring at hp; unfold incident at *; grind

theorem coloring_of_inj {φ : Fin m → Fin q}
    (h : ∀ v e b, incident G v e → incident G v b → φ e = φ b → e = b) :
    ProperEdgeColoring G φ := by
  intro e b ne adj eq
  have h₁ := h (G.ep1 e) e b; have h₂ := h (G.ep2 e) e b
  unfold incident at h₁ h₂; grind

theorem degree_card (G : LooplessMultigraph n m) (v : V n) :
    degree G v = card (incident G v) := by
  classical unfold degree card total
  induction List.finRange m with
  | nil => simp
  | cons e l ih => by_cases he : incident G v e <;> simp [he, ih, Nat.add_comm]

theorem degree_le_seed {φ : Fin m → Fin r} (hp : ProperEdgeColoring G φ) (v : V n) :
    degree G v ≤ r := by
  -- The color of an incident edge injects the star into the seed palette.
  rw [degree_card, ← card_true (n := r)]
  apply card_image_bound (R := fun e (c : Fin r) => incident G v e ∧ φ e = c)
  · intro e he; exact ⟨φ e, ⟨he, rfl⟩, trivial⟩
  · intro c e b he hb; exact color_inj hp he.1 hb.1 (he.2.trans hb.2.symm)

end Coloring

-- === PartialState ===
namespace Coloring
open Counting

/-- Seed conflicts wait in `held` until admitted to the bounded blank graph.
Both kinds of uncolored edge have an owner. An owner always has a seed-palette
vertex label, even when the two endpoints have the same prescribed label. -/
inductive Mark (n r : Nat)
  | ink (c : Fin r)
  | blank (u : V n)
  | held (u : V n)
  deriving DecidableEq

abbrev State (n m r : Nat) := E m → Mark n r

def Owned (s : Mark n r) (u : V n) := s = .blank u ∨ s = .held u
def Pending (S : State n m r) (e : E m) := ∃ u, S e = .held u

def Incoming (G : LooplessMultigraph n m) (S : State n m r) (h u : V n) :=
  ∃ e, S e = .blank u ∧ other G e u = h

def Used (G : LooplessMultigraph n m) (S : State n m r) (v : V n) (c : Fin r) :=
  ∃ e, incident G v e ∧ S e = .ink c

structure Legal (G : LooplessMultigraph n m) (f : V n → Nat) (S : State n m r) : Prop where
  owner : ∀ e u, Owned (S e) u → incident G u e ∧ f u < r
  uniqueOwner : ∀ e b u, Owned (S e) u → Owned (S b) u → e = b
  avoids : ∀ e c v, S e = .ink c → incident G v e → c.val ≠ f v
  matching : ∀ e b c v, S e = .ink c → S b = .ink c → incident G v e → incident G v b → e = b

noncomputable def labelCount (f : V n → Nat) (I : V n → Prop) (a : Nat) :=
  card (fun u => I u ∧ f u = a)

structure Bounded (G : LooplessMultigraph n m) (f : V n → Nat) (S : State n m r) : Prop where
  load : ∀ h, card (Incoming G S h) ≤ 4
  labels : ∀ h a, labelCount f (Incoming G S h) a ≤ 2

theorem incoming_unique (L : Legal G f S) (h₁ : Incoming G S v u) (h₂ : Incoming G S w u) :
    v = w := by
  obtain ⟨e, he, hv⟩ := h₁; obtain ⟨b, hb, hw⟩ := h₂
  have := L.uniqueOwner e b u (.inl he) (.inl hb); grind

theorem incoming_inc (L : Legal G f S) (he : S e = .blank u) : incident G (other G e u) e :=
  (incidence (L.owner e u (.inl he)).1).mpr (.inr rfl)

theorem initial (G : LooplessMultigraph n m) (f : V n → Nat) (φ : E m → Fin r)
    (hp : ProperEdgeColoring G φ) : ∃ S : State n m r, Legal G f S ∧ Bounded G f S := by
  let S : State n m r := fun e =>
    if (φ e).val = f (G.ep1 e) then .held (G.ep1 e)
    else if (φ e).val = f (G.ep2 e) then .held (G.ep2 e) else .ink (φ e)
  have own e u (h : Owned (S e) u) : incident G u e ∧ f u = (φ e).val := by
    unfold Owned S at h; unfold incident; by_cases h₁ : (φ e).val = f (G.ep1 e) <;> by_cases h₂ : (φ e).val = f (G.ep2 e) <;> simp [h₁,h₂] at h <;> grind
  have ink e c (h : S e = .ink c) :
      φ e = c ∧ (φ e).val ≠ f (G.ep1 e) ∧ (φ e).val ≠ f (G.ep2 e) := by
    unfold S at h; split at h <;> (try split at h) <;> grind
  have noArc v u : ¬ Incoming G S v u := by
    rintro ⟨e, he, _⟩; unfold S at he; split at he <;> (try split at he) <;> contradiction
  refine ⟨S, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro e u h; have a := own e u h; exact ⟨a.1, a.2 ▸ (φ e).isLt⟩
  · intro e b u he hb; have a := own e u he; have z := own b u hb
    exact color_inj hp a.1 z.1 (Fin.ext (a.2.symm.trans z.2))
  · intro e c v he hv; have := ink e c he; unfold incident at hv; grind
  · intro e b c v he hb hv hw
    exact color_inj hp hv hw ((ink e c he).1.trans (ink b c hb).1.symm)
  · intro h; rw [card_congr (q := fun _ => False) (by grind), card_false]; decide
  · intro h a; unfold labelCount
    rw [card_congr (q := fun _ => False) (by grind), card_false]; decide

end Coloring

-- === Slots ===
namespace Coloring
open Counting

variable {G : LooplessMultigraph n m} {S : State n m r} {f : V n → Nat}

def Room (f : V n → Nat) (I : V n → Prop) (t : V n) :=
  card I < 4 ∧ labelCount f I (f t) < 2

/-- A waiting edge and at least two incoming blanks exclude three distinct
edges from the colored part of the star. This pays for both forbidden labels. -/
theorem helper_color (L : Legal G f S) (deg : degree G h ≤ r)
    (waits : S e = .held t) (head : other G e t = h)
    (full : ¬Room f (Incoming G S h) t) :
    ∃ c : Fin r, ¬Used G S h c ∧ c.val ≠ f h ∧ c.val ≠ f t := by
  classical
  let I := Incoming G S h
  let K b := incident G h b ∧ ∃ c, S b = .ink c
  let B b := incident G h b ∧ ¬∃ c, S b = .ink c
  have load : 2 ≤ card I := by
    have := card_filter_le I (fun u => f u = f t)
    change ¬(card I < 4 ∧ card (fun u => I u ∧ f u = f t) < 2) at full
    omega
  have usedBound : card (Used G S h) ≤ card K := by
    apply card_image_bound (R := fun c b => S b = .ink c)
    · rintro c ⟨b, hv, hb⟩; exact ⟨b, hb, hv, c, hb⟩
    · grind
  have blanks : card I ≤ card (fun b => B b ∧ b ≠ e) := by
    apply card_image_bound (R := fun u b => S b = .blank u)
    · rintro u ⟨b,hb,hx⟩
      have hv := incoming_inc L hb
      refine ⟨b,hb,⟨hx ▸ hv, ?_⟩, ?_⟩ <;> grind
    · grind
  have he : B e := by
    have hv := (incidence (L.owner e t (.inr waits)).1).mpr (Or.inr head.symm)
    exact ⟨hv, by grind⟩
  have hrem := card_remove he
  have sum := card_split (incident G h) (fun b => ∃ c, S b = .ink c)
  change card (incident G h) = card K + card B at sum
  rw [degree_card] at deg
  let F (a : Nat) := fun c : Fin r => c.val = a
  have one a : card (F a) ≤ 1 := card_single (by intro i j hi hj; exact Fin.ext (hi.trans hj.symm))
  have h₁ := card_union_le (Used G S h) (fun c => F (f h) c ∨ F (f t) c)
  have h₂ := card_union_le (F (f h)) (F (f t))
  have h₃ := one (f h); have h₄ := one (f t)
  obtain ⟨c,hc⟩ := missing (p := fun c => Used G S h c ∨ F (f h) c ∨ F (f t) c) (by omega)
  exact ⟨c,fun a => hc (.inl a),fun a => hc (.inr (.inl a)),fun a => hc (.inr (.inr a))⟩

/-- A pivot either departs with the arriving label or that label has spare capacity. -/
theorem pivots {I : V n → Prop} (B : ∀ a, labelCount f I a ≤ 2)
    (full : ¬Room f I t) (diff : f t ≠ c) :
    ∃ C : V n → Prop, 2 ≤ card C ∧ ∀ u, C u →
      I u ∧ f u ≠ c ∧ (f u = f t ∨ labelCount f I (f t) < 2) := by
  by_cases sat : 2 ≤ labelCount f I (f t)
  · exact ⟨fun u => I u ∧ f u = f t, sat, fun _ a => ⟨a.1, a.2 ▸ diff, .inl a.2⟩⟩
  · have load : 4 ≤ card I := by unfold Room at full; omega
    have count := card_split I (fun u => f u = c)
    change card I = card (fun u => I u ∧ f u = c) + card (fun u => I u ∧ f u ≠ c) at count
    have bound := B c; unfold labelCount at bound
    have hc : 2 ≤ card (fun u => I u ∧ f u ≠ c) := by omega
    exact ⟨fun u => I u ∧ f u ≠ c, hc, fun _ a => ⟨a.1,a.2,.inr (by omega)⟩⟩

/-- Bounds at a head after putting the waiting edge in the pivot's slot. -/
theorem replace_bounds {I J : V n → Prop} (load : card I ≤ 4)
    (labels : ∀ a, labelCount f I a ≤ 2) (hu : I u)
    (policy : f u = f t ∨ labelCount f I (f t) < 2)
    (changed : ∀ j, J j → (I j ∧ j ≠ u) ∨ j = t) :
    card J ≤ 4 ∧ ∀ a, labelCount f J a ≤ 2 := by
  constructor
  · exact Nat.le_trans (card_replace_le hu changed) load
  intro a
  by_cases ha : a = f t
  · subst a
    rcases policy with eq | spare
    · apply Nat.le_trans _ (labels (f t))
      exact card_replace_le (a := t) (p := fun j => I j ∧ f j = f t) ⟨hu,eq⟩ (by grind)
    · have := card_union_single_le (p := fun j => I j ∧ f j = f t)
        (q := fun j => J j ∧ f j = f t) (a := t) (by grind)
      unfold labelCount at *; omega
  · apply Nat.le_trans _ (labels a)
    exact card_mono (by intro j hj; obtain ⟨hj,eq⟩ := hj; have := changed j hj; grind)

end Coloring

-- === Kicks ===
namespace Coloring
open Counting

variable {G : LooplessMultigraph n m} {f : V n → Nat} {S : State n m r}

def shift (G : LooplessMultigraph n m) (S : State n m r)
    (e b : E m) (t u : V n) (c : Fin r) : State n m r := fun j =>
  if j = e then .blank t
  else if j = b then .ink c
  else if S j = .ink c ∧ incident G u j then .held u else S j

section
variable {e b : E m} {t u : V n} {c : Fin r}
variable (we : S e = .held t) (bu : S b = .blank u)
include we bu

theorem shift_ink : (shift G S e b t u c) j = .ink a ↔
    (j = b ∧ a = c) ∨ (S j = .ink a ∧ ¬(a = c ∧ incident G u j)) := by
  unfold shift; split <;> (try split) <;> (try split) <;> grind

omit bu in
theorem shift_blank : (shift G S e b t u c) j = .blank v ↔
    (j = e ∧ v = t) ∨ (S j = .blank v ∧ j ≠ b) := by
  unfold shift; split <;> (try split) <;> (try split) <;> grind

theorem shift_held : (shift G S e b t u c) j = .held v ↔
    (S j = .held v ∧ j ≠ e) ∨ (S j = .ink c ∧ incident G u j ∧ v = u) := by
  unfold shift; split <;> (try split) <;> (try split) <;> grind

theorem shift_owned : Owned ((shift G S e b t u c) j) v ↔
    (Owned (S j) v ∧ j ≠ b) ∨ (S j = .ink c ∧ incident G u j ∧ v = u) := by
  unfold Owned; rw [shift_blank (G := G) we, shift_held (G := G) we bu]; grind

theorem shift_legal (L : Legal G f S) (h : other G b u = v)
    (free : ¬Used G S v c) (du : c.val ≠ f u) (dv : c.val ≠ f v) : Legal G f (shift G S e b t u c) := by
  have ub := (L.owner b u (.inl bu)).1
  have vb (a : V n) := incidence (v := a) ub
  have hits (j : E m) (hj : S j = .ink c) (miss : ¬incident G u j)
      (a : V n) (hab : incident G a b) (haj : incident G a j) : False := by
    rcases (vb _).mp hab with rfl | eq
    · exact miss haj
    · have eq' := eq.trans h; exact free ⟨j,eq' ▸ haj,hj⟩
  constructor
  · intro j z hj; rcases (shift_owned we bu).mp hj with a | ⟨_,hu,rfl⟩
    · exact L.owner _ _ a.1
    · exact ⟨hu,(L.owner b _ (.inl bu)).2⟩
  · intro j k z hj hk
    rcases (shift_owned we bu).mp hj with ⟨aj,nj⟩ | ⟨ij,hj,rfl⟩ <;>
      rcases (shift_owned we bu).mp hk with ⟨ak,nk⟩ | ⟨ik,hk,eq⟩
    · exact L.uniqueOwner _ _ _ aj ak
    · subst z; exact False.elim (nj (L.uniqueOwner _ _ _ aj (.inl bu)))
    · exact False.elim (nk (L.uniqueOwner _ _ _ ak (.inl bu)))
    · exact L.matching _ _ _ _ ij ik hj hk
  · intro j a z hj hz; rcases (shift_ink we bu).mp hj with ⟨rfl,rfl⟩ | ⟨ij,_⟩
    · have := (vb _).mp hz; grind
    · exact L.avoids _ _ _ ij hz
  · intro j k a z hj hk hz hw
    rcases (shift_ink we bu).mp hj with ⟨rfl,rfl⟩ | ⟨ij,nj⟩ <;>
      rcases (shift_ink we bu).mp hk with ⟨eq,ec⟩ | ⟨ik,nk⟩
    · exact eq.symm
    · exact False.elim (hits _ ik (fun hu => nk ⟨rfl,hu⟩) _ hz hw)
    · subst k; subst a; exact False.elim (hits _ ij (fun hu => nj ⟨rfl,hu⟩) _ hw hz)
    · exact L.matching _ _ _ _ ij ik hz hw

theorem shift_incoming (L : Legal G f S) (eh : other G e t = h) (bh : other G b u = h) :
    Incoming G (shift G S e b t u c) v z ↔ (v = h ∧ z = t) ∨ (Incoming G S v z ∧ z ≠ u) := by
  constructor
  · rintro ⟨j,hj,head⟩; rcases (shift_blank we).mp hj with ⟨rfl,rfl⟩ | ⟨old,ne⟩
    · exact .inl ⟨head.symm.trans eh,rfl⟩
    · exact .inr ⟨⟨j,old,head⟩,fun eq => ne (L.uniqueOwner _ _ _ (.inl old) (.inl (eq ▸ bu)))⟩
  · rintro (⟨rfl,rfl⟩ | ⟨⟨j,hj,hh⟩,ne⟩)
    · exact ⟨e,(shift_blank we).mpr (.inl ⟨rfl,rfl⟩),eh⟩
    · exact ⟨j,(shift_blank we).mpr (.inr ⟨hj,by grind⟩),hh⟩

theorem shift_bounded (L : Legal G f S) (B : Bounded G f S)
    (eh : other G e t = h) (bh : other G b u = h)
    (policy : f u = f t ∨ labelCount f (Incoming G S h) (f t) < 2) : Bounded G f (shift G S e b t u c) := by
  have atHead := replace_bounds (B.load h) (B.labels h) (show Incoming G S h u from ⟨b,bu,bh⟩)
    policy (J := Incoming G (shift G S e b t u c) h) (by intro j hj; have := (shift_incoming we bu L eh bh).mp hj; grind only)
  have subset v (ne : v ≠ h) j (hj : Incoming G (shift G S e b t u c) v j) : Incoming G S v j := by
    have := (shift_incoming we bu L eh bh).mp hj; grind only
  constructor
  · intro v; by_cases eq : v = h
    · exact eq ▸ atHead.1
    · exact Nat.le_trans (card_mono (subset v eq)) (B.load v)
  · intro v a; by_cases eq : v = h
    · exact eq ▸ atHead.2 a
    · apply Nat.le_trans _ (B.labels v a)
      exact card_mono fun j hj => ⟨subset _ eq j hj.1,hj.2⟩
end

end Coloring

-- === Admission ===
namespace Coloring
open Counting
variable {G : LooplessMultigraph n m} {f : V n → Nat} {S : State n m r}

theorem admit_waiting_edge (L : Legal G f S) (B : Bounded G f S) (we : S e = .held t)
    (head : other G e t = h) (room : Room f (Incoming G S h) t) :
    ∃ N : State n m r, Legal G f N ∧ Bounded G f N ∧
      ∀ j, Pending N j ↔ Pending S j ∧ j ≠ e := by
  let N : State n m r := fun j => if j = e then .blank t else S j
  have ink j c (hj : N j = .ink c) : S j = .ink c := by unfold N at hj; split at hj <;> grind
  have own j u (hj : Owned (N j) u) : Owned (S j) u := by
    unfold Owned N at *; split at hj <;> grind
  have inc v z (hz : Incoming G N v z) : Incoming G S v z ∨ (v = h ∧ z = t) := by
    obtain ⟨j,hj,hv⟩ := hz; unfold N at hj; split at hj
    · right; grind
    · exact .inl ⟨j,hj,hv⟩
  refine ⟨N, ⟨fun _ _ hj => L.owner _ _ (own _ _ hj),
    fun _ _ _ hj hk => L.uniqueOwner _ _ _ (own _ _ hj) (own _ _ hk),
    fun _ _ _ hj => L.avoids _ _ _ (ink _ _ hj),
    fun _ _ _ _ hj hk => L.matching _ _ _ _ (ink _ _ hj) (ink _ _ hk)⟩, ⟨?_,?_⟩, ?_⟩
  · intro v; by_cases eq : v = h
    · subst v; have bound := card_union_single_le (a := t) (by
        intro z (hz : Incoming G N h z); have := inc h z hz
        exact this.imp_right And.right)
      have := room.1; omega
    · exact Nat.le_trans (card_mono fun z hz => (inc v z hz).resolve_right (fun a => eq a.1)) (B.load v)
  · intro v a; by_cases eq : v = h ∧ a = f t
    · obtain ⟨rfl,rfl⟩ := eq
      have bound := card_union_single_le (a := t) (p := fun z => Incoming G S v z ∧ f z = f t)
        (q := fun z => Incoming G N v z ∧ f z = f t) (by grind)
      have := room.2; unfold labelCount at *; omega
    · apply Nat.le_trans _ (B.labels v a)
      exact card_mono (by intro z hz; obtain ⟨hz,ha⟩ := hz; have := inc v z hz; grind)
  · intro j; unfold Pending N; by_cases eq : j = e <;> simp [eq]

end Coloring

-- === TransportLemma ===
namespace Coloring
open Counting

variable {G : LooplessMultigraph n m} {f : V n → Nat} {F S : State n m r}

/-- Edges in one color form a matching, even in the presence of parallel edges. -/
def Paired (G : LooplessMultigraph n m) (F : State n m r) (c : Fin r) (u x : V n) :=
  ∃ j, F j = .ink c ∧ incident G u j ∧ other G j u = x

theorem pair_sym (p : Paired G F c u x) : Paired G F c x u := by
  obtain ⟨j,hj,hu,hx⟩ := p
  have hv := (incidence hu).mpr (Or.inr hx.symm)
  have hne := other_ne hu
  have := (incidence hv).mp hu
  exact ⟨j,hj,hv,by grind only⟩

theorem pair_functional (L : Legal G f F) (px : Paired G F c u x) (py : Paired G F c u y) :
    x = y := by
  obtain ⟨j,hj,hu,hh⟩ := px; obtain ⟨k,hk,ku,kh⟩ := py
  have := L.matching j k c u hj hk hu ku; grind only

/-- The waiting edge is the only pending edge outside the fixed background D.
At a fresh vertex the helper matching agrees with the frozen matching. -/
private structure Packet (G : LooplessMultigraph n m) (f : V n → Nat) (F : State n m r)
    (c : Fin r) (D : E m → Prop) (U : V n → Prop) (h : V n) where
  live : State n m r
  edge : E m
  tail : V n
  legal : Legal G f live
  bounded : Bounded G f live
  holds : live edge = .held tail
  head : other G edge tail = h
  active : ¬D edge
  rest : ∀ j, Pending live j ↔ D j ∨ j = edge
  free : ¬Used G live h c
  headLabel : c.val ≠ f h
  tailLabel : c.val ≠ f tail
  incoming : ∀ v, v = h ∨ ¬U v → ∀ z, Incoming G live v z → Incoming G F v z
  frozen : ∀ v, ¬U v → ∀ j, incident G v j → (live j = .ink c ↔ F j = .ink c)

/-- Process seed conflicts one at a time so that the admitted blanks always
satisfy the load and multiplicity bounds. This is the insertion form of the
one-color transport argument. The background consists of the other held edges.
Admit one held edge. Saturated heads exchange a blank for the held edge,
and the displaced helper edge becomes the next held edge. -/
theorem transport (L : Legal G f F) (B : Bounded G f F) (degreeBound : ∀ v, degree G v ≤ r)
    (start : F e₀ = .held t₀) :
    ∃ N : State n m r, Legal G f N ∧ Bounded G f N ∧
      ∀ j, Pending N j ↔ Pending F j ∧ j ≠ e₀ := by
  classical
  let s := other G e₀ t₀
  let D j := Pending F j ∧ j ≠ e₀
  let Goal := ∃ N : State n m r, Legal G f N ∧ Bounded G f N ∧ ∀ j, Pending N j ↔ D j
  change Goal
  by_cases room : Room f (Incoming G F s) t₀
  · exact admit_waiting_edge L B start rfl room
  obtain ⟨c,free,ds,dt⟩ := helper_color L (degreeBound s) start rfl room
  let Reach U h := Nonempty (Packet G f F c D U h)
  apply matching_search (M := Paired G F c) (P := Incoming G F) pair_sym
    (pair_functional L) (incoming_unique L) Reach _ _ s _ _
  · rintro U W h sub ⟨p⟩
    exact ⟨{ p with incoming := fun v a => p.incoming v (a.imp_right fun nw hu => nw (sub v hu))
                    frozen := fun v nw => p.frozen v (fun hu => nw (sub v hu)) }⟩
  · intro U h hh closed reach; obtain ⟨p⟩ := reach
    let S := p.live
    by_cases room' : Room f (Incoming G S h) p.tail
    · left; obtain ⟨N,ln,bn,rest⟩ := admit_waiting_edge p.legal p.bounded p.holds p.head room'
      exact ⟨N,ln,bn,fun j => by rw [rest, p.rest]; have := p.active; grind only⟩
    right
    obtain ⟨C,many,can⟩ := pivots (p.bounded.labels h) room' (Ne.symm p.tailLabel)
    refine ⟨C,many,fun u hu => p.incoming h (.inl rfl) u (can u hu).1,?_⟩
    intro u hu fresh
    obtain ⟨inc,du,policy⟩ := can u hu
    obtain ⟨b,bu,bh⟩ := inc
    let N := shift G S p.edge b p.tail u c
    have ln : Legal G f N := shift_legal p.holds bu p.legal bh p.free (Ne.symm du) p.headLabel
    have bn : Bounded G f N := shift_bounded p.holds bu p.legal p.bounded p.head bh policy
    have rest j : Pending N j ↔ D j ∨ (S j = .ink c ∧ incident G u j) := by
      have old := p.rest j
      have active := p.active
      constructor
      · rintro ⟨z,hz⟩; rcases (shift_held p.holds bu).mp hz with ⟨oldj,ne⟩ | ⟨ink,iu,_⟩
        · exact .inl ((old.mp ⟨z,oldj⟩).resolve_right ne)
        · exact .inr ⟨ink,iu⟩
      · rintro (dj | ⟨ink,iu⟩)
        · obtain ⟨z,hz⟩ := old.mpr (.inl dj)
          exact ⟨z,(shift_held p.holds bu).mpr (.inl ⟨hz,by grind only⟩)⟩
        · exact ⟨u,(shift_held p.holds bu).mpr (.inr ⟨ink,iu,rfl⟩)⟩
    by_cases matched : Used G S u c
    · right
      obtain ⟨k,uk,kc⟩ := matched
      let x := other G k u
      have xu : x ≠ u := other_ne uk
      have xk : incident G x k := (incidence uk).mpr (.inr rfl)
      have mx : Paired G F c u x := ⟨k,(p.frozen u fresh k uk).mp kc,uk,rfl⟩
      have fx : ¬U x := fun hx => fresh (closed hx (pair_sym mx))
      have xh : x ≠ h := fun eq => fx (eq ▸ hh)
      have ub := (p.legal.owner b u (.inl bu)).1
      have justK j (ij : S j = .ink c) (uj : incident G u j) : j = k :=
        p.legal.matching _ _ _ _ ij kc uj uk
      have heldK : N k = .held u := (shift_held p.holds bu).mpr (.inr ⟨kc,uk,rfl⟩)
      have notD : ¬D k := by
        intro dk; obtain ⟨z,hz⟩ := (p.rest k).mpr (.inl dk); change S k = .held z at hz; grind only
      refine ⟨x,mx,⟨⟨N,k,u,ln,bn,heldK,rfl,notD,?_,?_,p.legal.avoids k c x kc xk,
        p.legal.avoids k c u kc uk,?_,?_⟩⟩⟩
      · intro j; rw [rest]; constructor
        · exact Or.imp_right fun a => justK _ a.1 a.2
        · exact Or.imp_right fun eq => eq ▸ And.intro kc uk
      · rintro ⟨j,xj,ij⟩
        rcases (shift_ink p.holds bu).mp ij with ⟨rfl,_⟩ | ⟨old,nn⟩
        · have := (incidence ub).mp xj; grind only
        · have eq := p.legal.matching _ _ _ _ old kc xj xk
          exact nn ⟨rfl,eq ▸ uk⟩
      · intro v hv z hz
        have fv : ¬U v := by rcases hv with eq | nw; exact eq ▸ fx; exact fun a => nw (.inl a)
        have nh : v ≠ h := fun eq => fv (eq ▸ hh)
        have step := (shift_incoming p.holds bu p.legal p.head bh).mp hz
        exact p.incoming v (.inr fv) z ((step.resolve_left (fun a => nh a.1)).1)
      · intro v fv j vj
        have old := p.frozen v (fun a => fv (.inl a)) j vj
        have nb : j ≠ b := by
          intro eq; subst j; have := (incidence ub).mp vj
          apply fv; grind only
        rw [← old, shift_ink p.holds bu]
        constructor
        · grind only
        · intro ij; right; refine ⟨ij,?_⟩; rintro ⟨_,uj⟩
          have eq := justK _ ij uj; subst j
          have := (incidence uk).mp vj; apply fv; grind only
    · left; refine ⟨N,ln,bn,?_⟩
      intro j; rw [rest]; exact or_iff_left (fun a => matched ⟨j,a.2,a.1⟩)
  · rintro x ⟨j,ij,sj,_⟩; exact free ⟨j,sj,ij⟩
  · exact ⟨⟨F,e₀,t₀,L,B,start,rfl,by simp [D],
      fun j => by have hp : Pending F e₀ := ⟨t₀,start⟩; dsimp [D]; grind only,
      free,ds,dt,fun _ _ _ hi => hi,fun _ _ _ _ => Iff.rfl⟩⟩

theorem balance {S : State n m r} (L : Legal G f S) (B : Bounded G f S) (deg : ∀ v, degree G v ≤ r) :
    ∃ N : State n m r, Legal G f N ∧ Bounded G f N ∧ ∀ j, ¬ Pending N j := by
  classical
  by_cases ex : ∃ e, Pending S e
  · obtain ⟨e,he⟩ := ex; obtain ⟨t,waits⟩ := he
    obtain ⟨N,ln,bn,rest⟩ := transport L B deg waits
    have drop := card_congr rest
    have rem := card_remove (show Pending S e from ⟨t,waits⟩)
    exact balance (S := N) ln bn deg
  · exact ⟨S,L,B,fun j hj => ex ⟨j,hj⟩⟩
termination_by card (Pending S)
decreasing_by omega

end Coloring

-- === PseudoforestCleanup ===
namespace Coloring
open Counting

def Children (A : Fin n → Prop) (H : Fin n → Fin n) (h u : Fin n) :=
  A u ∧ H u = h

private theorem child_sum (A : Fin n → Prop) (H : Fin n → Fin n) :
    total (fun h => card (Children A H h)) = card A := by
  classical rw [card_fibers]; apply total_congr; intro u
  by_cases ha : A u
  · simp [Children,ha]; rw [card_congr (q := fun h => h = H u) (by grind), card_eq]
  · simp [Children,ha,card_false]

/-- Either peel a leaf, or every remaining owner has a child. In the latter
case the degree sum forces all incoming degrees to be at most one. -/
private theorem peel (A : Fin n → Prop) (H : Fin n → Fin n) (ex : ∃ u, A u)
    (cap : ∀ h, card (Children A H h) ≤ 4) :
    ∃ u, A u ∧ card (Children A H (H u)) + card (Children A H u) ≤ 4 := by
  classical
  by_cases leaf : ∃ u, A u ∧ card (Children A H u) = 0
  · obtain ⟨u,hu,hz⟩ := leaf; exact ⟨u,hu,by rw [hz,Nat.add_zero]; exact cap _⟩
  have core (v : Fin n) : card (Children A H v) ≤ 1 := by
    apply Classical.byContradiction; intro hv
    have eq := child_sum A H
    let a (i : Fin n) := if A i then 1 else 0
    let b (i : Fin n) := if i = v then 1 else 0
    have ha : total a = card A := by rfl
    have hb : total b = 1 := by
      rw [← card_eq v]; apply total_congr; intro i; by_cases h : i = v <;> simp [b,h]
    have hle : total (fun i => a i + b i) ≤ total (fun i => card (Children A H i)) := by
      apply total_mono; intro i
      by_cases hi : i = v <;> by_cases ai : A i <;> simp_all [a,b] <;> grind
    rw [total_add,ha,hb,eq] at hle; omega
  obtain ⟨u,hu⟩ := ex; have := core u; have := core (H u); exact ⟨u,hu,by omega⟩

/-- Colors on arcs are indexed by their owners. This representation includes a
two-edge component with H u = v and H v = u. -/
structure ArcColors (A : Fin n → Prop) (H : Fin n → Fin n) (f : Fin n → Nat)
    (r : Nat) (g : Fin n → Fin 5) : Prop where
  avoids : ∀ u, A u → r + (g u).val ≠ f (H u)
  proper : ∀ u v, A u → A v → u ≠ v →
    (H u = H v ∨ H u = v ∨ H v = u) → g u ≠ g v

private theorem image_bound (p : Fin n → Prop) (g : Fin n → Fin k) :
    card (fun c => ∃ i, p i ∧ g i = c) ≤ card p := by
  apply card_image_bound (R := fun c i => g i = c)
  · rintro c ⟨i,pi,eq⟩; exact ⟨i,eq,pi⟩
  · grind

/-- The cleanup colors are r through r+4. At a head, its outgoing edge and
its vertex label together exclude at most one cleanup color, since every
owner has label less than r. A leaf tail has no other incident active arc. -/
theorem color_arcs (A : Fin n → Prop) (H : Fin n → Fin n) (f : Fin n → Nat) (r : Nat)
    (owners : ∀ u, A u → f u < r) (cap : ∀ h, card (Children A H h) ≤ 4) :
    ∃ g, ArcColors A H f r g := by
  classical
  by_cases ex : ∃ u, A u
  · obtain ⟨u,au,small⟩ := peel A H ex cap
    let D i := A i ∧ i ≠ u
    have sub h : ∀ i, Children D H h i → Children A H h i := fun _ b => ⟨b.1.1,b.2⟩
    obtain ⟨g,good⟩ := color_arcs D H f r (fun i di => owners i di.1)
      (fun h => Nat.le_trans (card_mono (sub h)) (cap h))
    let atHead c := ∃ i, Children D H (H u) i ∧ g i = c
    let atTail c := ∃ i, Children D H u i ∧ g i = c
    let last (c : Fin 5) := (D (H u) ∧ g (H u) = c) ∨ r + c.val = f (H u)
    have ib := image_bound (Children D H (H u)) g
    have it := image_bound (Children D H u) g
    have hl : card last ≤ 1 := by
      apply card_single; intro a b ha hb
      by_cases hd : D (H u)
      · have := owners _ hd.1; dsimp [last] at ha hb; grind
      · dsimp [last] at ha hb; apply Fin.ext; grind
    have diff := card_remove (p := Children A H (H u)) (a := u) ⟨au,rfl⟩
    have cnt := card_congr (p := Children D H (H u))
      (q := fun i => Children A H (H u) i ∧ i ≠ u) (by unfold Children D; grind only)
    have ht := card_mono (sub u)
    have ab := card_union_le atHead atTail
    have all := card_union_le (fun c => atHead c ∨ atTail c) last
    change card atHead ≤ _ at ib; change card atTail ≤ _ at it
    obtain ⟨c,hc⟩ := missing (p := fun c => (atHead c ∨ atTail c) ∨ last c) (by omega)
    let g' i := if i = u then c else g i
    have neq i (di : D i) (adj : H u = H i ∨ H u = i ∨ H i = u) : c ≠ g i := by
      intro eq; apply hc; rcases adj with hh | hh | hh
      · exact .inl (.inl ⟨i,⟨di,hh.symm⟩,eq.symm⟩)
      · subst i; exact .inr (.inl ⟨di,eq.symm⟩)
      · exact .inl (.inr ⟨i,⟨di,hh⟩,eq.symm⟩)
    refine ⟨g',⟨?_,?_⟩⟩
    · intro i ai; by_cases eq : i = u
      · subst i; simp [g']; exact fun h => hc (.inr (.inr h))
      · simpa [g',eq] using good.avoids i ⟨ai,eq⟩
    · intro i j ai aj ne adj
      by_cases hi : i = u <;> by_cases hj : j = u
      · grind
      · subst i; simpa [g',hj] using neq j ⟨aj,hj⟩ adj
      · subst j; have := neq i ⟨ai,hi⟩ (by grind only)
        simpa [g',hi] using Ne.symm this
      · simpa [g',hi,hj] using good.proper i j ⟨ai,hi⟩ ⟨aj,hj⟩ ne adj
  · exact ⟨fun _ => 0, ⟨by grind,by grind⟩⟩
termination_by card A
decreasing_by have := card_remove au; change card (fun i => A i ∧ i ≠ u) < card A; omega

end Coloring

-- === MainTheorems ===
namespace Coloring
open Counting

theorem finish {G : LooplessMultigraph n m} {S : State n m r} {f : Fin n → Fin (r + 5)}
    (L : Legal G (fun v => (f v).val) S) (B : Bounded G (fun v => (f v).val) S)
    (done : ∀ j, ¬ Pending S j) :
    ∃ ψ, ProperEdgeColoring G ψ ∧ AvoidsVertexLabels G f ψ := by
  classical
  let A u := ∃ j, S j = .blank u
  let H u := if hu : A u then other G (Classical.choose hu) u else u
  have dest {e u} (he : S e = .blank u) : H u = other G e u := by
    have hu : A u := ⟨e,he⟩
    have eq := L.uniqueOwner _ _ u (.inl (Classical.choose_spec hu)) (.inl he)
    simp [H,hu,eq]
  have owner u (hu : A u) : (f u).val < r := by
    obtain ⟨j,hj⟩ := hu; exact (L.owner j u (.inl hj)).2
  have bound h : card (Children A H h) ≤ 4 := by
    apply Nat.le_trans _ (B.load h); apply card_mono
    intro u hu; obtain ⟨⟨e,he⟩,hh⟩ := hu; exact ⟨e,he,(dest he).symm.trans hh⟩
  obtain ⟨g,good⟩ := color_arcs A H (fun v => (f v).val) r owner bound
  let ψ (e : E m) : Fin (r + 5) := match S e with
    | .ink c => ⟨c.val,by omega⟩
    | .blank u | .held u => ⟨r + (g u).val,by have := (g u).isLt; omega⟩
  have avoid e v (hv : incident G v e) : ψ e ≠ f v := by
    cases he : S e with
    | ink a => intro eq; have := congrArg Fin.val eq; simp [ψ,he] at this; exact L.avoids _ _ _ he hv this
    | held u => exact False.elim (done e ⟨u,he⟩)
    | blank u =>
      intro eq; have val := congrArg Fin.val eq; simp [ψ,he] at val
      have au : A u := ⟨e,he⟩
      rcases (incidence (L.owner e u (.inl he)).1).mp hv with rfl | hh
      · have := owner _ au; omega
      · exact good.avoids u au (by rw [dest he,← hh]; exact val)
  refine ⟨ψ,coloring_of_inj ?_,fun e => ⟨avoid e _ (.inl rfl),avoid e _ (.inr rfl)⟩⟩
  intro v e b ve vb eq
  have val := congrArg Fin.val eq
  cases he : S e <;> cases hb : S b <;> simp [ψ,he,hb] at val
  all_goals first | exact False.elim (done _ ⟨_,he⟩) | exact False.elim (done _ ⟨_,hb⟩) | skip
  case ink.ink a z => exact L.matching _ _ _ _ he (by rw [hb,Fin.ext val]) ve vb
  case ink.blank a z => have := a.isLt; omega
  case blank.ink u a => have := a.isLt; omega
  case blank.blank u z =>
    by_cases same : u = z
    · subst z; exact L.uniqueOwner _ _ _ (.inl he) (.inl hb)
    have ev := (incidence (L.owner e u (.inl he)).1).mp ve
    have bv := (incidence (L.owner b z (.inl hb)).1).mp vb
    have ed := dest he; have bd := dest hb
    have diff := good.proper u z ⟨e,he⟩ ⟨b,hb⟩ same (by grind only)
    exact False.elim (diff (Fin.ext (by omega)))

end Coloring

/-- Every assignment of one forbidden label to each vertex can be avoided. -/
theorem multigraph_one_avoiding_add_five (G : LooplessMultigraph n m) {d r : Nat}
    (_degreeBound : ∀ v, degree G v ≤ d) (φ : Fin m → Fin r) (seed : ProperEdgeColoring G φ)
    (f : Fin n → Fin (r + 5)) :
    ∃ ψ, ProperEdgeColoring G ψ ∧ AvoidsVertexLabels G f ψ := by
  obtain ⟨S,L,B⟩ := Coloring.initial G (fun v => (f v).val) φ seed
  obtain ⟨N,ln,bn,done⟩ := Coloring.balance L B (Coloring.degree_le_seed seed)
  exact Coloring.finish ln bn done

/-- A prescribed proper vertex coloring extends to a total coloring. -/
theorem multigraph_total_coloring_add_five (G : LooplessMultigraph n m) {d r : Nat}
    (degreeBound : ∀ v, degree G v ≤ d) (φ : Fin m → Fin r) (seed : ProperEdgeColoring G φ)
    (f : Fin n → Fin (r + 5)) (proper : ProperVertexColoring G f) :
    ∃ ψ, ProperVertexColoring G f ∧ ProperEdgeColoring G ψ ∧ AvoidsVertexLabels G f ψ := by
  obtain ⟨ψ,hp,ha⟩ := multigraph_one_avoiding_add_five G degreeBound φ seed f
  exact ⟨ψ,proper,hp,ha⟩

-- === EdgePartial ===
namespace Vizing
open Coloring Counting
abbrev Partial (m q : Nat) := Fin m → Option (Fin q)
variable {G : LooplessMultigraph n m} {S : Partial m q}

def Proper (G : LooplessMultigraph n m) (S : Partial m q) :=
  ∀ e b v c, S e = some c → S b = some c → incident G v e → incident G v b → e = b
def Missing (G : LooplessMultigraph n m) (S : Partial m q) (v : Fin n) (c : Fin q) :=
  ∀ e, incident G v e → S e ≠ some c

theorem missing_color (G : LooplessMultigraph n m) (S : Partial m (d+1))
    (bound : degree G v ≤ d) : ∃ c, Missing G S v c := by
  classical
  let seen c := ∃ e, incident G v e ∧ S e = some c
  have size : card seen ≤ card (incident G v) := by
    apply card_image_bound (R := fun c e => S e = some c)
    · rintro c ⟨e,he,eq⟩; exact ⟨e,eq,he⟩
    · grind
  rw [degree_card] at bound
  obtain ⟨c,hc⟩ := missing (p := seen) (by omega)
  exact ⟨c,fun e he eq => hc ⟨e,he,eq⟩⟩

theorem star_unique (simple : IsSimple G) (ex : incident G x e) (bx : incident G x b)
    (vy : incident G (other G e x) b) : e = b := by
  have := ends ex
  apply simple <;> grind only

def Adj (G : LooplessMultigraph n m) (S : Partial m q) (c : Fin q) (u v : Fin n) :=
  ∃ e, S e = some c ∧ incident G u e ∧ other G e u = v

theorem adj_sym (h : Adj G S c u v) : Adj G S c v u := by
  obtain ⟨e,eq,hu,hh⟩ := h
  have hv := (incidence hu).mpr (Or.inr hh.symm)
  have := (incidence hv).mp hu; have := other_ne hu
  exact ⟨e,eq,hv,by grind only⟩

theorem adj_unique (ok : Proper G S) (a : Adj G S c u x) (b : Adj G S c u y) : x = y := by
  obtain ⟨e,he,hu,xe⟩ := a; obtain ⟨j,hj,ju,yj⟩ := b
  have := ok e j u c he hj hu ju; grind only

theorem absent_adj : Missing G S u c ↔ ∀ v, ¬Adj G S c u v := by
  constructor
  · intro h v ⟨e,eq,hu,_⟩; exact h e hu eq
  · intro h e hu eq; exact h _ ⟨e,eq,hu,rfl⟩

end Vizing

-- === Fan ===
namespace Vizing
open Coloring

/-- A linear fan is recorded from its current tip back to the original hole. -/
inductive Fan (G : LooplessMultigraph n m) (S : Partial m q) (x : Fin n) (root : Fin m) :
    Fin m → List (Fin m) → Prop
  | start (rx : incident G x root) : Fan G S x root root []
  | grow {h l} (prev : Fan G S x root h l) (bx : incident G x b)
      (newEdge : b ∉ h :: l) (color : S b = some c) (available : Missing G S (other G h x) c) :
      Fan G S x root b (h :: l)

variable {G : LooplessMultigraph n m} {S : Partial m q}
variable {root h : Fin m} {x : Fin n} {l : List (Fin m)}

theorem Fan.star (fan : Fan G S x root h l) : ∀ j ∈ h :: l, incident G x j := by
  induction fan with
  | start hr => simpa using hr
  | grow prev bx _ _ _ ih => intro j hj; rcases List.mem_cons.mp hj with rfl | hj
                             exact bx
                             exact ih j hj

theorem Fan.root_mem (fan : Fan G S x root h l) : root ∈ h :: l := by
  induction fan <;> simp_all

private structure Rotation (G : LooplessMultigraph n m) (S R : Partial m q)
    (x : Fin n) (root h : Fin m) (l : List (Fin m)) : Prop where
  ok : Proper G R
  outside : ∀ j, j ∉ h :: l → R j = S j
  blank : R h = none
  domain : ∀ j, R j = none ↔ j = h ∨ (S j = none ∧ j ≠ root)
  center : ∀ c, Missing G S x c → Missing G R x c

/-- A fan rotation only edits center edges. Simplicity guarantees that any other
edge at the tip's outer endpoint keeps its original color. -/
private theorem tip_missing (simple : IsSimple G) (fan : Fan G S x root h l)
    (R : Partial m q) (rot : Rotation G S R x root h l) (miss : Missing G S (other G h x) c) :
    Missing G R (other G h x) c := by
  intro j vj eq
  by_cases hj : j ∈ h :: l
  · have same := star_unique simple (fan.star h (by simp)) (fan.star j hj) vj
    rw [← same,rot.blank] at eq; contradiction
  · exact miss j vj ((rot.outside j hj).symm.trans eq)

private theorem rotate (simple : IsSimple G) (ok : Proper G S) (hole : S root = none)
    (fan : Fan G S x root h l) : ∃ R, Rotation G S R x root h l := by
  induction fan with
  | start hx =>
    exact ⟨S,ok,fun _ _ => rfl,hole,fun j => by by_cases eq : j = root <;> simp_all,
      fun _ m => m⟩
  | @grow b c h l prev bx fresh bc mc ih =>
    obtain ⟨R,rot⟩ := ih
    have hx := prev.star h (by simp)
    have ne : b ≠ h := fun eq => fresh (by simp [eq])
    have nb : b ≠ root := fun eq => fresh (eq ▸ prev.root_mem)
    have rc : R b = some c := (rot.outside b fresh).trans bc
    have miss := tip_missing simple prev R rot mc
    let T (j : Fin m) := if j = b then none else if j = h then some c else R j
    have ink j a : T j = some a ↔ (j = h ∧ a = c) ∨ (R j = some a ∧ j ≠ b) := by
      have := rot.blank; unfold T; split <;> (try split) <;> grind only
    refine ⟨T,⟨?_,?_,by simp [T],?_,?_⟩⟩
    · intro j k v a ij ik vj vk
      have clash j (ij : R j = some c) (nj : j ≠ b) (vj : incident G v j) (vh : incident G v h) :
          False := by
        rcases (incidence hx).mp vh with eq | eq
        · subst v; exact nj (rot.ok j b x c ij rc vj bx)
        · subst v; exact miss j vj ij
      rcases (ink j a).mp ij with ⟨rfl,rfl⟩ | ⟨rj,nj⟩ <;>
        rcases (ink k _).mp ik with ⟨eq,ec⟩ | ⟨rk,nk⟩
      · exact eq.symm
      · exact False.elim (clash k rk nk vk vj)
      · subst k; subst a; exact False.elim (clash j rj nj vj vk)
      · exact rot.ok _ _ _ _ rj rk vj vk
    · intro j nj; have n₁ : j ≠ b := by grind only [List.mem_cons]
      have n₂ : j ∉ h :: l := by grind only [List.mem_cons]
      have n₃ : j ≠ h := by grind only [List.mem_cons]
      simp [T,n₁,n₃,rot.outside _ n₂]
    · intro j; have old := rot.domain j
      have hOrig : h = root ∨ S h ≠ none := by
        by_cases eq : h = root; exact .inl eq
        right
        cases prev with
        | start => contradiction
        | grow _ _ _ hc _ => rw [hc]; exact Option.some_ne_none _
      unfold T; split <;> (try split) <;> grind only
    · intro a ma j xj ij
      rcases (ink j a).mp ij with ⟨_,rfl⟩ | ⟨rj,_⟩
      · exact ma b bx bc
      · exact rot.center a ma j xj rj

def ExtendsHole (S : Partial m q) (root : Fin m) (G : LooplessMultigraph n m) :=
  ∃ N : Partial m q, Proper G N ∧ ∀ j, N j = none ↔ S j = none ∧ j ≠ root

theorem fan_fill (simple : IsSimple G) (ok : Proper G S) (hole : S root = none)
    (fan : Fan G S x root h l) (mx : Missing G S x c) (my : Missing G S (other G h x) c) :
    ExtendsHole S root G := by
  obtain ⟨R,rot⟩ := rotate simple ok hole fan
  let N (j : Fin m) := if j = h then some c else R j
  have nh {v} (vh : incident G v h) : Missing G R v c := by
    rcases (incidence (fan.star h (by simp))).mp vh with rfl | rfl
    · exact rot.center c mx
    · exact tip_missing simple fan R rot my
  have ink j a : N j = some a ↔ (j = h ∧ a = c) ∨ R j = some a := by
    have := rot.blank; unfold N; split <;> grind only
  refine ⟨N,?_,?_⟩
  · intro j k v a ij ik vj vk
    rcases (ink j a).mp ij with ⟨rfl,rfl⟩ | rj <;>
      rcases (ink k _).mp ik with ⟨eq,ec⟩ | rk
    · exact eq.symm
    · exact False.elim (nh vj k vk rk)
    · subst k; subst a; exact False.elim (nh vk j vj rj)
    · exact rot.ok _ _ _ _ rj rk vj vk
  · intro j; have old := rot.domain j
    have tip : h = root ∨ S h ≠ none := by
      cases fan with
      | start => exact .inl rfl
      | grow _ _ _ hc _ => exact .inr (by rw [hc]; exact Option.some_ne_none _)
    unfold N; split <;> grind only

end Vizing

-- === KempeChain ===
namespace Vizing
open Coloring Counting

/-- Grow the two-color path from a vertex missing the first color.
Only the final vertex, besides the starting vertex, can miss the second color. -/
private theorem path_set (M : Bool → Fin n → Fin n → Prop)
    (sym : ∀ {k u v}, M k u v → M k v u)
    (unique : ∀ {k u v w}, M k u v → M k u w → v = w)
    (s : Fin n) (miss : ∀ v, ¬M false s v) :
    ∃ (U : Fin n → Prop) (z : Fin n), U s ∧
      (∀ k u v, U u → M k u v → U v) ∧
      ∀ v, U v → v ≠ s → (∀ w, ¬M true v w) → v = z := by
  classical
  let rec grow (U : Fin n → Prop) (z : Fin n) (hs : U s) (hz : U z)
      (back : z = s ∨ ∃ k w, U w ∧ M k z w)
      (closed : ∀ k u v, U u → u ≠ z → M k u v → U v)
      (interior : ∀ v, U v → v ≠ s → v ≠ z → ∃ w, M true v w) :
      ∃ (T : Fin n → Prop) (t : Fin n), T s ∧ (∀ k u v, T u → M k u v → T v) ∧
        ∀ v, T v → v ≠ s → (∀ w, ¬M true v w) → v = t := by
    by_cases ex : ∃ k w, M k z w ∧ ¬U w
    · obtain ⟨k,w,zw,fw⟩ := ex
      have seals (l v) (zv : M l z v) : U v ∨ v = w := by
        by_cases eq : l = k
        · subst l; exact .inr (unique zv zw)
        · rcases back with eqz | ⟨i,p,up,zp⟩
          · subst z; cases l <;> cases k <;> grind only
          · have ik : i ≠ k := by intro eqi; subst i; exact fw ((unique zp zw) ▸ up)
            have il : i = l := by cases i <;> cases l <;> cases k <;> grind only
            subst i; exact .inl ((unique zp zv) ▸ up)
      have both (nz : z ≠ s) : ∃ v, M true z v := by
        obtain ⟨i,p,up,zp⟩ := back.resolve_left nz
        cases k <;> cases i
        · exact False.elim (fw ((unique zp zw) ▸ up))
        · exact ⟨p,zp⟩
        · exact ⟨w,zw⟩
        · exact ⟨w,zw⟩
      let T v := U v ∨ v = w
      apply grow T w (.inl hs) (.inr rfl) (.inr ⟨k,z,.inl hz,sym zw⟩)
      · intro i a b ha nw ab; obtain ua := ha.resolve_right nw
        by_cases eq : a = z
        · subst a; exact seals i b ab
        · exact .inl (closed i a b ua eq ab)
      · intro a ha ns nw; by_cases eq : a = z
        · subst a; exact both ns
        · exact interior a (ha.resolve_right nw) ns eq
    · refine ⟨U,z,hs,?_,?_⟩
      · intro k u v hu uv; by_cases eq : u = z
        · subst u; exact Classical.byContradiction fun h => ex ⟨k,v,uv,h⟩
        · exact closed _ _ _ hu eq uv
      · intro v hv ns none; apply Classical.byContradiction; intro nz
        obtain ⟨w,hw⟩ := interior v hv ns nz; exact none w hw
  termination_by n - card U
  decreasing_by
    have inc := card_insert fw; have bound := card_bound (fun v => U v ∨ v = w)
    change n - card (fun v => U v ∨ v = w) < n - card U; omega
  exact grow (fun v => v = s) s rfl rfl (.inl rfl) (by grind only) (by grind only)

variable {G : LooplessMultigraph n m} {S : Partial m q}

theorem chain (ok : Proper G S) (missingA : Missing G S x a) (b : Fin q) :
    ∃ (U : Fin n → Prop) (z : Fin n), U x ∧
      (∀ c u v, c = a ∨ c = b → U u → Adj G S c u v → U v) ∧
      ∀ v, U v → v ≠ x → Missing G S v b → v = z := by
  let M (k : Bool) := Adj G S (if k then b else a)
  obtain ⟨U,z,ux,cl,tip⟩ := path_set M (fun h => adj_sym h) (fun h j => adj_unique ok h j) x
    (absent_adj.mp missingA)
  refine ⟨U,z,ux,?_,fun v uv nv mv => tip v uv nv (absent_adj.mp mv)⟩
  intro c u v eq hu adj; rcases eq with rfl | rfl
  · exact cl false u v hu adj
  · exact cl true u v hu adj

end Vizing

-- === KempeSwitch ===
namespace Vizing
open Coloring

def exchange (a b c : Fin q) := if c = a then b else if c = b then a else c

theorem exchange_self (a b c : Fin q) : exchange a b (exchange a b c) = c := by
  unfold exchange; grind

noncomputable def flip (U : Fin n → Prop) (a b : Fin q) (v : Fin n) (c : Fin q) := by
  classical exact if U v then exchange a b c else c

theorem flip_self (U : Fin n → Prop) (a b c : Fin q) (v : Fin n) :
    flip U a b v (flip U a b v c) = c := by
  classical by_cases hv : U v <;> simp [flip,hv,exchange_self]

variable {G : LooplessMultigraph n m} {S : Partial m q} {U : Fin n → Prop} {a b : Fin q}

noncomputable def switch (G : LooplessMultigraph n m) (S : Partial m q)
    (U : Fin n → Prop) (a b : Fin q) : Partial m q :=
  fun e => (S e).map (flip U a b (G.ep1 e))

def Closed (G : LooplessMultigraph n m) (S : Partial m q) (U : Fin n → Prop) (a b : Fin q) :=
  ∀ c u v, c = a ∨ c = b → U u → Adj G S c u v → U v

theorem switch_at (cl : Closed G S U a b) (hv : incident G v e) :
    switch G S U a b e = (S e).map (flip U a b v) := by
  classical
  unfold switch; cases he : S e with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.some.injEq]
    by_cases eq : c = a ∨ c = b
    · rcases hv with h1 | h2
      · rw [h1]
      · have ex : incident G (G.ep1 e) e := .inl rfl
        have edge : Adj G S c (G.ep1 e) v := ⟨e,he,ex,by simp [other,h2]⟩
        have same : U (G.ep1 e) ↔ U v :=
          ⟨fun z => cl _ _ _ eq z edge, fun z => cl _ _ _ eq z (adj_sym edge)⟩
        simp [flip,same]
    · have na : c ≠ a := fun h => eq (.inl h)
      have nb : c ≠ b := fun h => eq (.inr h)
      simp [flip,exchange,na,nb]

theorem switch_proper (ok : Proper G S) (cl : Closed G S U a b) : Proper G (switch G S U a b) := by
  intro e j v c he hj ve vj
  rw [switch_at cl ve] at he; rw [switch_at cl vj] at hj
  cases ie : S e <;> cases ij : S j <;> simp [ie,ij] at he hj
  rename_i i k
  have eq : i = k := by
    have hh := congrArg (flip U a b v) (he.trans hj.symm)
    simpa only [flip_self] using hh
  exact ok e j v k (eq ▸ ie) ij ve vj

theorem switch_missing (cl : Closed G S U a b) (missing : Missing G S v c) :
    Missing G (switch G S U a b) v (flip U a b v c) := by
  intro e ve he; rw [switch_at cl ve] at he
  cases eq : S e with
  | none => simp [eq] at he
  | some k =>
    simp [eq] at he
    have hh := congrArg (flip U a b v) he
    simp only [flip_self] at hh; exact missing e ve (hh ▸ eq)

theorem switch_blank : switch G S U a b e = none ↔ S e = none := by
  simp [switch]

end Vizing

-- === VizingSimple ===
namespace Vizing
open Coloring Counting

variable {G : LooplessMultigraph n m} {S : Partial m q}
variable {x : Fin n} {root h : Fin m} {l : List (Fin m)}

/-- After switching the chain at the center, either a prefix can already be
filled, or the fan still rotates. In the second case a fan edge of color b has
a predecessor in the chain that originally missed b. -/
private theorem repair_fan (simple : IsSimple G) (ok : Proper G S) (hole : S root = none)
    (fan : Fan G S x root h l) (ma : Missing G S x a)
    (cl : Closed G S U a b) (ux : U x) (no : ¬ExtendsHole S root G) :
    Fan G (switch G S U a b) x root h l ∧
      ∀ j ∈ h :: l, S j = some b →
        ∃ k ∈ l, U (other G k x) ∧ Missing G S (other G k x) b := by
  classical
  let T := switch G S U a b
  have tx : Missing G T x b := by simpa [T,flip,ux,exchange] using switch_missing cl ma
  have solve {p hist} (ft : Fan G T x root p hist) (mp : Missing G T (other G p x) b) : False := by
    obtain ⟨N,pn,dom⟩ := fan_fill simple (switch_proper ok cl) (switch_blank.mpr hole) ft tx mp
    exact no ⟨N,pn,fun j => by simpa only [T,switch_blank] using dom j⟩
  induction fan with
  | start hx => exact ⟨.start hx, by intro j hj ij; simp at hj; grind only⟩
  | @grow e c p hist prev ex fresh ec mp ih =>
    obtain ⟨ft,wit⟩ := ih
    let y := other G p x
    have tc : T e = some (flip U a b x c) := by rw [show T e = _ from switch_at cl ex,ec]; rfl
    have pred (eq : c = b) : U y := by
      apply Classical.byContradiction; intro ny
      have miss := switch_missing cl mp
      have ny' : ¬U (other G p x) := ny
      exact solve ft (by simpa [flip,ny',eq] using miss)
    have m' : Missing G T y (flip U a b x c) := by
      by_cases eq : c = b
      · have uy := pred eq; change U (other G p x) at uy
        simpa [y,T,flip,uy,ux] using switch_missing cl mp
      · have ca : c ≠ a := fun h => ma e ex (h ▸ ec)
        simpa [y,T,flip,exchange,ca,eq] using switch_missing cl mp
    refine ⟨.grow ft ex fresh tc m',?_⟩
    intro j hj jb; rcases List.mem_cons.mp hj with eq | old
    · subst j; have cb : c = b := Option.some.inj (ec.symm.trans jb)
      exact ⟨p,by simp,pred cb,cb ▸ mp⟩
    · obtain ⟨k,hk,uk,mk⟩ := wit j old jb
      exact ⟨k,List.mem_cons_of_mem _ hk,uk,mk⟩

private theorem extend_fan {G : LooplessMultigraph n m} {S : Partial m (d+1)}
    (simple : IsSimple G) (deg : ∀ v, degree G v ≤ d) (ok : Proper G S) (hole : S root = none)
    (x : Fin n) (a : Fin (d+1)) (ma : Missing G S x a) (h : Fin m) (l : List (Fin m))
    (fan : Fan G S x root h l) : ExtendsHole S root G := by
  classical
  let y := other G h x
  obtain ⟨b,mb⟩ := missing_color G S (deg y)
  by_cases ex : ∃ e, incident G x e ∧ S e = some b
  · obtain ⟨e,xe,eb⟩ := ex
    by_cases inside : e ∈ h :: l
    · obtain ⟨U,z,ux,cl,endpt⟩ := chain ok ma b
      apply Classical.byContradiction; intro no
      obtain ⟨ft,wit⟩ := repair_fan simple ok hole fan ma cl ux no
      obtain ⟨k,hk,uk,mk⟩ := wit e inside eb
      have kx := fan.star k (List.mem_cons_of_mem _ hk)
      have hx := fan.star h (by simp)
      have ky := endpt (other G k x) uk (other_ne kx) mk
      have ny : ¬ U y := by
        intro uy; have yz := endpt y uy (other_ne hx) mb
        have eq : other G k x = other G h x := ky.trans yz.symm
        have kh := star_unique simple kx hx ((incidence hx).mpr (.inr eq))
        have nh : h ∉ l := by cases fan with | start => simp | grow _ _ fresh _ _ => exact fresh
        exact nh (kh ▸ hk)
      let T := switch G S U a b
      have mx : Missing G T x b := by simpa [T,flip,ux,exchange] using switch_missing cl ma
      have my : Missing G T y b := by simpa [T,flip,ny] using switch_missing cl mb
      obtain ⟨N,pn,dom⟩ := fan_fill simple (switch_proper ok cl) (switch_blank.mpr hole) ft mx my
      exact no ⟨N,pn,fun j => by simpa only [T,switch_blank] using dom j⟩
    · exact extend_fan simple deg ok hole x a ma e (h :: l) (.grow fan xe inside eb mb)
  · exact fan_fill simple ok hole fan (fun e xe ec => ex ⟨e,xe,ec⟩) mb
termination_by m - card (fun e => e ∈ h :: l)
decreasing_by
  have inc := card_insert (p := fun j => j ∈ h :: l) inside
  have eq := card_congr (p := fun j => j ∈ e :: h :: l) (q := fun j => j ∈ h :: l ∨ j = e)
    (by simp [Or.comm])
  have := card_bound (fun j => j ∈ e :: h :: l); omega

private theorem complete {G : LooplessMultigraph n m} (simple : IsSimple G) (deg : ∀ v, degree G v ≤ d)
    (S : Partial m (d+1)) (ok : Proper G S) : ∃ φ : Fin m → Fin (d+1), ProperEdgeColoring G φ := by
  classical
  by_cases ex : ∃ j, S j = none
  · obtain ⟨e,he⟩ := ex
    let x := G.ep1 e
    obtain ⟨a,ma⟩ := missing_color G S (deg x)
    obtain ⟨N,pn,dom⟩ := extend_fan simple deg ok he x a ma e [] (.start (.inl rfl))
    have drop := card_congr dom
    have rem := card_remove (p := fun j => S j = none) he
    exact complete simple deg N pn
  · let φ j := (S j).getD 0
    have all j : S j = some (φ j) := by cases eq : S j <;> simp_all [φ]
    exact ⟨φ,coloring_of_inj fun v e j ve vj eq => ok e j v (φ j) (eq ▸ all e) (all j) ve vj⟩
termination_by card (fun j => S j = none)
decreasing_by omega

end Vizing

/-- Vizing's edge-coloring theorem for finite simple graphs. -/
theorem vizing_edge_coloring (G : LooplessMultigraph n m) (simple : IsSimple G)
    (deg : ∀ v, degree G v ≤ d) : ∃ φ : Fin m → Fin (d+1), ProperEdgeColoring G φ :=
  Vizing.complete simple deg (fun _ => none) (by intro _ _ _ _ bad; contradiction)

-- === GreedyVertex ===
namespace Coloring
open Counting

private theorem color_vertices (G : LooplessMultigraph n m) (deg : ∀ v, degree G v ≤ d)
    (A : Fin n → Prop) :
    ∃ f : Fin n → Fin (d+1), ∀ e, A (G.ep1 e) → A (G.ep2 e) → f (G.ep1 e) ≠ f (G.ep2 e) := by
  classical
  by_cases ex : ∃ v, A v
  · obtain ⟨v,hv⟩ := ex
    let D u := A u ∧ u ≠ v
    obtain ⟨f,ok⟩ := color_vertices G deg D
    let used c := ∃ e, incident G v e ∧ f (other G e v) = c
    have cnt : card used ≤ card (incident G v) := by
      apply card_image_bound (R := fun c e => f (other G e v) = c)
      · rintro c ⟨e,ve,eq⟩; exact ⟨e,eq,ve⟩
      · grind
    have bound := deg v; rw [degree_card] at bound
    obtain ⟨c,free⟩ := missing (p := used) (by omega)
    refine ⟨fun i => if i = v then c else f i,?_⟩
    intro e a b
    have ne := G.loopless e
    by_cases x : G.ep1 e = v <;> by_cases y : G.ep2 e = v
    · grind only
    · simp only [x,y,ite_true,ite_false]; intro eq
      exact free ⟨e,.inl x,by simpa [other,x] using eq.symm⟩
    · simp only [x,y,ite_true,ite_false]; intro eq
      exact free ⟨e,.inr y,by simpa [other,x] using eq⟩
    · simpa [x,y] using ok e ⟨a,x⟩ ⟨b,y⟩
  · exact ⟨fun _ => 0,by grind⟩
termination_by card A
decreasing_by have := card_remove hv; change card (fun u => A u ∧ u ≠ v) < card A; omega

end Coloring

/-- Greedy vertex coloring also works with parallel edges. -/
theorem greedy_vertex_coloring (G : LooplessMultigraph n m) (deg : ∀ v, degree G v ≤ d) :
    ∃ f : Fin n → Fin (d+1), ProperVertexColoring G f := by
  obtain ⟨f,hf⟩ := Coloring.color_vertices G deg (fun _ => True)
  exact ⟨f,fun e => hf e trivial trivial⟩

-- === SimpleTotal ===
/-- Every prescribed proper vertex coloring in the indicated palette extends. -/
theorem simple_total_coloring_add_six (G : LooplessMultigraph n m) (simple : IsSimple G)
    (deg : ∀ v, degree G v ≤ d) (f : Fin n → Fin (d+6)) (proper : ProperVertexColoring G f) :
    ∃ ψ, ProperVertexColoring G f ∧ ProperEdgeColoring G ψ ∧ AvoidsVertexLabels G f ψ := by
  obtain ⟨φ,seed⟩ := vizing_edge_coloring G simple deg
  exact multigraph_total_coloring_add_five G deg φ seed f proper

private theorem vertex_palette (G : LooplessMultigraph n m) (deg : ∀ v, degree G v ≤ d)
    (h : d + 1 ≤ q) : ∃ f : Fin n → Fin q, ProperVertexColoring G f := by
  obtain ⟨f,proper⟩ := greedy_vertex_coloring G deg
  exact ⟨fun v => (f v).castLE h,fun e eq => proper e (Fin.ext (congrArg (Fin.val (n := q)) eq))⟩

/-- The edge-index bound also gives an ordinary multigraph total coloring
when vertex labels have not been prescribed. -/
theorem multigraph_total_coloring_exists (G : LooplessMultigraph n m)
    (φ : Fin m → Fin r) (seed : ProperEdgeColoring G φ) :
    ∃ (f : Fin n → Fin (r+5)) (ψ : Fin m → Fin (r+5)),
      ProperVertexColoring G f ∧ ProperEdgeColoring G ψ ∧ AvoidsVertexLabels G f ψ := by
  have deg := Coloring.degree_le_seed seed
  obtain ⟨f,hf⟩ := vertex_palette (q := r+5) G deg (by omega)
  exact ⟨f,multigraph_total_coloring_add_five G deg φ seed f hf⟩

/-- Existence form, with both parts of the total coloring constructed. -/
theorem simple_total_coloring_exists (G : LooplessMultigraph n m) (simple : IsSimple G)
    (deg : ∀ v, degree G v ≤ d) :
    ∃ (f : Fin n → Fin (d+6)) (ψ : Fin m → Fin (d+6)),
      ProperVertexColoring G f ∧ ProperEdgeColoring G ψ ∧ AvoidsVertexLabels G f ψ := by
  obtain ⟨f,hf⟩ := vertex_palette (q := d+6) G deg (by omega)
  exact ⟨f,simple_total_coloring_add_six G simple deg f hf⟩

/-- A Class 1 witness is a proper edge coloring in the degree palette. -/
theorem class_one_total_coloring_add_five (G : LooplessMultigraph n m)
    (deg : ∀ v, degree G v ≤ d) (classOne : ∃ φ : Fin m → Fin d, ProperEdgeColoring G φ) :
    ∃ (f : Fin n → Fin (d+5)) (ψ : Fin m → Fin (d+5)),
      ProperVertexColoring G f ∧ ProperEdgeColoring G ψ ∧ AvoidsVertexLabels G f ψ := by
  obtain ⟨φ,seed⟩ := classOne
  obtain ⟨f,hf⟩ := vertex_palette (q := d+5) G deg (by omega)
  exact ⟨f,multigraph_total_coloring_add_five G deg φ seed f hf⟩

end AdditiveFiveTotal

section Bridge

open SimpleGraph

private lemma mem_sym2_iff_eq {α : Type*} {a b x : α} : x ∈ s(a, b) ↔ x = a ∨ x = b :=
  Sym2.mem_iff

private theorem simple_graph_total_colorable_add_six
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.TotalColorable (G.maxDegree + 6) := by
  classical
  let n : ℕ := Fintype.card V
  let m : ℕ := Fintype.card G.edgeSet
  let eV : V ≃ Fin n := Fintype.equivFin V
  let eE : G.edgeSet ≃ Fin m := Fintype.equivFin G.edgeSet
  have hedge : ∀ i : Fin m, ∃ p : V × V, G.Adj p.1 p.2 ∧ ((eE.symm i : G.edgeSet) : Sym2 V) = s(p.1, p.2) := by
    intro i
    rcases eE.symm i with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b => exact ⟨(a, b), he, rfl⟩
  let u : Fin m → V := fun i => (Classical.choose (hedge i)).1
  let v : Fin m → V := fun i => (Classical.choose (hedge i)).2
  have huv_adj : ∀ i : Fin m, G.Adj (u i) (v i) := fun i => (Classical.choose_spec (hedge i)).1
  have huv_eq : ∀ i : Fin m, ((eE.symm i : G.edgeSet) : Sym2 V) = s(u i, v i) :=
    fun i => (Classical.choose_spec (hedge i)).2
  let M : AdditiveFiveTotal.LooplessMultigraph n m :=
    { ep1 := fun i => eV (u i)
      ep2 := fun i => eV (v i)
      loopless := fun i h => G.ne_of_adj (huv_adj i) (eV.injective h) }
  have hinc : ∀ (x : V) (i : Fin m),
      AdditiveFiveTotal.incident M (eV x) i ↔ x ∈ ((eE.symm i : G.edgeSet) : Sym2 V) := by
    intro x i
    rw [huv_eq i, mem_sym2_iff_eq]
    unfold AdditiveFiveTotal.incident
    simp only [M, EmbeddingLike.apply_eq_iff_eq, eq_comm]
  have hsimple : AdditiveFiveTotal.IsSimple M := by
    intro i j h1 h2
    have hm1 : u i ∈ s(u j, v j) := by
      have := (hinc (u i) j).mp h1
      rwa [huv_eq j] at this
    have hm2 : v i ∈ s(u j, v j) := by
      have := (hinc (v i) j).mp h2
      rwa [huv_eq j] at this
    have hne : u i ≠ v i := G.ne_of_adj (huv_adj i)
    rw [mem_sym2_iff_eq] at hm1 hm2
    have hsym : s(u i, v i) = s(u j, v j) := by
      rcases hm1 with h1a | h1b <;> rcases hm2 with h2a | h2b
      · exact absurd (h1a.trans h2a.symm) hne
      · rw [h1a, h2b]
      · rw [h1b, h2a, Sym2.eq_swap]
      · exact absurd (h1b.trans h2b.symm) hne
    have hsub : eE.symm i = eE.symm j := Subtype.ext ((huv_eq i).trans (hsym.trans (huv_eq j).symm))
    exact eE.symm.injective hsub
  have hdeg : ∀ x : Fin n, AdditiveFiveTotal.degree M x ≤ G.maxDegree := by
    intro x
    let w : V := eV.symm x
    have hwx : eV w = x := eV.apply_symm_apply x
    rw [← hwx]
    have hlen : AdditiveFiveTotal.degree M (eV w) =
        (Finset.univ.filter (fun i : Fin m => AdditiveFiveTotal.incident M (eV w) i)).card := by
      unfold AdditiveFiveTotal.degree
      have hnd : (List.finRange m).Nodup := List.nodup_finRange m
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext i
      simp
    rw [hlen]
    let g : Fin m → V := fun i => if u i = w then v i else u i
    have hg_maps : ∀ i ∈ Finset.univ.filter (fun i : Fin m => AdditiveFiveTotal.incident M (eV w) i),
        g i ∈ G.neighborFinset w := by
      intro i hi
      have hwi : AdditiveFiveTotal.incident M (eV w) i := (Finset.mem_filter.mp hi).2
      rw [G.mem_neighborFinset]
      have hmem : w ∈ s(u i, v i) := by
        have := (hinc w i).mp hwi
        rwa [huv_eq i] at this
      rw [mem_sym2_iff_eq] at hmem
      by_cases hu : u i = w
      · simp only [g, hu, ↓reduceIte]
        exact hu ▸ huv_adj i
      · simp only [g, hu, ↓reduceIte]
        have hv : w = v i := hmem.resolve_left (Ne.symm hu)
        exact hv ▸ (huv_adj i).symm
    have hg_inj : Set.InjOn g
        (Finset.univ.filter (fun i : Fin m => AdditiveFiveTotal.incident M (eV w) i) : Set (Fin m)) := by
      intro i hi j hj hij
      have hwi : AdditiveFiveTotal.incident M (eV w) i := (Finset.mem_filter.mp hi).2
      have hwj : AdditiveFiveTotal.incident M (eV w) j := (Finset.mem_filter.mp hj).2
      have hmi : w ∈ s(u i, v i) := by rw [← huv_eq i]; exact (hinc w i).mp hwi
      have hmj : w ∈ s(u j, v j) := by rw [← huv_eq j]; exact (hinc w j).mp hwj
      rw [mem_sym2_iff_eq] at hmi hmj
      have hsym_i : s(u i, v i) = s(w, g i) := by
        by_cases hu : u i = w
        · simp only [g, hu, ↓reduceIte]
        · have hv : v i = w := (hmi.resolve_left (Ne.symm hu)).symm
          simp only [g, hu, ↓reduceIte, hv, Sym2.eq_swap]
      have hsym_j : s(u j, v j) = s(w, g j) := by
        by_cases hu : u j = w
        · simp only [g, hu, ↓reduceIte]
        · have hv : v j = w := (hmj.resolve_left (Ne.symm hu)).symm
          simp only [g, hu, ↓reduceIte, hv, Sym2.eq_swap]
      have hsub : eE.symm i = eE.symm j :=
        Subtype.ext (by rw [huv_eq i, huv_eq j, hsym_i, hsym_j, hij])
      exact eE.symm.injective hsub
    have hcard : (Finset.univ.filter (fun i : Fin m => AdditiveFiveTotal.incident M (eV w) i)).card ≤
        (G.neighborFinset w).card :=
      Finset.card_le_card_of_injOn g hg_maps hg_inj
    exact hcard.trans (G.degree_le_maxDegree w)
  obtain ⟨f, ψ, hproperV, hproperE, havoid⟩ :=
    AdditiveFiveTotal.simple_total_coloring_exists M hsimple hdeg
  let c : V ⊕ G.edgeSet → Fin (G.maxDegree + 6) :=
    Sum.elim (fun x => f (eV x)) (fun e => ψ (eE e))
  refine ⟨c, ?_, ?_, ?_⟩
  · intro a b hab
    let e : G.edgeSet := ⟨s(a, b), hab⟩
    let i : Fin m := eE e
    have hsi : s(u i, v i) = s(a, b) := by
      have := (huv_eq i).symm
      simpa [i, e] using this
    have hne := hproperV i
    rcases Sym2.eq_iff.mp hsi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [c, M, h1, h2] using hne
    · simpa [c, M, h1, h2] using hne.symm
  · intro e₁ e₂ hne ⟨w, hw1, hw2⟩
    let i₁ : Fin m := eE e₁
    let i₂ : Fin m := eE e₂
    have hi_ne : i₁ ≠ i₂ := fun h => hne (eE.injective h)
    have h1 : AdditiveFiveTotal.incident M (eV w) i₁ := by
      rw [hinc w i₁]
      simpa [i₁] using hw1
    have h2 : AdditiveFiveTotal.incident M (eV w) i₂ := by
      rw [hinc w i₂]
      simpa [i₂] using hw2
    have hshare :
        M.ep1 i₁ = M.ep1 i₂ ∨ M.ep1 i₁ = M.ep2 i₂ ∨
        M.ep2 i₁ = M.ep1 i₂ ∨ M.ep2 i₁ = M.ep2 i₂ := by
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact Or.inl (h1a.trans h2a.symm)
      · exact Or.inr (Or.inl (h1a.trans h2b.symm))
      · exact Or.inr (Or.inr (Or.inl (h1b.trans h2a.symm)))
      · exact Or.inr (Or.inr (Or.inr (h1b.trans h2b.symm)))
    exact hproperE i₁ i₂ hi_ne hshare
  · intro w e hw
    let i : Fin m := eE e
    have hwi : AdditiveFiveTotal.incident M (eV w) i := by
      rw [hinc w i]
      simpa [i] using hw
    have ha := havoid i
    rcases hwi with h1 | h2
    · exact fun h => ha.1 (by simpa [c, i, h1] using h.symm)
    · exact fun h => ha.2 (by simpa [c, i, h2] using h.symm)

end Bridge

theorem OMA.solution : type_of% @TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed := by
  refine ⟨6, ?_⟩
  intro V _ _ G _
  exact Nat.sInf_le (simple_graph_total_colorable_add_six G)
