import FormalConjectures.ErdosProblems.«33»
import Mathlib

/-!
# Square complements via two phases and finite obstructions

The 3-adic square roots and three candidates come from donteatllamas,
September 2026, described at
https://erdosproblems.ai/wiki/problems/additive_bases/E0033/claims/2026_09_07_donteatllamas
with bound 13√2/4. Plasma AI records a different construction with upper
limit 9/2 at
https://erdosproblems.ai/wiki/problems/additive_bases/E0033/claims/2026_10_19_plasma_ai .

Here the residues 0 and 1 have one ternary schedule, while residue 2 uses
a schedule dilated by 2, with its square root of prescribed parity. We get
a uniform bound, including the additive saving of 1, for all N ≥ 1.

For the exact value use the integral in value. At height h the coefficients
are computed by a recursion of depth 5h on the least uncovered index up to
h². The number of paths is subexponential in h². Rado selection and two
positive series identify the integral. This representation does not give a
decimal evaluation, and 9/2 is only an upper bound on the optimum.
-/

open Finset Filter

namespace SquareCaps

def scale (b k : ℕ) := b * 3^k

lemma step (b k : ℕ) : scale b (k+1) = scale b k * 3 := by
  rw [scale,scale,pow_succ,mul_assoc]

lemma scale_pos {b : ℕ} (hb : 0 < b) (k : ℕ) : 0 < scale b k :=
  Nat.mul_pos hb (by positivity)

lemma scale_three {b : ℕ} (hb : 3 ∣ b) (k : ℕ) : 3 ∣ scale b k :=
  dvd_mul_of_dvd_left hb _

lemma root_unit {q r m : ℕ} (h3 : 3 ∣ q) (hm : m % 3 = 1)
    (hr : r^2 ≡ m [MOD q]) : r % 3 ≠ 0 := by
  have h : r^2 % 3 = m % 3 := hr.of_dvd h3
  intro hz
  rw [Nat.pow_mod,hz,hm] at h
  contradiction

lemma digit_lift {r : ℕ} (hu : r % 3 ≠ 0) (z : ℤ) :
    ∃ j : ℕ, (3:ℤ) ∣ z - 2 * (r:ℤ) * j := by
  by_cases h0 : 3 ∣ z
  · exact ⟨0,by simpa using h0⟩
  by_cases h1 : 3 ∣ z - 2*(r:ℤ)
  · exact ⟨1,by simpa using h1⟩
  have hr : (r:ℤ) % 3 = 1 ∨ (r:ℤ) % 3 = 2 := by omega
  have hz : z % 3 = 1 ∨ z % 3 = 2 := by omega
  refine ⟨2,?_⟩
  norm_num
  rcases hr with hr | hr <;> rcases hz with hz | hz <;> omega

lemma raise_root {q r m : ℕ} (h3 : 3 ∣ q) (hm : m % 3 = 1)
    (hr : r^2 ≡ m [MOD q]) : ∃ s : ℕ, s^2 ≡ m [MOD q*3] := by
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp hr
  obtain ⟨j,a,ha⟩ := digit_lift (root_unit h3 hm hr) z
  obtain ⟨d,hd⟩ := h3
  refine ⟨r+q*j,Nat.modEq_iff_dvd.mpr ⟨a - (d:ℤ)*j^2,?_⟩⟩
  push_cast at hz ⊢
  have hd' : (q:ℤ) = 3 * d := by exact_mod_cast hd
  linear_combination hz + (q:ℤ) * ha - (q:ℤ) * (j:ℤ)^2 * hd'

lemma lift_root {b m : ℕ} (hb : b = 3 ∨ b = 6) (hm : m % 3 = 1) (k : ℕ) :
    ∃ r : ℕ, r^2 ≡ m [MOD scale b k] := by
  induction k with
  | zero =>
    simp only [scale,pow_zero,mul_one]
    rcases hb with rfl | rfl
    · exact ⟨1, by unfold Nat.ModEq; omega⟩
    · by_cases h : m % 6 = 1
      · exact ⟨1, by unfold Nat.ModEq; omega⟩
      · exact ⟨2, by unfold Nat.ModEq; omega⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    rw [step]
    exact raise_root (scale_three (by omega) k) hm hr

lemma small_root {q m : ℕ} (hq : 0 < q) (hr : ∃ r : ℕ, r^2 ≡ m [MOD q]) :
    ∃ r : ℕ, 2*r ≤ q ∧ r^2 ≡ m [MOD q] := by
  obtain ⟨s,hs⟩ := hr
  let r := s % q
  have h : r^2 ≡ m [MOD q] := ((Nat.mod_modEq s q).pow 2).trans hs
  have hlt : r < q := Nat.mod_lt _ hq
  by_cases hh : 2*r ≤ q
  · exact ⟨r,hh,h⟩
  refine ⟨q-r,by omega, Nat.ModEq.trans ?_ h⟩
  rw [Nat.modEq_iff_dvd]
  refine ⟨2*(r:ℤ)-q,?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hlt.le]
  ring

/-- Consecutive scales differ by 3, so squared scales differ by 9. -/
lemma locate {b M : ℕ} (hb : 0 < b) (hm : b^2 ≤ M) :
    ∃ k, (scale b k)^2 ≤ M ∧ M < 9*(scale b k)^2 := by
  have hpos : 0 < b^2 := pow_pos hb _
  have hx : M/b^2 ≠ 0 := (Nat.div_pos hm hpos).ne'
  let k := Nat.log 9 (M/b^2)
  have eq : (scale b k)^2 = 9^k * b^2 := by
    rw [scale, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul, mul_comm]
    rfl
  refine ⟨k,?_,?_⟩
  · rw [eq]
    exact (Nat.le_div_iff_mul_le hpos).mp (Nat.pow_log_le_self 9 hx)
  · have h : M / b^2 < 9^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.div_lt_iff_lt_mul hpos,pow_succ',mul_assoc] at h
    rwa [eq]

lemma at_scale {b m : ℕ} (hb : b = 3 ∨ b = 6) (hm : m % 3 = 1) :
    ∃ k r, let q := scale b k
           2*r ≤ q ∧ r^2 ≡ m [MOD q] ∧ r^2 ≤ m ∧ 4*m < 9*q^2 := by
  have hp : 0 < b := by omega
  by_cases h : b^2 ≤ 4*m
  · obtain ⟨k,hl,hh⟩ := locate hp h
    obtain ⟨r,hr,he⟩ := small_root (scale_pos hp k) (lift_root hb hm k)
    have hr' := Nat.pow_le_pow_left hr 2
    exact ⟨k,r,hr,he,by nlinarith,hh⟩
  · obtain ⟨r,hr,he⟩ := small_root hp (by simpa [scale] using lift_root hb hm 0)
    have hu := root_unit (by omega) hm he
    refine ⟨0,r,?_⟩
    simp only [scale,pow_zero,mul_one]
    refine ⟨hr,he,?_,by nlinarith⟩
    have hsmall : r ≤ 2 := by omega
    unfold Nat.ModEq at he
    rcases hb with rfl | rfl <;> interval_cases r <;> norm_num at he ⊢ <;> omega

def Band (q t : ℕ) : Prop := (t%3 = 1 ∧ t ≤ 2*q) ∨ (t%3 = 2 ∧ t ≤ q)

def strand (b : ℕ) : Set ℕ :=
  {a | a = 0 ∨ ∃ k t, Band (scale b k) t ∧ a = scale b k * t}

lemma covered_small (b k t : ℕ) (ht : t ≤ scale b k) :
    scale b k * t ∈ strand b := by
  induction t using Nat.strong_induction_on generalizing k with
  | h t ih =>
    by_cases hz : t = 0
    · exact Or.inl (by simp [hz])
    by_cases h3 : t%3 = 0
    · have hlt : t/3 < t := Nat.div_lt_self (by omega) (by decide)
      have he : scale b k * t = scale b (k+1) * (t/3) := by
        rw [step, mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)]
      rw [he]
      exact ih _ hlt _ (by rw [step]; omega)
    · exact Or.inr ⟨k,t,by unfold Band; omega,rfl⟩

lemma covered_next {b k t : ℕ} (ht : t ≤ 9*scale b k) (hd : t%3 = 0) :
    scale b k * t ∈ strand b := by
  have h : t/3 ≤ scale b (k+1) := by rw [step]; omega
  have he := covered_small b (k+1) (t/3) h
  rwa [step,mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)] at he

lemma covered_mid {b k t : ℕ} (ht : t ≤ 2*scale b k) (hd : t%3 ≠ 2) :
    scale b k * t ∈ strand b := by
  by_cases h : t%3 = 0
  · exact covered_next (by omega) h
  exact Or.inr ⟨k,t,Or.inl ⟨by omega,ht⟩,rfl⟩

lemma middle_identity {q r t : ℕ} (hr : 2*r ≤ q) (ht : q ≤ t) :
    q*t+r^2 = q*(t+2*r-q) + (q-r)^2 := by
  zify [show r ≤ q by omega, show q ≤ t+2*r by omega]
  ring

lemma upper_identity {q r t : ℕ} (hr : 2*r ≤ q) (ht : 2*q ≤ t) :
    q*t+r^2 = q*(t-(q+2*r)) + (q+r)^2 := by
  zify [show q+2*r ≤ t by omega]
  ring

lemma choose_square {b k r t : ℕ} (hb : b = 3 ∨ b = 6)
    (hr : 2*r ≤ scale b k) (hu : r%3 ≠ 0) (ht : t ≤ 9 * scale b k) :
    ∃ a ∈ strand b, ∃ s, scale b k*t+r^2 = a+s^2 := by
  let q := scale b k
  have h3 : 3 ∣ q := scale_three (by omega) _
  by_cases h0 : t ≤ q
  · exact ⟨_, covered_small b k t h0,r,rfl⟩
  have hm : t+2*r-q ≤ t := by omega
  by_cases h1 : t ≤ 2*q
  · by_cases h2 : t%3 = 2
    · have he : (t+2*r-q)%3 ≠ 2 := by
        have hr' : r%3 = 1 ∨ r%3 = 2 := by omega
        rcases hr' with h | h <;> omega
      exact ⟨_, covered_mid (hm.trans h1) he, q-r,middle_identity hr (by omega)⟩
    · exact ⟨_, covered_mid h1 h2,r,rfl⟩
  have hsome : t%3 = 0 ∨ (t+2*r-q)%3 = 0 ∨ (t-(q+2*r))%3 = 0 := by
    have hr' : r%3 = 1 ∨ r%3 = 2 := by omega
    have ht' : t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 := by omega
    rcases hr' with h | h <;> rcases ht' with h' | h' | h' <;> omega
  rcases hsome with h | h | h
  · exact ⟨_,covered_next ht h,r,rfl⟩
  · exact ⟨_,covered_next (hm.trans ht) h,q-r,middle_identity hr (by omega)⟩
  · exact ⟨_,covered_next ((Nat.sub_le _ _).trans ht) h,q+r,upper_identity hr (by omega)⟩

lemma represent {b m : ℕ} (hb : b = 3 ∨ b = 6) (hm : m % 3 = 1) :
    ∃ a ∈ strand b, ∃ s, m = a+s^2 := by
  obtain ⟨k,r,hr,he,hlo,hhi⟩ := at_scale hb hm
  let q := scale b k
  have hu := root_unit (scale_three (by omega : 3 ∣ b) k) hm he
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hlo).mp he
  change m - r^2 = q*t at ht
  have eq : m = q*t+r^2 := by omega
  have hq : 0 < q := scale_pos (by omega) _
  have hbound : t ≤ 9*q := by
    apply Nat.le_of_mul_le_mul_left _ hq
    change 4*m < 9*q^2 at hhi
    nlinarith
  rw [eq]
  exact choose_square hb hr hu hbound

def shifted (b i : ℕ) := (fun x ↦ i+x) '' strand b
def basis := shifted 3 0 ∪ shifted 3 1 ∪ shifted 6 2

theorem is_basis : Erdos33.AdditiveBasisCondition basis := by
  intro n
  by_cases hn : n = 0
  · exact ⟨0,0,Or.inl (Or.inl ⟨0,Or.inl rfl,rfl⟩), by simp [hn]⟩
  have hx : ∃ i b, i ≤ n ∧ (n-i)%3 = 1 ∧ (b = 3 ∨ b = 6) ∧ shifted b i ⊆ basis := by
    have hres : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
    rcases hres with h | h | h
    · exact ⟨2,6,by omega,by omega,Or.inr rfl,fun _ h ↦ Or.inr h⟩
    · exact ⟨0,3,by omega,by omega,Or.inl rfl,fun _ h ↦ Or.inl (Or.inl h)⟩
    · exact ⟨1,3,by omega,by omega,Or.inl rfl,fun _ h ↦ Or.inl (Or.inr h)⟩
  obtain ⟨i,b,hi,hm,hb,hsub⟩ := hx
  obtain ⟨a,ha,s,hs⟩ := represent hb hm
  exact ⟨s,i+a,hsub ⟨a,ha,rfl⟩,by omega⟩

/- Counting a strand. A completed band has at most q entries. The next
band has two truncated progressions of lengths bounded separately, and
all later entries are multiples of 3q. -/

def stripe (q c L : ℕ) := (range ((L+3-c)/3)).image (fun j ↦ q*(3*j+c))

def window (q H : ℕ) := stripe q 1 (min H (2*q)) ∪ stripe q 2 (min H q)

lemma stripe_one {q t L : ℕ} (ht : t ≤ L) (h : t%3 = 1) :
    q*t ∈ stripe q 1 L :=
  mem_image.mpr ⟨t/3,mem_range.mpr (by omega),congrArg (q * ·) (by omega)⟩

lemma stripe_two {q t L : ℕ} (ht : t ≤ L) (h : t%3 = 2) :
    q*t ∈ stripe q 2 L :=
  mem_image.mpr ⟨t/3,mem_range.mpr (by omega),congrArg (q * ·) (by omega)⟩

lemma window_mem {q t H : ℕ} (hb : Band q t) (ht : t ≤ H) :
    q*t ∈ window q H := by
  rw [window,mem_union]
  rcases hb with ⟨hc,h⟩ | ⟨hc,h⟩
  · exact Or.inl (stripe_one (le_min ht h) hc)
  · exact Or.inr (stripe_two (le_min ht h) hc)

lemma stripe_card (q c L : ℕ) : (stripe q c L).card ≤ (L+3-c)/3 := by
  rw [stripe]
  exact card_image_le.trans (le_of_eq (card_range _))

lemma window_card (q H : ℕ) : (window q H).card ≤
    (min H (2*q)+3-1)/3 + (min H q+3-2)/3 :=
  (card_union_le _ _).trans (Nat.add_le_add (stripe_card _ _ _) (stripe_card _ _ _))

lemma full_card {q : ℕ} (h3 : 3 ∣ q) : (window q (2*q)).card ≤ q := by
  have h := window_card q (2*q)
  omega

def early (b : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => early b k ∪ window (scale b k) (2*scale b k)

lemma early_card {b : ℕ} (hb : 3 ∣ b) (k : ℕ) :
    2*(early b k).card + b ≤ scale b k := by
  induction k with
  | zero => simp [early,scale]
  | succ k ih =>
    rw [early,step]
    have h := (card_union_le (early b k) (window (scale b k) (2*scale b k))).trans
      (Nat.add_le_add_left (full_card (scale_three hb k)) _)
    omega

lemma early_mem {b j k t : ℕ} (h : j < k) (ht : Band (scale b j) t) :
    scale b j*t ∈ early b k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [early,mem_union]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
    · exact Or.inl (ih h')
    · exact Or.inr (window_mem ht (by unfold Band at ht; omega))

def packet (b k X : ℕ) :=
  let q := scale b k
  early b k ∪ window q (X/q) ∪ (Icc 1 (X/(3*q))).image (fun j ↦ 3*q*j)

lemma later_div {b k j : ℕ} (hj : k < j) : 3*scale b k ∣ scale b j := by
  rw [mul_comm,← step,scale,scale]
  exact mul_dvd_mul_left b (pow_dvd_pow 3 hj)

lemma packet_mem {b a X : ℕ} (hb : 0 < b) (k : ℕ)
    (ha : a ∈ strand b) (hp : 0 < a) (hx : a ≤ X) :
    a ∈ packet b k X := by
  rcases ha with rfl | ⟨j,t,ht,rfl⟩
  · omega
  rw [packet,mem_union,mem_union]
  rcases lt_trichotomy j k with h | rfl | h
  · exact Or.inl (Or.inl (early_mem h ht))
  · exact Or.inl (Or.inr (window_mem ht
      ((Nat.le_div_iff_mul_le (scale_pos hb j)).mpr (by rwa [mul_comm]))))
  · obtain ⟨u,hu⟩ := dvd_mul_of_dvd_left (later_div (b := b) h) t
    rw [hu] at hp hx ⊢
    have hu' : 0 < u := Nat.pos_of_mul_pos_left hp
    have hq := scale_pos hb k
    exact Or.inr (mem_image.mpr ⟨u,mem_Icc.mpr ⟨hu',
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])⟩,rfl⟩)

lemma packet_cost {b : ℕ} (hb : 3 ∣ b) (k X : ℕ) :
    let q := scale b k
    6*q*(packet b k X).card + 3*b*q ≤
      3*q^2 + 2*(X+min X (2*q^2)+min X (q^2)) + 6*q := by
  let q := scale b k
  let E := early b k
  let W := window q (X/q)
  let U := (Icc 1 (X/(3*q))).image (fun j ↦ 3*q*j)
  have hE : 2*E.card + b ≤ q := early_card hb k
  have hW : 3*W.card ≤ min (X/q) (2*q) + min (X/q) q + 3 := by
    have h : W.card ≤ (min (X/q) (2*q)+3-1)/3 + (min (X/q) q+3-2)/3 := window_card _ _
    generalize X/q = u at h ⊢
    omega
  have hU : U.card ≤ X/(3*q) := by
    have h : U.card ≤ (Icc 1 (X/(3*q))).card := card_image_le
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h
  have hu := (Nat.mul_le_mul_left (3*q) hU).trans (Nat.mul_div_le X (3*q))
  have h1 : q * min (X/q) (2*q) ≤ min X (2*q^2) :=
    le_min ((Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le X q))
      ((Nat.mul_le_mul_left _ (min_le_right _ _)).trans_eq (by ring))
  have h2 : q * min (X/q) q ≤ min X (q^2) :=
    le_min ((Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le X q))
      ((Nat.mul_le_mul_left _ (min_le_right _ _)).trans_eq (by ring))
  have ht : (packet b k X).card ≤ E.card + W.card + U.card :=
    (card_union_le (E ∪ W) U).trans (Nat.add_le_add_right (card_union_le _ _) _)
  change 6*q*(packet b k X).card + 3*b*q ≤
      3*q^2 + 2*(X+min X (2*q^2)+min X (q^2)) + 6*q
  linear_combination 6*q*ht + 3*q*hE + 2*q*hW + 2*hu + 2*h1 + 2*h2

def cover (k X : ℕ) :=
  packet 3 k X ∪ (packet 3 k X).image (1 + ·) ∪
    (packet 6 k X).image (2 + ·) ∪ {1,2}

lemma basis_count (k X : ℕ) :
    (basis ∩ Set.Icc 1 X).ncard ≤ 2*(packet 3 k X).card + (packet 6 k X).card + 2 := by
  have hsub : basis ∩ Set.Icc 1 X ⊆ (cover k X : Set ℕ) := by
    intro x h
    obtain ⟨hx,h1,hX⟩ := h
    simp only [mem_coe,cover,mem_union,mem_insert,mem_singleton]
    rcases hx with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩
    · exact Or.inl (Or.inl (Or.inl (packet_mem (by decide) k
        (by simpa using ha : 0+a ∈ strand 3) h1 hX)))
    · change 1+a ≤ X at hX
      by_cases hz : a = 0
      · subst a
        exact Or.inr (by simp)
      exact Or.inl (Or.inl (Or.inr (mem_image.mpr
        ⟨a,packet_mem (by decide) k ha (by omega) (by omega),rfl⟩)))
    · change 2+a ≤ X at hX
      by_cases hz : a = 0
      · subst a
        exact Or.inr (by simp)
      exact Or.inl (Or.inr (mem_image.mpr
        ⟨a,packet_mem (by decide) k ha (by omega) (by omega),rfl⟩))
  have hh := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at hh
  let A := packet 3 k X
  let B := A.image (1 + ·)
  let C := (packet 6 k X).image (2 + ·)
  have hb : B.card ≤ A.card := card_image_le
  have hc : C.card ≤ (packet 6 k X).card := card_image_le
  have hsum := (hh.trans (card_union_le (A ∪ B ∪ C) {1,2})).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_pair (by decide : (1:ℕ) ≠ 2)] at hsum
  have hab := card_union_le A B
  change _ ≤ 2*A.card + _ + 2
  omega

def budget (Q X : ℕ) := 12*Q + 5*X + 4*min X Q + 4*min X (2*Q) +
  min X (4*Q) + min X (8*Q)

lemma budget_bound (k X : ℕ) :
    6*scale 3 k*((basis ∩ Set.Icc 1 X).ncard + 1) ≤ budget ((scale 3 k)^2) X := by
  have h3 := packet_cost (by decide : 3 ∣ 3) k X
  have h6 := packet_cost (by decide : 3 ∣ 6) k X
  have heq : scale 6 k = 2*scale 3 k := by unfold scale; ring
  simp only [heq, show (2*scale 3 k)^2 = 4*(scale 3 k)^2 by ring,
    show 2*(4*(scale 3 k)^2) = 8*(scale 3 k)^2 by ring] at h6
  dsimp only at h3
  unfold budget
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  linear_combination 12*scale 3 k * (basis_count k X) + 4*h3 + h6

lemma four_ranges {Q X : ℕ} (hl : Q ≤ X) (hh : X ≤ 9*Q) :
    budget Q X ^ 2 ≤ 729*Q*X := by
  unfold budget
  rw [min_eq_right hl]
  rcases le_total X (2*Q) with h2 | h2
  · rw [min_eq_left h2,min_eq_left (by omega : X ≤ 4*Q),min_eq_left (by omega : X ≤ 8*Q)]
    zify at hl h2 ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h2),
      mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (Q:ℤ))]
  · rw [min_eq_right h2]
    rcases le_total X (4*Q) with h4 | h4
    · rw [min_eq_left h4,min_eq_left (by omega : X ≤ 8*Q)]
      zify at h2 h4 ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h4),
        mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (Q:ℤ))]
    · rw [min_eq_right h4]
      rcases le_total X (8*Q) with h8 | h8
      · rw [min_eq_left h8]
        zify at h4 h8 ⊢
        nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h8),
          mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (Q:ℤ))]
      · rw [min_eq_right h8]
        zify at h8 hh ⊢
        nlinarith [mul_nonneg (sub_nonneg.mpr h8) (sub_nonneg.mpr hh),
          mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (Q:ℤ))]

/-- Finite form with no unspecified error term. -/
theorem uniform_bound {X : ℕ} (hX : 0 < X) :
    ((basis ∩ Set.Icc 1 X).ncard : ℝ) + 1 ≤ (9/2:ℝ) * Real.sqrt X := by
  let a := (basis ∩ Set.Icc 1 X).ncard
  have hsq : 4*(a+1)^2 ≤ 81*X := by
    by_cases h : 3^2 ≤ X
    · obtain ⟨k,hl,hh⟩ := locate (by decide : 0 < 3) h
      have hb := (Nat.pow_le_pow_left (budget_bound k X) 2).trans (four_ranges hl hh.le)
      have hq := scale_pos (by decide : 0 < 3) k
      apply Nat.le_of_mul_le_mul_left (c := 9*(scale 3 k)^2) _ (by positivity)
      change (6 * scale 3 k * (a+1)) ^ 2 ≤ 729 * (scale 3 k)^2 * X at hb
      nlinarith only [hb]
    · have hcount : a ≤ X := by
        have hsub : basis ∩ Set.Icc 1 X ⊆ Set.Icc 1 X := Set.inter_subset_right
        simpa [Set.ncard_Icc_nat] using (Set.ncard_le_ncard hsub)
      nlinarith
  have hsq' : 4*((a:ℝ)+1)^2 ≤ 81*(X:ℝ) := by exact_mod_cast hsq
  change (a:ℝ)+1 ≤ _
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg X),Real.sqrt_nonneg (X:ℝ)]

/- Finite test. Probe up to h². Each node either ends or advances at
the first uncovered index using one of h+1 integer labels. The following
counts use no infinite sets of potential complements. -/

noncomputable section

def holes (h : ℕ) (S : Finset ℕ) :=
  range (h^2+1) \ S.biUnion (fun a ↦ (range (h+1)).image fun i ↦ a+i^2)

def Cap (x : ℝ) (b h : ℕ) (S : Finset ℕ) :=
  ∀ m ∈ Icc b (h^2), ((S ∩ Icc 1 m).card:ℝ) ≤ x * Real.sqrt m

open scoped Classical in
def test (x : ℝ) (b h : ℕ) (S : Finset ℕ) :=
  if Cap x b h S then 1 else 0

def tree (x : ℝ) (b h : ℕ) : ℕ → Finset ℕ → ℕ
  | 0, S => if (holes h S).Nonempty then 0 else test x b h S
  | d+1, S =>
    if hy : (holes h S).Nonempty then
      let y := (holes h S).min' hy
      ∑ i ∈ range (h+1), tree x b h d (insert (y-i^2) S)
    else test x b h S

def coeff (x : ℝ) (b j : ℕ) :=
  let h := b+j+1
  tree x b h (5*h) {0}

lemma test_pos {x : ℝ} {b h : ℕ} {S : Finset ℕ} : 0 < test x b h S ↔ Cap x b h S := by
  unfold test
  split <;> simp_all

lemma no_holes {h : ℕ} {S : Finset ℕ} (he : ¬(holes h S).Nonempty)
    {m : ℕ} (hm : m ≤ h^2) : ∃ a ∈ S, ∃ i, m = a+i^2 := by
  have hin : m ∈ S.biUnion (fun a ↦ (range (h+1)).image fun i ↦ a+i^2) := by
    by_contra hn
    exact he ⟨m,mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm),hn⟩⟩
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hin
  obtain ⟨i,_,heq⟩ := mem_image.mp h
  exact ⟨a,ha,i,heq.symm⟩

lemma valid_node {x : ℝ} {b h d : ℕ} {S : Finset ℕ} (ht : 0 < tree x b h d S) :
    ∃ B, Cap x b h B ∧ ¬(holes h B).Nonempty := by
  induction d generalizing S with
  | zero =>
    rw [tree] at ht
    split at ht
    · omega
    next hn => exact ⟨S,test_pos.mp ht,hn⟩
  | succ d ih =>
    rw [tree] at ht
    split at ht
    · obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp ht
      exact ih hi
    next hn => exact ⟨S,test_pos.mp ht,hn⟩

lemma depth_bound (x : ℝ) (b h d : ℕ) (S : Finset ℕ) : tree x b h d S ≤ (h+1)^d := by
  induction d generalizing S with
  | zero =>
    rw [tree,pow_zero]
    unfold test
    split_ifs <;> omega
  | succ d ih =>
    rw [tree]
    split
    next he =>
      refine (sum_le_sum fun _ _ ↦ ih _).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,pow_succ']
    next =>
      have : 0 < (h+1)^(d+1) := by positivity
      unfold test
      split <;> omega

/-- A coefficient at horizon h² needs no more than this many terminal
tests. The logarithm of this count is sublinear in that horizon. -/
theorem subexponential :
    (fun h : ℕ ↦ Real.log ((((h+1)^(5*h):ℕ):ℝ))) =o[atTop] (fun h ↦ (h:ℝ)^2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε he
  have ht : Tendsto (fun h : ℕ ↦ (h:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hg := (Asymptotics.isLittleO_iff.mp Real.isLittleO_log_id_atTop)
    (show 0 < ε/10 by positivity)
  filter_upwards [ht.eventually hg,eventually_ge_atTop 1] with h hl hh
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have ha : 0 ≤ Real.log ((h:ℝ)+1) := Real.log_nonneg (by linarith)
  simp only [id,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg
    (show 0 ≤ (h:ℝ)+1 by positivity)] at hl
  push_cast
  rw [Real.log_pow]
  push_cast
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (h:ℝ)),
    mul_nonneg (show 0 ≤ ε*h by positivity) (sub_nonneg.mpr hh')]

def tally (A : Set ℕ) (m : ℕ) := (A ∩ Set.Icc 1 m).ncard

lemma weight_le {S : Finset ℕ} {A : Set ℕ} (hs : (S : Set ℕ) ⊆ A) (m : ℕ) :
    (S ∩ Icc 1 m).card ≤ tally A m := by
  rw [← Set.ncard_coe_finset,coe_inter,coe_Icc]
  exact Set.ncard_le_ncard (Set.inter_subset_inter hs (Set.Subset.refl _)) ((Set.finite_Icc _ _).subset
    Set.inter_subset_right)

lemma pick {A : Set ℕ} (ha : Erdos33.AdditiveBasisCondition A)
    {h y : ℕ} {S : Finset ℕ} (hy : y ∈ holes h S) (hz : 0 ∈ S) :
    ∃ i ∈ range (h+1), y-i^2 ∈ A ∧ y-i^2 ∉ S ∧ y-i^2 ∈ Icc 1 (h^2) := by
  obtain ⟨hm,hno⟩ := mem_sdiff.mp hy
  have yle := Nat.le_of_lt_succ (mem_range.mp hm)
  obtain ⟨i,a,hA,he⟩ := ha y
  have hi : i ∈ range (h+1) := by rw [mem_range]; nlinarith
  have hn : a ∉ S := fun hs ↦ hno (mem_biUnion.mpr
    ⟨a,hs,mem_image.mpr ⟨i,hi,he.symm⟩⟩)
  have hne : a ≠ 0 := by rintro rfl; contradiction
  refine ⟨i,hi,?_⟩
  rw [show y-i^2 = a by omega]
  exact ⟨hA,hn,mem_Icc.mpr ⟨by omega,by omega⟩⟩

lemma trace_basis {x : ℝ} {b h : ℕ} {A : Set ℕ} (ha : Erdos33.AdditiveBasisCondition A)
    (hc : ∀ m ≥ b, (tally A m:ℝ) ≤ x * Real.sqrt m) (d : ℕ) (S : Finset ℕ)
    (hs : (S : Set ℕ) ⊆ A) (hz : 0 ∈ S)
    (hd : tally A (h^2) ≤ (S ∩ Icc 1 (h^2)).card + d) :
    0 < tree x b h d S := by
  induction d generalizing S with
  | zero =>
    rw [tree]
    split
    next hn =>
      obtain ⟨i,_,hi,hn',hm⟩ := pick ha (min'_mem _ hn) hz
      have hi' : (↑(insert ((holes h S).min' hn - i^2) S) : Set ℕ) ⊆ A := by
        rw [coe_insert]
        exact Set.insert_subset hi hs
      have hc' := weight_le hi' (h^2)
      rw [insert_inter_of_mem hm,card_insert_of_notMem (by simp [hn'])] at hc'
      omega
    next =>
      exact test_pos.mpr fun m hm ↦
        (Nat.cast_le.mpr (weight_le hs m)).trans (hc m (mem_Icc.mp hm).1)
  | succ d ih =>
    rw [tree]
    split
    next hn =>
      obtain ⟨i,hi,ha',hn',hm⟩ := pick ha (min'_mem _ hn) hz
      refine (sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mpr ⟨i,hi,?_⟩
      refine ih _ ?_ (mem_insert_of_mem hz) ?_
      · rw [coe_insert]
        exact Set.insert_subset ha' hs
      · rw [insert_inter_of_mem hm,card_insert_of_notMem (by simp [hn'])]
        omega
    next =>
      exact test_pos.mpr fun m hm ↦
        (Nat.cast_le.mpr (weight_le hs m)).trans (hc m (mem_Icc.mp hm).1)

lemma coeff_pos {x : ℝ} {b : ℕ} {A : Set ℕ} (ha : Erdos33.AdditiveBasisCondition A)
    (hc : ∀ m ≥ b, (tally A m:ℝ) ≤ x * Real.sqrt m) (hx : x ≤ 9/2) (j : ℕ) :
    0 < coeff x b j := by
  let h := b+j+1
  have h0 : 0 ∈ A := by
    obtain ⟨r,a,hm,he⟩ := ha 0
    have : a = 0 := by omega
    rwa [this] at hm
  have he : b ≤ h^2 := by
    have hl : b ≤ h := by unfold h; omega
    have hh : 1 ≤ h := by unfold h; omega
    nlinarith
  have hcap := hc _ he
  rw [Nat.cast_pow,Real.sqrt_sq (by positivity)] at hcap
  have hw : tally A (h^2) ≤ 5*h := by
    have hle : (tally A (h^2):ℝ) ≤ 5*h :=
      hcap.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact_mod_cast hle
  exact trace_basis ha hc (5*h) {0} (by simpa) (by simp)
    (hw.trans (Nat.le_add_left _ _))

lemma compact {x : ℝ} {b : ℕ} (hc : ∀ j, 0 < coeff x b j) :
    ∃ A : Set ℕ, Erdos33.AdditiveBasisCondition A ∧
      ∀ m ≥ b, (tally A m:ℝ) ≤ x * Real.sqrt m := by
  have he (j : ℕ) : ∃ S, Cap x b (b+j+1) S ∧ ¬ (holes (b+j+1) S).Nonempty :=
    valid_node (hc j)
  choose S hs hh using he
  let g (T : Finset ℕ) (i : ℕ) := decide (i ∈ S (T.sup id))
  obtain ⟨u,hu⟩ := Finset.rado_selection (β := fun _ : ℕ ↦ Bool) g
  let A := {i | u i = true}
  have agreement (m : ℕ) :
      ∃ j, m ≤ (b+j+1)^2 ∧ ∀ i ≤ m, i ∈ A ↔ i ∈ S j := by
    obtain ⟨T,hT,ht⟩ := hu (range (m+1))
    have hm : m ≤ T.sup id := le_sup (f := id) (hT (mem_range.mpr (by omega : m < m+1)))
    have hle : m ≤ b + T.sup id + 1 := by omega
    refine ⟨T.sup id,by nlinarith,?_⟩
    intro i hi
    change u i = true ↔ i ∈ S (T.sup id)
    rw [ht i (mem_range.mpr (by omega))]
    simp [g]
  refine ⟨A,?_,?_⟩
  · intro m
    obtain ⟨j,hm,hj⟩ := agreement m
    obtain ⟨a,ha,i,hi⟩ := no_holes (hh j) hm
    exact ⟨i,a,(hj a (by omega)).mpr ha,hi⟩
  · intro m hm
    obtain ⟨j,hj,he⟩ := agreement m
    have heq : A ∩ Set.Icc 1 m = ↑(S j ∩ Icc 1 m) := by
      rw [coe_inter,coe_Icc]
      ext i
      simp only [Set.mem_inter_iff,Set.mem_Icc,mem_coe]
      by_cases hi : i ≤ m
      · rw [he i hi]
      · simp [hi]
    rw [tally,heq,Set.ncard_coe_finset]
    exact hs j m (mem_Icc.mpr ⟨hm,hj⟩)

def ratio (A : Set ℕ) (m : ℕ) : EReal := (tally A m : EReal) / (Real.sqrt m : EReal)
def optimum : EReal :=
  ⨅ A : {A : Set ℕ | Erdos33.AdditiveBasisCondition A}, limsup (ratio A.1) atTop

lemma ratio_eq (A : Set ℕ) (m : ℕ) :
    ratio A m = ↑((tally A m:ℝ) / Real.sqrt m) := by rw [ratio,EReal.coe_div,EReal.coe_natCast]

lemma ratio_le {A : Set ℕ} {m : ℕ} (hm : 0 < m) {x : ℝ} :
    ratio A m ≤ (x:EReal) ↔ (tally A m:ℝ) ≤ x * Real.sqrt m := by
  rw [ratio_eq, EReal.coe_le_coe_iff,div_le_iff₀ (by positivity)]

lemma lim_le {A : Set ℕ} {b : ℕ} {x : ℝ}
    (h : ∀ m ≥ b, (tally A m:ℝ) ≤ x * Real.sqrt m) :
    limsup (ratio A) atTop ≤ (x:EReal) := by
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop b,eventually_gt_atTop 0] with m hm hpos
  exact (ratio_le hpos).mpr (h _ hm)

theorem opt_le : optimum ≤ ((9/2:ℝ):EReal) := by
  refine (iInf_le (fun A : {A : Set ℕ | Erdos33.AdditiveBasisCondition A} ↦
    limsup (ratio A.1) atTop) ⟨basis,is_basis⟩).trans ?_
  apply lim_le (b := 1)
  intro m hm
  have hu := uniform_bound hm
  change ((basis ∩ Set.Icc 1 m).ncard:ℝ) ≤ _
  linarith

lemma opt_nonneg : 0 ≤ optimum := by
  apply le_iInf
  intro A
  refine le_limsup_of_le (h := ?_)
  intro z hz
  obtain ⟨m,hm⟩ := hz.exists
  refine le_trans ?_ hm
  rw [ratio_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  positivity

lemma opt_real : (optimum.toReal:EReal) = optimum := EReal.coe_toReal
  (opt_le.trans_lt (EReal.coe_lt_top _)).ne
  ((show (⊥:EReal) < 0 by exact_mod_cast EReal.bot_lt_coe 0).trans_le opt_nonneg).ne'

lemma below_opt {x : ℝ} (hx : x < optimum.toReal) (b : ℕ) : ∃ j, coeff x b j = 0 := by
  by_contra! h
  obtain ⟨A,ha,hcap⟩ := compact (b := b) (x := x) (fun j ↦ Nat.pos_of_ne_zero (h j))
  have hle : optimum ≤ (x:EReal) :=
    (iInf_le (fun A : {A : Set ℕ | Erdos33.AdditiveBasisCondition A} ↦
      limsup (ratio A.1) atTop) ⟨A,ha⟩).trans (lim_le hcap)
  rw [← opt_real,EReal.coe_le_coe_iff] at hle
  exact (not_le.mpr hx) hle

lemma above_opt {x : ℝ} (hx : optimum.toReal < x) (h9 : x ≤ 9/2) :
    ∃ d, ∀ b ≥ d, ∀ j, 0 < coeff x b j := by
  have hlt : optimum < (x:EReal) := by rwa [← opt_real,EReal.coe_lt_coe_iff]
  obtain ⟨A,hA⟩ := iInf_lt_iff.mp hlt
  have he := eventually_lt_of_limsup_lt hA
  obtain ⟨d,hd⟩ := eventually_atTop.1 he
  refine ⟨d+1,fun b hb j ↦ coeff_pos A.2 ?_ h9 j⟩
  exact fun m hm ↦ (ratio_le (by omega : 0 < m)).mp (hd m (by omega)).le

/- The value uses only an integral of two positive reciprocal series of
the finite tree counts. In the extended nonnegative reals, a zero count
has infinite reciprocal. If all counts at a given b are positive, the
inner sum is bounded by 2. This normalization makes dependence on path
multiplicity harmless. -/

open MeasureTheory
open scoped ENNReal

def innerWeight (x : ℝ) (b : ℕ) : ℝ≥0∞ :=
  (1 + ∑' j : ℕ, ((2:ℝ≥0∞)^j * (coeff x b j:ℝ≥0∞))⁻¹)⁻¹

def signal (x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x ∧ x ≤ 9/2 then (1 + ∑' b : ℕ, innerWeight x b)⁻¹ else 0

def value : ℝ := (∫⁻ x : ℝ, signal x).toReal

lemma vanishes {x : ℝ} (hx : x < optimum.toReal) (b : ℕ) : innerWeight x b = 0 := by
  obtain ⟨j,hj⟩ := below_opt hx b
  have ht : (∑' i : ℕ, ((2:ℝ≥0∞)^i * (coeff x b i:ℝ≥0∞))⁻¹) = ∞ :=
    ENNReal.tsum_eq_top_of_eq_top ⟨j,by simp [hj]⟩
  simp [innerWeight, ht]

lemma inner_pos {x : ℝ} {b : ℕ} (h : ∀ j, 0 < coeff x b j) :
    ((1+2:ℝ≥0∞))⁻¹ ≤ innerWeight x b := by
  rw [innerWeight,ENNReal.inv_le_inv]
  apply add_le_add_right
  refine le_trans ?_ (le_of_eq ENNReal.tsum_geometric_two)
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← ENNReal.inv_pow,ENNReal.inv_le_inv]
  exact le_mul_of_one_le_right' (by exact_mod_cast (show 1 ≤ coeff x b j from h j))

lemma explodes {x : ℝ} (hx : optimum.toReal < x) (h9 : x ≤ 9/2) :
    (∑' b, innerWeight x b) = ∞ := by
  obtain ⟨d,hd⟩ := above_opt hx h9
  apply top_unique
  calc
    ∞ = ∑' _ : ℕ, ((1+2:ℝ≥0∞))⁻¹ :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
    _ ≤ ∑' k : ℕ, innerWeight x (k+d) :=
      ENNReal.tsum_le_tsum fun k ↦ inner_pos (hd _ (by omega))
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun k : ℕ ↦ k+d) (by intros a b h; dsimp at h; omega) (innerWeight x)

theorem value_eq : value = optimum.toReal := by
  have h9 : optimum.toReal ≤ 9/2 := EReal.coe_le_coe_iff.mp (opt_real ▸ opt_le)
  have hl : (Set.Ico 0 optimum.toReal).indicator (fun _ ↦ (1:ℝ≥0∞)) ≤ signal := by
    intro x
    by_cases hx : x ∈ Set.Ico 0 optimum.toReal
    · have hz : (∑' b, innerWeight x b) = 0 :=
        ENNReal.tsum_eq_zero.mpr (vanishes hx.2)
      rw [Set.indicator_of_mem hx, signal,if_pos ⟨hx.1,hx.2.le.trans h9⟩,hz]
      simp
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have hu : signal ≤ (Set.Icc 0 optimum.toReal).indicator (fun _ ↦ (1:ℝ≥0∞)) := by
    intro x
    rw [signal]
    split
    next hx =>
      rcases le_or_gt x optimum.toReal with h | h
      · rw [Set.indicator_of_mem (show x ∈ Set.Icc 0 optimum.toReal from ⟨hx.1,h⟩)]
        exact ENNReal.inv_le_one.mpr (by rw [add_comm]; exact le_add_self)
      · rw [explodes h hx.2]
        simp
    next => exact zero_le
  have low := lintegral_mono (μ := volume) hl
  have high := lintegral_mono (μ := volume) hu
  rw [lintegral_indicator measurableSet_Ico,setLIntegral_const,one_mul,Real.volume_Ico,sub_zero] at low
  rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,one_mul,Real.volume_Icc,sub_zero] at high
  rw [value,le_antisymm high low,ENNReal.toReal_ofReal (EReal.toReal_nonneg opt_nonneg)]

end
end SquareCaps

noncomputable def OMA.answer : EReal := ↑SquareCaps.value

theorem OMA.solution : Erdos33.erdos_33.answer = OMA.answer →
    type_of% @Erdos33.erdos_33 := by
  intro h
  rw [h, OMA.answer, SquareCaps.value_eq, SquareCaps.opt_real]
  rfl
