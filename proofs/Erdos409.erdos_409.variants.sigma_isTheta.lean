import FormalConjectures.ErdosProblems.«409»
import Mathlib

/-!
# A sparse modular index for the divisor-sum iteration

This answers the two-sided question by exact recovery, with a
space versus query bound. For a cutoff N = 2^k walk up to the first
fixed point or first value ≥ N. The shared index for *all* starts
below N consists only of residue labels and short sets of integers.
It occupies o(N) bits and supports a query with O((1+log N)^4)
successor evaluations, given the prepared index. The bit count does
not include transient workspace for building the index.

For each of several prime-power moduli, assign terminal phase zero below
the cutoff and N on overflow. Every moving point is one phase ahead
of its successor. Save just a sparse class. Every segment at least
one period long sees the class unless it stops first. Recover the
initial phases from these observations on a common short walk, then
combine by the Chinese remainder theorem. The only data retained
from each coloring are its selected label and the keys carrying that
label. The length itself is never tabulated.

More precisely, put K = 2k+4. Use all primes p ≤ K with period the
first p-power strictly greater than K³. These periods are ≤ K⁴, and
their product is at least 2N by the binomial lower bound on the lcm.
The packed index has at most (4K + (k+1)⌊N/K³⌋)K bits. The common
walk needs at most K⁴ transitions. Each row uses binary search with
at most k+1 word probes per visited key. These bounds are for queries
with the index, with random access to its words. The Lean definitions
describe the arithmetic and prove correctness, without serving as an
optimized implementation of the reverse sweep or a machine cost model.

Results in the upper half of the output range signal overflow.
Consequently the formula for an unrestricted input has support in at
most one dyadic shell. Termination, assumed by the question, assures
that recovery occurs at a finite cutoff. We claim no bound on this
cutoff purely from the size of the input. The exact formula here uses
a separate construction from the earlier mass propagation solution
for the conditional exact variant.
-/

open Finset Filter
open scoped Function Asymptotics ArithmeticFunction.sigma

namespace SigmaIndex

def step (x : ℕ) := (∑ d ∈ x.divisors, d) - 1

lemma step_eq : step = fun x ↦ σ 1 x - 1 := by
  funext x
  rw [step,ArithmeticFunction.sigma_one_apply]

/-- Overflow and stationary inputs are fixed. -/
def edge (N x : ℕ) := if x < N ∧ x < step x then step x else x

lemma edge_cases (N x : ℕ) :
    edge N x = x ∨ (x < N ∧ x < edge N x) := by
  unfold edge
  split <;> tauto

def base (N x : ℕ) := if N ≤ x then N else 0

/-- A reverse sweep, using one modular increment per nonstationary vertex. -/
def phase (N m x : ℕ) : ℕ :=
  if h : x < N ∧ x < edge N x then (phase N m (edge N x)+1)%m else base N x % m
termination_by N-x
decreasing_by omega

lemma phase_fixed {N m x : ℕ} (h : edge N x = x) : phase N m x = base N x % m := by
  rw [phase,dif_neg (by omega)]

lemma phase_edge {N m x : ℕ} (h : edge N x ≠ x) :
    phase N m x = (phase N m (edge N x)+1)%m := by
  rw [phase,dif_pos ((edge_cases N x).resolve_left h)]

lemma phase_lt {N m x : ℕ} (hm : 0 < m) : phase N m x < m := by
  rw [phase]
  split
  · exact Nat.mod_lt _ hm
  · exact Nat.mod_lt _ hm

def bucket (N m b : ℕ) : Finset ℕ := (range N).filter (fun x ↦ phase N m x = b)

def light (N m : ℕ) : Finset ℕ :=
  (range m).filter (fun b ↦ m*(bucket N m b).card ≤ N)

lemma available {N m : ℕ} (hm : 0 < m) : (light N m).Nonempty := by
  have hf : Set.MapsTo (phase N m) ↑(range N) ↑(range m) :=
    fun _ _ ↦ mem_range.mpr (phase_lt hm)
  have he : ∑ b ∈ range m, (bucket N m b).card = N :=
    (card_eq_sum_card_fiberwise hf).symm.trans (card_range _)
  have hs : ∑ b ∈ range m, m*(bucket N m b).card ≤ ∑ _b ∈ range m, N := by
    rw [← mul_sum,he,sum_const,card_range,smul_eq_mul]
  obtain ⟨b,hb,h⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne') hs
  exact ⟨b,mem_filter.mpr ⟨hb,h⟩⟩

def label (N m : ℕ) := if h : 0 < m then (light N m).min' (available h) else 0

def marks (N m : ℕ) : Finset ℕ := bucket N m (label N m)

lemma label_spec {N m : ℕ} (hm : 0 < m) : label N m < m ∧ m*(marks N m).card ≤ N := by
  have h : label N m ∈ light N m := by rw [label,dif_pos hm]; exact min'_mem _ _
  exact ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma mark_spec {N m x : ℕ} (h : edge N x ≠ x) :
    x ∈ marks N m ↔ phase N m x = label N m := by
  rw [marks,bucket,mem_filter,mem_range,and_iff_right ((edge_cases N x).resolve_left h).1]

/-- Number of modular decrements to reach b from a. -/
def delay (m b a : ℕ) := if b ≤ a then a-b else a+m-b

lemma delay_lt {m b a : ℕ} (ha : a < m) (hb : b < m) : delay m b a < m := by
  unfold delay
  split <;> omega

lemma delay_step {m b a : ℕ} (ha : a < m) (hb : b < m) (hne : (a+1)%m ≠ b) :
    delay m b ((a+1)%m) = delay m b a + 1 := by
  rcases lt_or_eq_of_le (show a+1 ≤ m by omega) with h|h
  · rw [Nat.mod_eq_of_lt h] at hne ⊢
    unfold delay
    split_ifs <;> omega
  · rw [h,Nat.mod_self] at hne ⊢
    unfold delay
    split_ifs <;> omega

/-- Query a row using only its label and marked set. The first
argument of the recursion is the budget of successor probes. -/
def inspect (f : ℕ → ℕ) (N m b : ℕ) (s : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, x => base N x % m
  | t+1, x =>
    if f x = x then base N x % m else if x ∈ s then b else (inspect f N m b s t (f x)+1)%m

lemma inspect_ok {N m : ℕ} (hm : 0 < m) (t x : ℕ)
    (h : delay m (label N m) (phase N m x) < t) :
    inspect (edge N) N m (label N m) (marks N m) t x = phase N m x := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    rw [inspect]
    by_cases he : edge N x = x
    · rw [if_pos he,phase_fixed he]
    simp only [if_neg he,mark_spec he]
    by_cases hb : phase N m x = label N m
    · rw [if_pos hb,hb]
    rw [if_neg hb,phase_edge he]
    rw [phase_edge he] at h hb
    rw [delay_step (phase_lt hm) (label_spec hm).1 hb] at h
    rw [ih _ (by omega)]

/-- Two walks agreeing through the inspected transitions need
exactly the same arithmetic data from the row. -/
lemma local_query {f g : ℕ → ℕ} {t x : ℕ} {N m b : ℕ} {s : Finset ℕ}
    (h : ∀ i < t, f (f^[i] x) = g (f^[i] x)) :
    inspect f N m b s t x = inspect g N m b s t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have hx : f x = g x := h 0 (by omega)
    have h₁ := ih (x:=f x) fun i hi ↦ by
      rw [← Function.iterate_succ_apply]
      exact h _ (by omega)
    simp only [inspect]
    rw [h₁,hx]

end SigmaIndex

/- Prime powers with a short common observation window and a long
product. -/

open Finset Filter
open scoped Function Asymptotics ArithmeticFunction.sigma

namespace SigmaIndex

def width (k : ℕ) := 2*k+4
def primes (k : ℕ) := (width k).primesLE
def period (k p : ℕ) := p^(Nat.log p ((width k)^3) + 1)

lemma width_pos (k : ℕ) : 0 < width k := by unfold width; omega

lemma prime_mem {k p : ℕ} (hp : p ∈ primes k) : p.Prime :=
  Nat.prime_of_mem_primesLE hp

lemma many_bits (k : ℕ) : width k + 1 ≤ 2^(k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have he : 2^(k+1+3) = 2^(k+3)*2 := pow_succ _ _
    unfold width at *
    omega

lemma periods {k p : ℕ} (hp : p ∈ primes k) :
    width k^3 < period k p ∧ period k p ≤ width k^4 := by
  have hw := width_pos k
  refine ⟨Nat.lt_pow_succ_log_self (prime_mem hp).one_lt _,?_⟩
  rw [period,pow_succ,pow_succ (width k) 3]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity)) (Nat.le_of_mem_primesLE hp)

lemma periods_pos (k : ℕ) : ∀ p ∈ primes k, period k p ≠ 0 :=
  fun _ hp ↦ (lt_of_le_of_lt (Nat.zero_le _) (periods hp).1).ne'

lemma separate (k : ℕ) : Set.Pairwise (↑(primes k)) (Nat.Coprime on period k) := by
  intro p hp q hq hne
  exact ((Nat.coprime_primes (prime_mem hp) (prime_mem hq)).mpr hne).pow _ _

lemma coverage (k : ℕ) : 2^(k+1) ≤ ∏ p ∈ primes k, period k p := by
  suffices h : 2^(k+1) ≤ (width k).lcmUpto by
    rw [Nat.lcmUpto_eq_prod_pow_log] at h
    refine h.trans (prod_le_prod' fun p hp ↦ ?_)
    have hw := width_pos k
    have h₁ : width k ≤ width k^3 := by
      exact Nat.le_self_pow (by decide) _
    exact (Nat.pow_log_le_self p hw.ne').trans (h₁.trans (periods hp).1.le)
  have h := Chebyshev.two_pow_le_mul_lcmUpto (width k)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^(k+3))
  rw [← pow_add,show k+3+(k+1) = width k by unfold width; omega]
  exact h.trans (Nat.mul_le_mul_right _ (many_bits k))

def combine (k : ℕ) (a : ℕ → ℕ) : ℕ :=
  (Nat.chineseRemainderOfFinset a (period k) (primes k) (periods_pos k) (separate k)).val

lemma combine_eq {k d : ℕ} {a : ℕ → ℕ} (hd : d < 2^(k+1))
    (ha : ∀ p ∈ primes k, a p = d % period k p) : combine k a = d := by
  have h₁ (p : ℕ) (hp : p ∈ primes k) : combine k a ≡ d [MOD period k p] := by
    have h := (Nat.chineseRemainderOfFinset a _ _ (periods_pos k) (separate k)).property p hp
    rw [ha p hp] at h
    exact h.trans (Nat.mod_mod _ _)
  have h₂ : (∏ p ∈ primes k, (period k p:ℤ)) ∣ (d:ℤ) - combine k a := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hne
      exact (separate k hp hq hne).isCoprime
    · intro p hp
      exact Nat.modEq_iff_dvd.mp (h₁ p hp)
  rw [← Nat.cast_prod] at h₂
  exact (Nat.modEq_iff_dvd.mpr h₂).eq_of_lt_of_lt
    (Nat.chineseRemainderOfFinset_lt_prod _ _ (periods_pos k) (separate k))
    (hd.trans_le (coverage k))

def walk (f : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | t+1, x => if f x = x then [x] else x :: walk f t (f x)

lemma walk_length (f : ℕ → ℕ) (t x : ℕ) : (walk f t x).length ≤ t+1 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [walk]
    split
    · simp
    · rw [List.length_cons]; exact Nat.succ_le_succ (ih _)

def observe (N m b : ℕ) (s : Finset ℕ) : List ℕ → ℕ
  | [] => 0
  | [x] => base N x % m
  | x::y::z =>
    if y = x then base N x % m else if x ∈ s then b else (observe N m b s (y::z)+1)%m

lemma observe_walk (N m b : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (t x : ℕ) :
    observe N m b s (walk f t x) = inspect f N m b s t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have h₀ : ∃ z, walk f t (f x) = f x :: z := by
      cases t with
      | zero => exact ⟨[],rfl⟩
      | succ => rw [walk]; split <;> exact ⟨_,rfl⟩
    obtain ⟨z,hz⟩ := h₀
    rw [walk,inspect]
    split
    · rfl
    next hx => rw [hz,observe,if_neg hx,← hz,ih]

def records (k p : ℕ) : ℕ × Finset ℕ :=
  (label (2^k) (period k p),marks (2^k) (period k p))

lemma row_correct {k p : ℕ} (hp : p ∈ primes k) (x : ℕ) :
    observe (2^k) (period k p) (records k p).1 (records k p).2
      (walk (edge (2^k)) (width k^4) x) = phase (2^k) (period k p) x := by
  have hm : 0 < period k p := Nat.pos_of_ne_zero (periods_pos k p hp)
  rw [observe_walk]
  apply inspect_ok hm
  exact (delay_lt (phase_lt hm) (label_spec hm).1).trans_le (periods hp).2

end SigmaIndex

/- Fixed-width records with binary search on padded rows. -/

open Finset Filter
open scoped Function Asymptotics ArithmeticFunction.sigma

namespace SigmaIndex

def slots (k : ℕ) := 2^k / (width k)^3

/-- A sorted row padded by an out-of-range sentinel. -/
def word (N : ℕ) (s : Finset ℕ) (i : ℕ) :=
  if h : i < s.card then s.orderEmbOfFin rfl ⟨i,h⟩ else N

lemma word_bound {N : ℕ} {s : Finset ℕ} (hs : s ⊆ range N) (i : ℕ) :
    word N s i ≤ N := by
  unfold word
  split
  · exact (mem_range.mp (hs (orderEmbOfFin_mem s _ _))).le
  · exact le_rfl

lemma word_order {N : ℕ} {s : Finset ℕ} (hs : s ⊆ range N) : Monotone (word N s) := by
  intro i j hij
  by_cases hj : j < s.card
  · have hi := hij.trans_lt hj
    rw [word,dif_pos hi,word,dif_pos hj]
    exact (s.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr hij)
  · conv_rhs => rw [word,dif_neg hj]
    exact word_bound hs _

lemma word_spec {N x : ℕ} {s : Finset ℕ} (hs : s ⊆ range N) :
    (x < N ∧ ∃ i, 0 ≤ i ∧ i < 0 + N ∧ word N s i = x) ↔ x ∈ s := by
  constructor
  · rintro ⟨hx,i,_,_,hi⟩
    unfold word at hi
    split at hi
    · rw [← hi]
      exact orderEmbOfFin_mem _ _ _
    · omega
  · intro hx
    have h₁ : x ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]
      exact hx
    obtain ⟨i,hi⟩ := h₁
    have h₂ := (card_le_card hs).trans_eq (card_range N)
    refine ⟨mem_range.mp (hs hx),i.val,Nat.zero_le _,?_,?_⟩
    · rw [zero_add]; exact i.isLt.trans_le h₂
    · rw [word,dif_pos i.isLt]; exact hi

/-- Test an interval of 2^b consecutive positions with b+1 probes. -/
def locate (v : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → Bool
  | 0, i => decide (v i = x)
  | b+1, i => if x < v (i+2^b) then locate v x b i else locate v x b (i+2^b)

lemma locate_spec {v : ℕ → ℕ} (hv : Monotone v) (x b i : ℕ) :
    locate v x b i = true ↔ ∃ j, i ≤ j ∧ j < i+2^b ∧ v j = x := by
  induction b generalizing i with
  | zero =>
    rw [locate,decide_eq_true_eq,pow_zero]
    constructor
    · exact fun h ↦ ⟨i,le_rfl,by omega,h⟩
    · rintro ⟨j,hj,hj',h⟩
      rwa [show i = j by omega]
  | succ b ih =>
    rw [locate,pow_succ]
    split
    next hl =>
      rw [ih]
      constructor
      · rintro ⟨j,hj,hj',h⟩
        exact ⟨j,hj,by omega,h⟩
      · rintro ⟨j,hj,hj',h⟩
        refine ⟨j,hj,?_,h⟩
        exact lt_of_not_ge (fun h' ↦ hl.not_ge ((hv h').trans_eq h))
    next hr =>
      rw [ih]
      constructor
      · rintro ⟨j,hj,hj',h⟩
        exact ⟨j,by omega,by omega,h⟩
      · rintro ⟨j,hj,hj',h⟩
        rcases le_or_gt (i+2^b) j with ht|ht
        · exact ⟨j,ht,by omega,h⟩
        · exact ⟨i+2^b,le_rfl,by omega,le_antisymm (le_of_not_gt hr) (h ▸ hv ht.le)⟩

abbrev Archive (k : ℕ) := ↥(primes k) →
  Fin (2^(4*width k)) × (Fin (slots k) → Fin (2^(k+1)))

lemma row_bounds {k p : ℕ} (hp : p ∈ primes k) :
    (records k p).1 < 2^(4*width k) ∧
    (records k p).2 ⊆ range (2^k) ∧ (records k p).2.card ≤ slots k := by
  obtain ⟨h₁,h₂⟩ := label_spec (N:=2^k) (Nat.pos_of_ne_zero (periods_pos k p hp))
  have h₃ : width k^4 ≤ 2^(4*width k) := by
    rw [mul_comm 4, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  refine ⟨h₁.trans_le ((periods hp).2.trans h₃),filter_subset _ _,?_⟩
  apply (Nat.le_div_iff_mul_le (pow_pos (width_pos k) 3)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (periods hp).1.le).trans h₂

def save (k : ℕ) : Archive k := fun p ↦
  (⟨(records k p).1,(row_bounds p.property).1⟩,fun i ↦
    ⟨word (2^k) (records k p).2 i,
      (word_bound (row_bounds p.property).2.1 i).trans_lt
        (by rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) (by decide))⟩)

def access {k : ℕ} (a : Archive k) (p : ↥(primes k)) (i : ℕ) :=
  if h : i < slots k then ((a p).2 ⟨i,h⟩).val else 2^k

lemma access_eq {k : ℕ} (p : ↥(primes k)) :
    access (save k) p = word (2^k) (records k p).2 := by
  funext i
  rw [access]
  split
  · rfl
  next hi =>
    rw [word,dif_neg (fun h ↦ hi (h.trans_le (row_bounds p.property).2.2))]

def marked {k : ℕ} (a : Archive k) (p : ↥(primes k)) (x : ℕ) :=
  decide (x < 2^k) && locate (access a p) x k 0

lemma marked_eq {k : ℕ} (p : ↥(primes k)) (x : ℕ) :
    marked (save k) p x = true ↔ x ∈ (records k p).2 := by
  have hs := (row_bounds p.property).2.1
  rw [marked,access_eq,Bool.and_eq_true,decide_eq_true_eq,locate_spec (word_order hs)]
  exact word_spec hs

def residue {k : ℕ} (a : Archive k) (p : ↥(primes k)) : List ℕ → ℕ
  | [] => 0
  | [x] => base (2^k) x % period k p
  | x::y::z =>
    if y = x then base (2^k) x % period k p else if marked a p x then (a p).1.val
    else (residue a p (y::z)+1)%(period k p)

lemma residue_eq {k : ℕ} (p : ↥(primes k)) (w : List ℕ) :
    residue (save k) p w = observe (2^k) (period k p) (records k p).1 (records k p).2 w := by
  induction w with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y z =>
      rw [residue,observe,ih]
      simp only [marked_eq]
      rfl

def lookup {k : ℕ} (a : Archive k) (w : List ℕ) :=
  combine k (fun p ↦ if h : p ∈ primes k then residue a ⟨p,h⟩ w else 0)

def recover (k x : ℕ) :=
  lookup (save k) (walk (edge (2^k)) (width k^4) x)

lemma bit_count (k : ℕ) : Fintype.card (Archive k) =
    2^((4*width k + (k+1)*slots k)*(primes k).card) := by
  simp only [Archive,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  rw [← pow_mul, ← pow_add, ← pow_mul]

end SigmaIndex

/- The whole shared archive, including all padding, uses sublinear
space in bits. -/

open Finset Filter
open scoped Function Asymptotics ArithmeticFunction.sigma

namespace SigmaIndex

def bits (k : ℕ) := (4*width k + (k+1)*slots k)*(primes k).card

lemma rows (k : ℕ) : (primes k).card ≤ width k := by
  have h : primes k ⊆ Ioc 0 (width k) := fun p hp ↦ mem_Ioc.mpr
    ⟨(prime_mem hp).pos,Nat.le_of_mem_primesLE hp⟩
  simpa using card_le_card h

lemma budget (k : ℕ) : width k * bits k ≤ 4*(width k)^3 + 2^k := by
  have h₁ : k+1 ≤ width k := by unfold width; omega
  have h₂ : slots k * width k^3 ≤ 2^k := Nat.div_mul_le_self _ _
  calc
    _ ≤ width k * ((4*width k + (width k)*slots k)*width k) := by
      unfold bits
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ h₁) _) (rows k))
    _ = 4*width k^3 + slots k * width k^3 := by ring
    _ ≤ 4*width k^3 + 2^k := by omega

theorem storage : (fun k ↦ (bits k:ℝ)) =o[atTop] (fun k : ℕ ↦ (2:ℝ)^k) := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 3 (by norm_num : (1:ℝ)<2)
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro u hu
  filter_upwards [eventually_ge_atTop (4:ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (109/u),
    Asymptotics.isLittleO_iff.mp h (by norm_num : (0:ℝ)<1)] with k hk hlarge hp
  have hw : (0:ℝ) < width k := by exact_mod_cast width_pos k
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (width k:ℝ) ≤ 3*k := by unfold width; push_cast; linarith
  have h₂ : (k:ℝ) ≤ width k := by unfold width; push_cast; linarith
  have h₃ : 109 ≤ (width k:ℝ) * u := (div_le_iff₀ hu).mp (hlarge.trans h₂)
  have h₄ : (width k:ℝ) * bits k ≤ 4*(width k:ℝ)^3 + (2:ℝ)^k :=
    by exact_mod_cast budget k
  have h₅ : (k:ℝ)^3 ≤ (2:ℝ)^k := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)^3),
      abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k),one_mul] using hp
  rw [Real.norm_natCast,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply le_of_mul_le_mul_left _ hw
  linarith only [h₄,h₅,pow_le_pow_left₀ hw.le h₁ 3,
    mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (2:ℝ)^k)]

end SigmaIndex

/- Exact reconstruction and merging of paths. -/

open Finset Filter
open scoped Function Asymptotics ArithmeticFunction.sigma

namespace SigmaIndex

inductive Run (f : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop where
  | done {x : ℕ} (h : f x = x) : Run f x 0 x
  | move {x r z : ℕ} (h : x < f x) (tail : Run f (f x) r z) : Run f x (r+1) z

lemma Run.starts_le {f : ℕ → ℕ} {x r z : ℕ} (h : Run f x r z) : x ≤ z := by
  induction h with
  | done => exact le_rfl
  | move h _ ih => exact h.le.trans ih

lemma exists_run (N x : ℕ) : ∃ r z, Run (edge N) x r z := by
  rcases edge_cases N x with he|⟨hx,hx'⟩
  · exact ⟨0,x,.done he⟩
  · obtain ⟨r,z,hr⟩ := exists_run N (edge N x)
    exact ⟨r+1,z,.move hx' hr⟩
termination_by N-x
decreasing_by omega

lemma Run.short {N x r z : ℕ} (h : Run (edge N) x r z) : r ≤ N-x := by
  induction h with
  | done => omega
  | @move x r z hx _ ih =>
    have h₁ := ((edge_cases N x).resolve_left hx.ne').1
    omega

lemma Run.residues {N x r z : ℕ} (h : Run (edge N) x r z) (m : ℕ) :
    phase N m x = (base N z + r) % m := by
  induction h with
  | done hf => rw [phase_fixed hf,add_zero]
  | move hx _ ih =>
    rw [phase_edge hx.ne',ih,Nat.mod_add_mod,add_assoc]

/-- The second half of the output alphabet signals an exit from the
table. The same query recovers the exact length in either case. -/
theorem recover_eq {k x r z : ℕ} (hx : 0<x) (hr : Run (edge (2^k)) x r z) :
    recover k x = base (2^k) z + r := by
  have h₁ : base (2^k) z + r < 2^(k+1) := by
    have h₂ := hr.short
    have h₃ : 0 < 2^k := by positivity
    rw [pow_succ]
    unfold base
    split <;> omega
  apply combine_eq h₁
  intro p hp
  rw [dif_pos hp,residue_eq,row_correct hp,hr.residues]

theorem finite_correct (k x : ℕ) (hx : 0<x) :
    ∃ r z, Run (edge (2^k)) x r z ∧
      recover k x = if z < 2^k then r else 2^k+r := by
  obtain ⟨r,z,hr⟩ := exists_run (2^k) x
  refine ⟨r,z,hr,?_⟩
  rw [recover_eq hx hr,base]
  split_ifs <;> omega

lemma transport {k x : ℕ} (hx : 0<x) (d : ℕ)
    (hm : ∀ i < d, (edge (2^k))^[i] x < (edge (2^k))^[i+1] x) :
    recover k x = recover k ((edge (2^k))^[d] x) + d := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have h₁ : x < edge (2^k) x := hm 0 (by omega)
    have h₂ := ih (hx.trans h₁) fun i hi ↦ by
      rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply]
      exact hm (i+1) (by omega)
    obtain ⟨r,z,hr⟩ := exists_run (2^k) (edge (2^k) x)
    rw [Function.iterate_succ_apply,recover_eq hx (.move h₁ hr)]
    rw [recover_eq (hx.trans h₁) hr] at h₂
    omega

/-- Two starts arrive at the same point, without stationary steps.
Two queries detect the difference of arrival times. -/
theorem alignment {k x y i j : ℕ} (hx : 0<x) (hy : 0<y)
    (h₁ : ∀ t < i, (edge (2^k))^[t] x < (edge (2^k))^[t+1] x)
    (h₂ : ∀ t < j, (edge (2^k))^[t] y < (edge (2^k))^[t+1] y)
    (h₃ : (edge (2^k))^[i] x = (edge (2^k))^[j] y) :
    recover k x + j = recover k y + i := by
  rw [transport hx i h₁,transport hy j h₂,h₃]
  omega

lemma Run.cut {x r p : ℕ} (h : Run step x r p) (N : ℕ) :
    ∃ s z, Run (edge N) x s z ∧ (z < N ↔ p < N) ∧ (p < N → s = r) := by
  induction h with
  | @done x h =>
    exact ⟨0,x,.done (by simp [edge,h]),Iff.rfl,fun _ ↦ rfl⟩
  | @move x r p hx hr ih =>
    by_cases h : x<N
    · obtain ⟨s,z,hs,hz,h'⟩ := ih
      have he : edge N x = step x := if_pos ⟨h,hx⟩
      exact ⟨s+1,z,.move (he.symm ▸ hx) (by rw [he]; exact hs),hz,
        fun hp ↦ congrArg (·+1) (h' hp)⟩
    · have hp := hr.starts_le
      exact ⟨0,x,.done (by simp [edge,h]),by omega,by omega⟩

theorem range_test {x r p : ℕ} (hx : 0<x) (h : Run step x r p) (k : ℕ) :
    (recover k x < 2^k ↔ p < 2^k) ∧ (p < 2^k → recover k x = r) := by
  obtain ⟨s,z,hs,hz,hr⟩ := h.cut (2^k)
  have h₁ := hs.short
  have h₂ : 0 < 2^k := by positivity
  rw [recover_eq hx hs,base]
  split <;> omega

end SigmaIndex

/- A single dyadic shell carries the exact stopping time. -/

open Finset Filter
open scoped Function Asymptotics ArithmeticFunction.sigma

namespace SigmaIndex

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos409.erdos_409.variants.sigma.lean#L11-L33 (via LTS Wiki)
lemma step_prime {n : ℕ} (hp : n.Prime) : step n = n := by
  rw [step, hp.sum_divisors]
  exact Nat.add_sub_cancel n 1

lemma step_lt {n : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) : n < step n := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have hd := Nat.minFac_dvd n
  have hdl := (Nat.not_prime_iff_minFac_lt hn).mp hp
  have hd1 : n.minFac ≠ 1 := (Nat.minFac_prime h1).ne_one
  have hsub : ({n.minFac, n, 1} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨hd, h0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, h0⟩
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, h0⟩
  have hle := Finset.sum_le_sum_of_subset hsub (f := id)
  have hne : n.minFac ≠ n := ne_of_lt hdl
  have hpos := (Nat.minFac_prime h1).pos
  simp [Finset.sum_insert, hne, hd1, h1, id] at hle
  rw [step]
  omega

lemma actual {n d : ℕ} (hn : 1<n) (hp : (step^[d] n).Prime)
    (hc : ∀ j < d, ¬ (step^[j] n).Prime) : Run step n d (step^[d] n) := by
  induction d generalizing n with
  | zero => exact .done (step_prime hp)
  | succ d ih =>
    have h := step_lt hn (hc 0 (by omega))
    rw [Function.iterate_succ_apply] at hp ⊢
    apply Run.move h
    refine ih (hn.trans h) hp ?_
    intro j hj
    rw [← Function.iterate_succ_apply]
    exact hc _ (by omega)

lemma cut_prime {N x r z : ℕ} (hx : 1<x) (hr : Run (edge N) x r z) (hz : z<N) :
    (step^[r] x).Prime := by
  induction hr with
  | @done x hf =>
    rw [Function.iterate_zero_apply]
    by_contra he
    have h := step_lt hx he
    rw [edge,if_pos ⟨hz,h⟩] at hf
    omega
  | @move x r z h _ ih =>
    have he : edge N x = step x := by
      unfold edge at h
      split at h
      next he => exact if_pos he
      next => omega
    rw [Function.iterate_succ_apply,← he]
    exact ih (hx.trans h) hz

/-- A successful modular certificate implies actual termination.
No global hypothesis is needed in this direction. -/
lemma certified {n k : ℕ} (hn : 1<n) (h : recover k n < 2^k) :
    (step^[recover k n] n).Prime := by
  obtain ⟨r,z,hr,he⟩ := finite_correct k n (by omega)
  split at he
  next hz => exact he.symm ▸ cut_prime hn hr hz
  next => omega

def shell (n k : ℕ) : ℕ :=
  if 2^k ≤ recover k n ∧ recover (k+1) n < 2^(k+1) then recover (k+1) n else 0

noncomputable def value (n : ℕ) : ℝ := ∑' k : ℕ, (shell n k:ℝ)

lemma shell_eq {n d p : ℕ} (hn : 1<n) (hr : Run step n d p) (k : ℕ) :
    shell n k = if k = Nat.log 2 p then d else 0 := by
  have hx : 0<n := by omega
  obtain ⟨h₁,_⟩ := range_test hx hr k
  obtain ⟨h₂,h₃⟩ := range_test hx hr (k+1)
  have he : (2^k ≤ recover k n ∧ recover (k+1) n < 2^(k+1)) ↔ k = Nat.log 2 p := by
    rw [← not_lt,h₁,h₂,not_lt,eq_comm]
    exact (Nat.log_eq_iff (Or.inr ⟨by decide,(hx.trans_le hr.starts_le).ne'⟩)).symm
  unfold shell
  split
  next h => rw [if_pos (he.mp h),h₃ (h₂.mp h.2)]
  next h => rw [if_neg (mt he.mpr h)]

theorem exact_value {n d : ℕ} (hn : 1<n)
    (hc : IsLeast {i | (step^[i] n).Prime} d) : value n = (d:ℝ) := by
  have hr := actual hn (show (step^[d] n).Prime from hc.1)
    (fun j hj h ↦ hj.not_ge (hc.2 h))
  rw [value,tsum_eq_single (Nat.log 2 (step^[d] n))]
  · rw [shell_eq hn hr,if_pos rfl]
  · intro k hk
    rw [shell_eq hn hr,if_neg hk,Nat.cast_zero]

end SigmaIndex

noncomputable def OMA.answer : ℕ → ℝ := SigmaIndex.value

theorem OMA.solution :
    Erdos409.erdos_409.variants.sigma_isTheta.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.variants.sigma_isTheta := by
  intro h
  rw [h]
  intro c hc
  apply Filter.EventuallyEq.isTheta
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  symm
  apply SigmaIndex.exact_value hn
  rw [SigmaIndex.step_eq]
  exact hc n hn
