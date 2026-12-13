import OMAStatements.S_arxiv_2005_05505

/-!
# Four letters suffice for avoidable palindromes

Source problem: Pascal Ochem and Matthieu Rosenfeld, *Nice formulas,
xyx-formulas, and palindrome patterns*, arXiv:2005.05505, Section 6.
The formal statement is due to Sudharsan Rajendiran.
Credit: @asieke.

The two words record the parity of the position and a binary digit. We use
the paperfolding and Rudin–Shapiro recursions. The former gives the word
b₄ of Ochem and Rosenfeld, whose parity obstruction we prove directly.
In the second word, the main
point is to track a prefix sum modulo two at cuts paired by reflection.
It allows single letters to change under reflection in a controlled way.

We include a finite pigeonhole proof for the lifting of a deletion step,
in the spirit of the free-set method of Bean, Ehrenfeucht and McNulty
(*Avoidable patterns in strings of symbols*, 1979). I. Mikhailova obtained
an upper bound of 16 with a single word. Here the choice between our two
words may depend on the pattern. All intervals are half open.
-/

namespace FourLetters

open OMA.S_arxiv_2005_05505

abbrev Seq := ℕ → ℕ

variable {m : ℕ} {u f g : Seq} {α : Type}

/-- The cuts of a tiling, possibly with some empty tiles. -/
def Ordered (m : ℕ) (f : Seq) : Prop := ∀ i < m, f i ≤ f (i+1)

def Mirrored (m : ℕ) (u : Seq) : Prop := ∀ i < m, u (m-1-i) = u i

def Opposite (m : ℕ) (f : Seq) (C : ℕ) : Prop :=
  ∀ i ≤ m, f i + f (m-i) = C

def Alt (m : ℕ) (u : Seq) : Prop :=
  ∀ i < m, ∀ j < m, u i = u j → i % 2 = j % 2

def NonemptyTiles (m : ℕ) (f : Seq) : Prop := ∀ i < m, f i < f (i+1)

def EqualBlocks (w : ℕ → α) (a b c d : ℕ) : Prop :=
  b-a = d-c ∧ ∀ t < b-a, w (a+t) = w (c+t)

def Reads (m : ℕ) (u f : Seq) (w : ℕ → α) : Prop :=
  ∀ i < m, ∀ j < m, u i = u j → EqualBlocks w (f i) (f (i+1)) (f j) (f (j+1))

theorem Ordered.le (h : Ordered m f) {i j : ℕ} (h1 : i ≤ j) (h2 : j ≤ m) : f i ≤ f j := by
  induction j, h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h j (by omega))

theorem Ordered.bounds (h : Ordered m f) {i : ℕ} (hi : i < m) :
    f 0 ≤ f i ∧ f i ≤ f (i+1) ∧ f (i+1) ≤ f m :=
  ⟨h.le (by omega) (by omega), h i hi, h.le hi le_rfl⟩

theorem NonemptyTiles.ordered (h : NonemptyTiles m f) : Ordered m f :=
  fun i hi => (h i hi).le

theorem opposite_of_reads {w : ℕ → α} (pal : Mirrored m u)
    (o : Ordered m f) (r : Reads m u f w) : Opposite m f (f 0 + f m) := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    specialize ih (by omega)
    have ho := o i (by omega)
    have h' := o (m-1-i) (by omega)
    have l := (r _ (show m-1-i < m by omega) i (by omega) (pal i (by omega))).1
    rw [show m-1-i+1 = m-i by omega] at l h'
    rw [show m-(i+1) = m-1-i by omega]
    omega

theorem mirrored_odd (pal : Mirrored m u) (al : Alt m u) (hm : 0 < m) : m % 2 = 1 := by
  have := al _ (show m-1-0 < m by omega) 0 hm (pal 0 hm)
  omega

/-- Uniform finite occurrence with the same empty tiles. -/
def Fits (m : ℕ) (u f : Seq) (w : ℕ → α) (N : ℕ) : Prop :=
  ∃ g : Seq, Ordered m g ∧ g m ≤ N ∧
    (∀ i < m, f i < f (i+1) ↔ g i < g (i+1)) ∧ Reads m u g w

def Forced (m : ℕ) (u f : Seq) : Prop :=
  ∀ (α : Type) [Fintype α], ∃ N : ℕ, 0 < N ∧ ∀ w : ℕ → α, Fits m u f w N

theorem forced_small (o : Ordered m f) (small : f m - f 0 ≤ 1)
    (l : ∀ i < m, ∀ j < m, u i = u j → f (i+1)-f i = f (j+1)-f j) :
    Forced m u f := by
  intro α _
  refine ⟨f m + 1, by omega, fun w => ⟨f, o, by omega, fun _ _ => Iff.rfl, ?_⟩⟩
  intro i hi j hj eq
  have e := l i hi j hj eq
  refine ⟨e, ?_⟩
  intro t ht
  obtain ⟨_,_,_⟩ := o.bounds hi
  obtain ⟨_,_,_⟩ := o.bounds hj
  rw [show f i = f j by omega]

/-- Number of retained positions before a cut, for parity q. -/
def proj (q n : ℕ) := (n + 1 - q) / 2

def sel (q n : ℕ) := if n % 2 = q then 1 else 0

theorem proj_formula {q : ℕ} (hq : q < 2) (n : ℕ) :
    2 * proj q n + sel q n = n + 1 - q := by
  unfold proj sel
  split <;> omega

theorem proj_le {q a b : ℕ} (hab : a ≤ b) : proj q a ≤ proj q b := by
  unfold proj
  omega

theorem sel_half (q n : ℕ) : sel q n ≤ 1 := by
  unfold sel
  split <;> omega

theorem sel_bit (q n : ℕ) : sel q n = 0 ∨ sel q n = 1 := by
  unfold sel
  split <;> omega

end FourLetters

/-! ## Lifting across gaps between markers -/

namespace FourLetters
variable {m : ℕ} {u f g : Seq} {α β : Type}

theorem EqualBlocks.concat {w : ℕ → α} {a b c x y z : ℕ}
    (h1 : EqualBlocks w a b x y) (h2 : EqualBlocks w b c y z)
    (ab : a ≤ b) (bc : b ≤ c) (xy : x ≤ y) (yz : y ≤ z) : EqualBlocks w a c x z := by
  obtain ⟨e₁,h₁⟩ := h1
  obtain ⟨e₂,h₂⟩ := h2
  refine ⟨by omega, ?_⟩
  intro t ht
  by_cases lt : t < b-a
  · exact h₁ t lt
  have h := h₂ (t-(b-a)) (by omega)
  rwa [show b+(t-(b-a)) = a+t by omega, show y+(t-(b-a)) = x+t by omega] at h

theorem gap_blocks {w : ℕ → α} {p : Seq} {z : ℕ → β} (M : ℕ)
    (step : ∀ i, p i + 2 ≤ p (i+1)) (mark : ∀ i ≤ M, w (p i) = w (p 0))
    (read : ∀ i j, z i = z j → EqualBlocks w (p i) (p (i+1)) (p j) (p (j+1)))
    {x y r s : ℕ} (xy : x ≤ y) (rs : r ≤ s) (ey : y ≤ M) (es : s ≤ M)
    (same : EqualBlocks z x y r s) :
    p y - p x = p s - p r ∧ ∀ t ≤ p y - p x, w (p x + t) = w (p r + t) := by
  have inc : Monotone p := monotone_nat_of_le_succ fun i => by have := step i; omega
  suffices h : EqualBlocks w (p x) (p y) (p r) (p s) by
    refine ⟨h.1, ?_⟩
    intro t ht
    rcases ht.eq_or_lt with eq | lt
    · have a := inc xy
      have b := inc rs
      have e := h.1
      rw [show p x+t=p y by omega, show p r+t=p s by omega, mark y ey, mark s es]
    · exact h.2 t lt
  obtain ⟨len,matchZ⟩ := same
  suffices aux : ∀ k ≤ y - x, EqualBlocks w (p x) (p (x+k)) (p r) (p (r+k)) by
    have h := aux (y-x) le_rfl
    rwa [show x+(y-x)=y by omega, show r+(y-x)=s by omega] at h
  intro k hk
  induction k with
  | zero => exact ⟨by simp, fun i hi => by simp at hi⟩
  | succ k ih =>
    apply (ih (by omega)).concat (read _ _ (matchZ k (by omega)))
    all_goals apply inc; omega

theorem lift_gaps {w : ℕ → α} {p : Seq} {z : ℕ → β} {q M : ℕ}
    (hq : q < 2) (o : Ordered m f)
    (align : ∀ i < m, ∀ j < m, u i = u j → f (i+1)-f i = f (j+1)-f j ∧
      (f i < f (i+1) → f i % 2 = f j % 2))
    (step : ∀ i, p i + 2 ≤ p (i+1)) (mark : ∀ i ≤ M, w (p i) = w (p 0))
    (read : ∀ i j, z i = z j → EqualBlocks w (p i) (p (i+1)) (p j) (p (j+1)))
    (h : Fits m u (fun i => proj q (f i)) z M) : Fits m u f w (p M + 1) := by
  obtain ⟨g,og,gm,gr,readG⟩ := h
  let d i := p (g i) + sel q (f i)
  have gm' (i : ℕ) (hi : i ≤ m) := (og.le hi le_rfl).trans gm
  have inc : Monotone p := monotone_nat_of_le_succ fun i => by have := step i; omega
  have rel (i : ℕ) (hi : i < m) :
      d i ≤ d (i+1) ∧ (f i < f (i+1) ↔ d i < d (i+1)) := by
    have hi' := o i hi
    have hw := og i hi
    have eq := gr i hi
    dsimp only at eq
    have hp := proj_formula hq (f i)
    have hp' := proj_formula hq (f (i+1))
    have ha := sel_half q (f i)
    have hb := sel_half q (f (i+1))
    dsimp [d]
    rcases hw.eq_or_lt with e | e
    · rw [e]
      omega
    · have := (step (g i)).trans (inc e)
      omega
  refine ⟨d, fun i hi => (rel i hi).1, Nat.add_le_add (inc gm) (sel_half _ _),
    fun i hi => (rel i hi).2, ?_⟩
  intro i hi j hj e
  obtain ⟨a,b⟩ := align i hi j hj e
  have oi := o i hi
  have oj := o j hj
  have di := rel i hi
  have dj := rel j hj
  by_cases empty : f i = f (i+1)
  · exact ⟨by omega, fun _ ht => by omega⟩
  specialize b (by omega)
  have start : sel q (f i) = sel q (f j) := by unfold sel; rw [b]
  have finish : sel q (f (i+1)) = sel q (f (j+1)) := by
    unfold sel
    rw [show f (i+1)%2 = f (j+1)%2 by omega]
  obtain ⟨len,body⟩ := gap_blocks M step mark read (og i hi) (og j hj)
    (gm' _ hi) (gm' _ hj) (readG i hi j hj e)
  have aa := inc (og i hi)
  have bb := inc (og j hj)
  dsimp [d] at di dj ⊢
  refine ⟨by omega, ?_⟩
  intro t ht
  have hh := sel_half q (f (i+1))
  have out := body (sel q (f i)+t) (by omega)
  rwa [add_assoc, add_assoc, ← start]

end FourLetters

/-! ## A finite pigeonhole argument -/

namespace FourLetters
variable {m : ℕ} {u f : Seq} {α : Type}

theorem Fits.shift {w : ℕ → α} {s N M : ℕ}
    (h : Fits m u f (fun n => w (s+n)) N) (le : s+N ≤ M) : Fits m u f w M := by
  obtain ⟨g,o,l,p,r⟩ := h
  refine ⟨fun i => s + g i, fun i hi => Nat.add_le_add_left (o i hi) s,
    (Nat.add_le_add_left l s).trans le, fun i hi => (p i hi).trans (by simp), ?_⟩
  intro i hi j hj e
  obtain ⟨len,eq⟩ := r i hi j hj e
  dsimp only
  refine ⟨by omega, fun t ht => ?_⟩
  rw [add_assoc, add_assoc]
  exact eq t (by omega)

abbrev Gap (α : Type) (N : ℕ) := Fin (2*N+1) × (Fin (2*N+1) → α)

/-- Lift across the insertion of one parity of positions. A word over a smaller
alphabet suffices if a whole window misses a marker. Otherwise take one marker
per window and regard the bounded gaps as a new finite alphabet. -/
theorem forced_lift {q : ℕ} (hq : q < 2) (o : Ordered m f)
    (align : ∀ i < m, ∀ j < m, u i = u j → f (i+1)-f i = f (j+1)-f j ∧
      (f i < f (i+1) → f i % 2 = f j % 2))
    (parent : Forced m u (fun i => proj q (f i))) : Forced m u f := by
  classical
  intro α _
  suffices aux : ∀ s : Finset α, ∃ N : ℕ, 0 < N ∧ ∀ w : ℕ → α,
      (∀ i < N, w i ∈ s) → Fits m u f w N by
    obtain ⟨N,h,l⟩ := aux Finset.univ
    exact ⟨N,h,fun w => l w fun _ _ => Finset.mem_univ _⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by omega, fun w wh => (Finset.notMem_empty _ (wh 0 (by omega))).elim⟩
  | @insert a s _ ih =>
    obtain ⟨N,hN,ind⟩ := ih
    obtain ⟨M,hM,ex⟩ := parent (Gap α N)
    let base (i : ℕ) := i * (N+1)
    let bound := base M + N
    refine ⟨bound, by unfold bound; omega, ?_⟩
    intro w hw
    have bnd (i : ℕ) (hi : i ≤ M) : base i + N ≤ bound :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _
    by_cases miss : ∃ i ≤ M, ∀ j < N, w (base i + j) ≠ a
    · obtain ⟨i,hi,miss⟩ := miss
      apply Fits.shift (s := base i) (N := N) _ (bnd i hi)
      apply ind
      intro j hj
      have h := hw (base i + j) (by have := bnd i hi; omega)
      exact (Finset.mem_insert.mp h).resolve_left (miss j hj)
    have markers : ∀ i, ∃ j < N, i ≤ M → w (base i + j) = a := by
      intro i
      by_cases hi : i ≤ M
      · by_contra! h
        exact miss ⟨i,hi,fun j hj => (h j hj).2⟩
      · exact ⟨0,hN,fun e => (hi e).elim⟩
    choose t ht hit using markers
    let p (i : ℕ) := base i + t i
    have pp (i : ℕ) : p i + 2 ≤ p (i+1) ∧ p (i+1) - p i < 2*N+1 := by
      have := ht i
      have := ht (i+1)
      unfold p base
      rw [Nat.succ_mul]
      omega
    let z (i : ℕ) : Gap α N := (⟨p (i+1)-p i, (pp i).2⟩,fun j => w (p i+j.val))
    have read (i j : ℕ) (eq : z i = z j) :
        EqualBlocks w (p i) (p (i+1)) (p j) (p (j+1)) := by
      refine ⟨congrArg (fun e : Gap α N => e.1.val) eq, fun k hk => ?_⟩
      exact congrArg (fun e : Gap α N => e.2 ⟨k,hk.trans (pp i).2⟩) eq
    have mark (i : ℕ) (hi : i ≤ M) : w (p i) = w (p 0) :=
      (hit i hi).trans (hit 0 (Nat.zero_le M)).symm
    obtain ⟨g,og,l,tg,rg⟩ := lift_gaps hq o align (fun i => (pp i).1) mark read (ex z)
    have := ht M
    exact ⟨g,og,by unfold bound; unfold p at l; omega,tg,rg⟩

end FourLetters

/-! ## Two automatic words and a reflected prefix -/

namespace FourLetters

/-- Rudin–Shapiro digit, counting adjacent 11 pairs modulo two. -/
def r : Seq
  | 0 => 0
  | n+1 => (r ((n+1)/2) + (if (n+1)%2 = 0 then 0 else (n+1)/2%2))%2
termination_by n => n

/-- Paperfolding digit. -/
def b : Seq
  | 0 => 0
  | n+1 => if (n+1)%2 = 0 then b ((n+1)/2) else (n+1)/2%2
termination_by n => n

theorem r_lt (n : ℕ) : r n < 2 := by
  cases n with
  | zero => rw [r]; omega
  | succ n => rw [r]; omega

theorem b_lt (n : ℕ) : b n < 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [b]; omega
    | succ n =>
      rw [b]
      split
      · exact ih _ (by omega)
      · omega

theorem re (n : ℕ) : r (2*n) = r n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, r, if_pos (by omega),
        show (2*n+1+1)/2 = n+1 by omega]
    have := r_lt (n+1)
    omega

theorem ro (n : ℕ) : r (2*n+1) = (r n + n%2)%2 := by
  rw [r, if_neg (by omega), show (2*n+1)/2 = n by omega]

theorem be (n : ℕ) : b (2*n) = b n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, b, if_pos (by omega),
        show (2*n+1+1)/2 = n+1 by omega]

theorem bo (n : ℕ) : b (2*n+1) = n%2 := by
  rw [b, if_neg (by omega), show (2*n+1)/2 = n by omega]

def code (d : Seq) (n : ℕ) : ℕ := 2 * d n + n%2

def four (d : Seq) (hd : ∀ n, d n < 2) (n : ℕ) : Fin 4 :=
  ⟨code d n, by have := hd n; unfold code; omega⟩

theorem compare {d : Seq} {i j : ℕ} (h : code d i = code d j) :
    i%2 = j%2 ∧ d i = d j := by
  unfold code at h
  omega

theorem phase {a b : ℕ} (eq : ∀ i < 3, code r (a+i) = code r (b+i)) :
    a%4 = b%4 := by
  have h0 := compare (eq 0 (by omega))
  have h1 := compare (eq 1 (by omega))
  have h2 := compare (eq 2 (by omega))
  let j := a%2
  have h : r (a+j) = r (b+j) ∧ r (a+j+1) = r (b+j+1) := by
    rcases show j = 0 ∨ j = 1 by unfold j; omega with e|e
    · simp only [e, Nat.add_zero]
      exact ⟨h0.2,h1.2⟩
    · rw [e, Nat.add_assoc, Nat.add_assoc b]
      exact ⟨h1.2,h2.2⟩
  have ea : a+j = 2*((a+j)/2) := by unfold j; omega
  have eb : b+j = 2*((b+j)/2) := by unfold j; omega
  rw [ea, eb, re, re, ro, ro] at h
  unfold j at *
  omega

/-- Prefix sum of the Rudin–Shapiro digit, modulo two. -/
def S (n : ℕ) : ℕ := (n/4 + if n%2=0 then 0 else r (n/2))%2

theorem Se (n : ℕ) : S (2*n) = n/2%2 := by
  unfold S
  rw [if_pos (by omega)]
  omega

theorem So (n : ℕ) : S (2*n+1) = (n/2+r n)%2 := by
  unfold S
  rw [if_neg (by omega), show (2*n+1)/2=n by omega]
  omega

theorem S_step (n : ℕ) : S (n+1) = (S n + r n)%2 := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show n=2*k by omega, So, Se, re]
    omega
  · rw [show n=2*k+1 by omega, show 2*k+1+1=2*(k+1) by omega, Se, So, ro]
    rw [show (k+1)/2=k/2+k%2 by omega]
    omega

def P (C n : ℕ) : ℕ := (S n + S (C-n))%2

theorem P_lt (C n : ℕ) : P C n < 2 := by unfold P; omega

theorem P_step {C n : ℕ} (h : n < C) :
    P C (n+1) = (P C n + r n + r (C-n-1))%2 := by
  unfold P
  have s := S_step (C-n-1)
  rw [show C-n-1+1=C-n by omega] at s
  rw [show C-(n+1)=C-n-1 by omega, S_step]
  omega

theorem P_equal {C a L : ℕ} (le : a+L ≤ C)
    (eq : ∀ t < L, r (a+t) = r (C-a-L+t)) : P C a = P C (a+L) := by
  suffices h : ∀ j ≤ L, (S (a+j) + S (C-a-L))%2 = (S a + S (C-a-L+j))%2 by
    have hh := h L le_rfl
    rw [show C-a-L+L=C-a by omega] at hh
    unfold P
    rw [show C-(a+L)=C-a-L by omega]
    omega
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    specialize ih (by omega)
    rw [← Nat.add_assoc, ← Nat.add_assoc (C-a-L), S_step, S_step, eq j (by omega)]
    omega

end FourLetters

/-! ## Recovering positions from letters -/

namespace FourLetters

/-- The retained child and a reflected prefix determine the next binary digit.
The second summand uses the cut just after the child for an even center and
the cut just before it for an odd center. -/
theorem digit {D t : ℕ} (par : t%2 = D%2) (lt : t < 2*D+1) :
    (r t + P (2*D+1) (t+1-D%2))%2 = (t/2 + D/2)%2 := by
  let k := t/2
  let h := D/2
  rcases show D%2=0 ∨ D%2=1 by omega with q|q
  · have ht : t = 2*k := by unfold k; omega
    have hd : D = 2*h := by unfold h; omega
    have plus : (2*h-k)/2 + k/2 + k%2 = h := by omega
    rw [q, ht, Nat.sub_zero, re]
    unfold P
    rw [show 2*D+1-(2*k+1)=2*(2*h-k) by omega, So, Se]
    omega
  · have ht : t = 2*k+1 := by unfold k; omega
    have hd : D = 2*h+1 := by unfold h; omega
    have plus : (2*h+1-k)/2 + k/2 = h := by omega
    rw [q, Nat.add_sub_cancel, ht, ro]
    unfold P
    rw [show 2*D+1-(2*k+1)=2*(2*h+1-k) by omega, So, Se]
    omega

/-- Either both tiles are unchanged under reflection, or both are single
letters at which the reflected prefix changes. -/
def Pair (C a b c d : ℕ) : Prop :=
  b-a=d-c ∧ (a < b → a%2=c%2 ∧
    ((P C a = P C b ∧ P C c = P C d ∧ P C a = P C c ∧
        ∀ t < b-a, r (a+t) = r (c+t)) ∨
      (b=a+1 ∧ d=c+1 ∧ P C a ≠ P C b ∧ P C c ≠ P C d ∧
        (r a + P C a)%2 = (r c + P C c)%2)))

theorem Pair.mod4 {D a b c d : ℕ} (h : Pair (2*D+1) a b c d)
    (big : 2 < b-a) : a%4 = c%4 := by
  obtain ⟨pa,reg|err⟩ := h.2 (by omega)
  · apply phase
    intro i hi
    unfold code
    rw [reg.2.2.2 i (by omega), show (a+i)%2=(c+i)%2 by omega]
  · omega

theorem Pair.project_phase {D a b c d : ℕ} (h : Pair (2*D+1) a b c d)
    (ba : a < b) (odd : (b-a)%2=1) (bc : b ≤ 2*D+1) (dc : d ≤ 2*D+1)
    (ret : proj (D%2) a < proj (D%2) b) :
    proj (D%2) a %2 = proj (D%2) c %2 := by
  have len := h.1
  obtain ⟨pa,body⟩ := h.2 ba
  by_cases big : 1 < b-a
  · have := h.mod4 (by omega)
    unfold proj
    omega
  have bb : b = a+1 := by omega
  have dd : d = c+1 := by omega
  have qa : a%2 = D%2 := by unfold proj at ret; omega
  have qc : c%2 = D%2 := pa.symm.trans qa
  have key : (r a + P (2*D+1) (a+1-D%2))%2 = (r c + P (2*D+1) (c+1-D%2))%2 := by
    rcases body with ⟨e,f,g,u⟩ | ⟨_,_,e,f,g⟩
    · have := u 0 (by omega)
      simp only [Nat.add_zero] at this
      rcases show D%2=0 ∨ D%2=1 by omega with q|q
      · rw [q, Nat.sub_zero, Nat.sub_zero, ← bb, ← dd, ← e, ← f, g, this]
      · rw [q, Nat.add_sub_cancel, Nat.add_sub_cancel, g, this]
    · rcases show D%2=0 ∨ D%2=1 by omega with q|q
      · rw [q, Nat.sub_zero, Nat.sub_zero, ← bb, ← dd]
        have e' : P (2*D+1) a + P (2*D+1) b = 1 := by
          have := P_lt (2*D+1) a
          have := P_lt (2*D+1) b
          omega
        have f' : P (2*D+1) c + P (2*D+1) d = 1 := by
          have := P_lt (2*D+1) c
          have := P_lt (2*D+1) d
          omega
        omega
      · rwa [q, Nat.add_sub_cancel, Nat.add_sub_cancel]
  rw [digit qa (by omega), digit qc (by omega)] at key
  unfold proj
  omega

theorem proj_odd {D a b : ℕ} (ord : a ≤ b) (_par : b=a ∨ (b-a)%2=1)
    (ph : 2 < b-a → a%4=(2*D+1-b)%4) (le : b ≤ 2*D+1) :
    proj (D%2) b = proj (D%2) a ∨ (proj (D%2) b - proj (D%2) a)%2=1 := by
  unfold proj
  by_cases big : 2 < b-a
  · specialize ph big
    omega
  · omega

theorem proj_sum {D a b : ℕ} (h : a+b = 2*D+1) :
    proj (D%2) a + proj (D%2) b = 2*(D/2)+1 := by
  unfold proj
  omega

end FourLetters

/-! ## Projection onto the parity of the center -/

namespace FourLetters

theorem recover {q k l : ℕ} (hq : q < 2) (eq : k%2=l%2)
    (h : r (2*k+q) = r (2*l+q)) : r k = r l := by
  rcases show q = 0 ∨ q = 1 by omega with e|e
  · simpa only [e, Nat.add_zero, re] using h
  · rw [e, ro, ro] at h
    have := r_lt k
    have := r_lt l
    omega

theorem project_bits {q a b c : ℕ} (hq : q < 2) (pa : a%2=c%2)
    (pk : proj q a%2=proj q c%2)
    (h : ∀ t < b-a, r (a+t) = r (c+t)) :
    ∀ t < proj q b - proj q a, r (proj q a+t) = r (proj q c+t) := by
  intro t ht
  apply recover hq (by omega)
  have h' := h (2*(proj q a+t)+q-a) (by unfold proj at *; omega)
  rwa [show a+(2*(proj q a+t)+q-a) = 2*(proj q a+t)+q by unfold proj; omega,
    show c+(2*(proj q a+t)+q-a) = 2*(proj q c+t)+q by unfold proj; omega] at h'

theorem project_error {D a : ℕ} (h : a < 2*D+1) (pa : a%2=D%2) :
    P (2*(D/2)+1) (proj (D%2) (a+1)) =
      (P (2*(D/2)+1) (proj (D%2) a) + P (2*D+1) a + P (2*D+1) (a+1))%2 := by
  let q := D%2
  let k := proj q a
  let l := proj q (2*D+1-(a+1))
  have hsum : k + l = 2*(D/2) := by unfold k l q proj; omega
  have e : proj q (a+1) = k+1 := by unfold k q proj; omega
  have a' : a=2*k+q := by unfold k q proj; omega
  have b' : 2*D+1-a-1=2*l+q := by unfold l q proj; omega
  have hs := P_step (C := 2*(D/2)+1) (n := k) (by omega)
  rw [show 2*(D/2)+1-k-1=l by omega] at hs
  rw [P_step h, b']
  change P (2*(D/2)+1) (proj q (a+1)) = (P (2*(D/2)+1) k +
      P (2*D+1) a + (P (2*D+1) a + r a + r (2*l+q))%2)%2
  rw [e, hs, a']
  rcases show q=0 ∨ q=1 by unfold q; omega with v|v
  · simp only [v, Nat.add_zero, re]
    omega
  · rw [v, ro, ro]
    omega

/-- The projected prefix changes only at surviving exceptional singletons. -/
theorem project_step {D a b : ℕ} (ab : a ≤ b) (bc : b ≤ 2*D+1)
    (ord : b=a ∨ (b-a)%2=1)
    (h : Pair (2*D+1) a b (2*D+1-b) (2*D+1-a)) :
    let q := D%2
    let C := 2*(D/2)+1
    P C (proj q b) = (P C (proj q a) +
      if a%2=q then P (2*D+1) a + P (2*D+1) b else 0)%2 := by
  dsimp only
  have p := P_lt (2*(D/2)+1) (proj (D%2) a)
  by_cases he : a=b
  · subst b
    split <;> omega
  obtain ⟨par,good|bad⟩ := h.2 (by omega)
  · obtain ⟨ep,_,_,bits⟩ := good
    by_cases e : proj (D%2) a = proj (D%2) b
    · rw [← e]
      split <;> omega
    have lt : proj (D%2) a < proj (D%2) b := (proj_le ab).lt_of_ne e
    have ph := h.project_phase (by omega) (by omega) bc (by omega) lt
    have same := project_bits (show D%2<2 by omega) par ph bits
    let l := proj (D%2) b - proj (D%2) a
    have sum := proj_sum (a := b) (b := 2*D+1-b) (D := D) (by omega)
    have le : proj (D%2) a + l = proj (D%2) b := by unfold l; omega
    have e' := P_equal (C := 2*(D/2)+1) (a := proj (D%2) a) (L := l) (by omega)
    rw [show 2*(D/2)+1 - proj (D%2) a - l = proj (D%2) (2*D+1-b) by omega,
      le] at e'
    specialize e' same
    split <;> omega
  · rw [bad.1]
    split
    next eq => rw [← Nat.add_assoc]; exact project_error (by omega) eq
    next eq =>
      rw [show proj (D%2) (a+1) = proj (D%2) a by unfold proj; omega]
      omega

end FourLetters

/-! ## Exceptional singletons under projection -/

namespace FourLetters

variable {m D : ℕ} {u f : Seq}

def jump (C : ℕ) (f : Seq) (i : ℕ) : Prop := P C (f i) ≠ P C (f (i+1))

/-- A palindrome tiled in an odd interval about D. Empty tiles remain in the
list during compression. All exceptional singleton tiles are compared with
one another, even if their labels differ. -/
structure Coherent (m : ℕ) (u f : Seq) (D : ℕ) : Prop where
  ord : Ordered m f
  symm : Opposite m f (2*D+1)
  size : ∀ i < m, f (i+1)=f i ∨ (f (i+1)-f i)%2=1
  same : ∀ i < m, ∀ j < m, u i = u j ∨
      (jump (2*D+1) f i ∧ jump (2*D+1) f j) →
    Pair (2*D+1) (f i) (f (i+1)) (f j) (f (j+1))

def down (D : ℕ) (f : Seq) (i : ℕ) := proj (D%2) (f i)

theorem Coherent.bound (h : Coherent m u f D) {i : ℕ} (hi : i ≤ m) :
    f i ≤ 2*D+1 := by have := h.symm i hi; omega

theorem Coherent.reflect (h : Coherent m u f D) (pal : Mirrored m u) {i : ℕ} (hi : i < m) :
    Pair (2*D+1) (f i) (f (i+1)) (2*D+1-f (i+1)) (2*D+1-f i) := by
  have h1 := h.symm i (by omega)
  have h2 := h.symm (i+1) hi
  have hh := h.same i hi (m-1-i) (by omega) (.inl (pal i hi).symm)
  rw [show m-1-i=m-(i+1) by omega,show m-(i+1)+1=m-i by omega] at hh
  rwa [show f (m-(i+1))=2*D+1-f (i+1) by omega,show f (m-i)=2*D+1-f i by omega] at hh

/-- One bit of global information records whether exceptional tiles survive. -/
def Keep (m D : ℕ) (f : Seq) : Prop :=
  ∃ i < m, jump (2*D+1) f i ∧ f i%2 = D%2

theorem Coherent.keep_iff (h : Coherent m u f D) {i : ℕ} (hi : i < m)
    (ji : jump (2*D+1) f i) : Keep m D f ↔ f i%2=D%2 := by
  refine ⟨?_,fun e => ⟨i,hi,ji,e⟩⟩
  rintro ⟨j,hj,jj,eq⟩
  have l : f i < f (i+1) :=
    (h.ord _ hi).lt_of_ne (fun e => ji (congrArg _ e))
  exact ((h.same i hi j hj (.inr ⟨ji,jj⟩)).2 l).1.trans eq

theorem Coherent.after (h : Coherent m u f D) (pal : Mirrored m u)
    (i : ℕ) (hi : i < m) :
    jump (2*(D/2)+1) (down D f) i ↔ jump (2*D+1) f i ∧ Keep m D f := by
  have st := project_step (h.ord i hi) (h.bound hi) (h.size i hi) (h.reflect pal hi)
  have p := P_lt (2*(D/2)+1) (down D f i)
  have x := P_lt (2*D+1) (f i)
  have y := P_lt (2*D+1) (f (i+1))
  by_cases ji : jump (2*D+1) f i
  · rw [h.keep_iff hi ji]
    unfold jump down at *
    dsimp only at st
    split at st <;> omega
  · unfold jump down at *
    dsimp only at st
    split at st <;> omega

/-- Both reflected prefix sums have the same changes along the cuts if
the exceptional tiles survive. Otherwise the new one is constant. -/
theorem Coherent.transfer (h : Coherent m u f D) (pal : Mirrored m u)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    P (2*(D/2)+1) (down D f i) = P (2*(D/2)+1) (down D f j) ↔
      P (2*D+1) (f i) = P (2*D+1) (f j) ∨ ¬ Keep m D f := by
  let v (t : ℕ) := P (2*(D/2)+1) (down D f t)
  let w (t : ℕ) := P (2*D+1) (f t)
  have hv (t : ℕ) : v t < 2 := P_lt _ _
  have hw (t : ℕ) : w t < 2 := P_lt _ _
  have step (a : ℕ) (ha : a < m) :
      v a ≠ v (a+1) ↔ w a ≠ w (a+1) ∧ Keep m D f := h.after pal a ha
  change v i = v j ↔ w i = w j ∨ _
  by_cases k : Keep m D f
  · have const (a : ℕ) (ha : a ≤ m) : (v a + w a)%2 = (v 0 + w 0)%2 := by
      induction a with
      | zero => rfl
      | succ a ih =>
        specialize ih (by omega)
        have ch := step a ha
        have := hv a
        have := hv (a+1)
        have := hw a
        have := hw (a+1)
        rw [and_iff_left k] at ch
        omega
    have eq := (const i hi).trans (const j hj).symm
    have := hv i
    have := hv j
    have := hw i
    have := hw j
    rw [or_iff_left (not_not.mpr k)]
    omega
  · have const (a : ℕ) (ha : a ≤ m) : v a = v 0 := by
      induction a with
      | zero => rfl
      | succ a ih =>
        exact (not_ne_iff.mp (fun ne => k ((step a ha).mp ne).2)).symm.trans (ih (by omega))
    exact iff_of_true ((const i hi).trans (const j hj).symm) (.inr k)

end FourLetters

/-! ## The induction for odd tiles -/

namespace FourLetters
variable {m D : ℕ} {u f : Seq}

theorem Coherent.compress (h : Coherent m u f D) (pal : Mirrored m u) :
    Coherent m u (down D f) (D/2) := by
  have o : Ordered m (down D f) := fun i hi => proj_le (h.ord i hi)
  refine ⟨o, fun _ hi => proj_sum (h.symm _ hi), ?_, ?_⟩
  · intro i hi
    exact proj_odd (h.ord i hi) (h.size i hi)
      (fun big => (h.reflect pal hi).mod4 big) (h.bound hi)
  intro i hi j hj cond
  have old := h.same i hi j hj (cond.imp_right (fun ab =>
    ⟨((h.after pal _ hi).mp ab.1).1,((h.after pal _ hj).mp ab.2).1⟩))
  have len := old.1
  have oi := h.ord i hi
  have oj := h.ord j hj
  have mir := h.size i hi
  have np := o i hi
  have nq := o j hj
  have newlen : down D f (i+1)-down D f i = down D f (j+1)-down D f j := by
    by_cases empty : f i=f (i+1)
    · have ej : f j=f (j+1) := by omega
      unfold down
      rw [empty, ej, Nat.sub_self, Nat.sub_self]
    · have pa := (old.2 (by omega)).1
      unfold down proj
      omega
  refine ⟨newlen, fun pos => ?_⟩
  have pos₀ : f i < f (i+1) := by unfold down proj at pos; omega
  have p := old.project_phase pos₀ (by omega) (h.bound hi) (h.bound hj) pos
  refine ⟨p, ?_⟩
  obtain ⟨pa,⟨e₁,e₂,eq,body⟩|⟨li,lj,ne₁,ne₂,eq⟩⟩ := old.2 pos₀
  · exact .inl ⟨(h.transfer pal (by omega) hi).mpr (.inl e₁),
      (h.transfer pal (by omega) hj).mpr (.inl e₂),
      (h.transfer pal (by omega) (by omega)).mpr (.inl eq),
      project_bits (by omega) pa p body⟩
  · have ai : f i%2=D%2 := by unfold down proj at pos; omega
    have aj := pa.symm.trans ai
    have keep := (h.keep_iff hi ne₁).mpr ai
    have li' : down D f (i+1) = down D f i + 1 := by unfold down proj; omega
    have lj' : down D f (j+1) = down D f j + 1 := by unfold down proj; omega
    refine .inr ⟨li',lj',(h.after pal i hi).mpr ⟨ne₁,keep⟩,
      (h.after pal j hj).mpr ⟨ne₂,keep⟩,?_⟩
    have te := h.transfer pal (i := i) (j := j) (by omega) (by omega)
    rw [or_iff_left (not_not.mpr keep)] at te
    have child : r (f i) = r (f j) ↔ r (down D f i) = r (down D f j) := by
      have ei : f i = 2 * down D f i + D%2 := by unfold down proj; omega
      have ej : f j = 2 * down D f j + D%2 := by unfold down proj; omega
      rw [ei,ej]
      refine ⟨recover (by omega) p, ?_⟩
      intro hh
      rcases show D%2=0 ∨ D%2=1 by omega with t|t
      · simp only [t,Nat.add_zero,re,hh]
      · change down D f i%2=down D f j%2 at p
        rw [t,ro,ro,hh,p]
    have := r_lt (f i)
    have := r_lt (f j)
    have := r_lt (down D f i)
    have := r_lt (down D f j)
    have := P_lt (2*D+1) (f i)
    have := P_lt (2*D+1) (f j)
    have := P_lt (2*(D/2)+1) (down D f i)
    have := P_lt (2*(D/2)+1) (down D f j)
    omega

theorem Coherent.force (h : Coherent m u f D) (pal : Mirrored m u) : Forced m u f := by
  suffices aux : ∀ n : ℕ, ∀ f D, Coherent m u f D → f m-f 0 ≤ n → Forced m u f from
    aux _ _ _ h le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f D H hn
    have align i hi j hj e := H.same i hi j hj (.inl e)
    by_cases small : f m-f 0 ≤ 1
    · exact forced_small H.ord small (fun i hi j hj e => (align i hi j hj e).1)
    apply forced_lift (q := D%2) (by omega) H.ord
      (fun i hi j hj e => ⟨(align i hi j hj e).1,fun p => ((align i hi j hj e).2 p).1⟩)
    exact ih (n-1) (by omega) _ _ (H.compress pal) (by unfold proj; omega)

/-- A tiling by actual odd words has constant reflected prefix sums. -/
theorem force_odd {D : ℕ} (pal : Mirrored m u) (o : Ordered m f)
    (sym : Opposite m f (2*D+1)) (odd : ∀ i < m, (f (i+1)-f i)%2=1)
    (read : Reads m u f (code r)) : Forced m u f := by
  have const (i : ℕ) (hi : i ≤ m) : P (2*D+1) (f i) = P (2*D+1) (f 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ai := o i hi
      have hj := sym (i+1) hi
      have step := P_equal (C := 2*D+1) (a := f i) (L := f (i+1)-f i) (by omega)
      rw [show 2*D+1-f i-(f (i+1)-f i)=f (m-1-i) by
            rw [show m-1-i=m-(i+1) by omega]; omega,
          show f i+(f (i+1)-f i)=f (i+1) by omega] at step
      apply Eq.trans _ (ih (by omega))
      apply Eq.symm
      exact step (fun t ht => (compare ((read _ hi _ (by omega) (pal i hi).symm).2 t ht)).2)
  have fix (i : ℕ) (hi : i < m) := (const i (by omega)).trans (const (i+1) hi).symm
  apply Coherent.force (D := D) _ pal
  refine ⟨o,sym,fun i hi => .inr (odd i hi),?_⟩
  intro i hi j hj same
  have eq := same.resolve_right (fun c => c.1 (fix i hi))
  have b := read i hi j hj eq
  refine ⟨b.1,fun pos => ⟨?_,.inl ⟨fix i hi,fix j hj,
    (const i (by omega)).trans (const j (by omega)).symm,
    fun t ht => (compare (b.2 _ ht)).2⟩⟩⟩
  exact (compare (b.2 0 (by omega))).1

end FourLetters

/-! ## The paperfolding obstruction -/

namespace FourLetters

variable {m C : ℕ} {u f d : Seq}

theorem tile_parity (pal : Mirrored m u) (pos : NonemptyTiles m f)
    (sym : Opposite m f C) (h : Reads m u f (code d)) (i : ℕ) (hi : i < m) :
    (f (i+1)-f i)%2 = C%2 := by
  have lt := pos _ hi
  have a := (compare ((h i hi _ (by omega) (pal i hi).symm).2 0 (by omega))).1
  simp only [Nat.add_zero] at a
  have e := sym (i+1) hi
  rw [show m-(i+1)=m-1-i by omega] at e
  omega

theorem same_parity (pos : Ordered m f) (even : ∀ i < m, (f (i+1)-f i)%2=0)
    (i : ℕ) (hi : i ≤ m) : f i%2=f 0%2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := pos i hi
    have := even i hi
    specialize ih (by omega)
    omega

theorem alt_parity (pos : Ordered m f) (odd : ∀ i < m, (f (i+1)-f i)%2=1)
    (i : ℕ) (hi : i ≤ m) : f i%2=(f 0+i)%2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := pos i hi
    have := odd i hi
    specialize ih (by omega)
    omega

theorem halve_reads {α β : Type} {w : ℕ → α} {z : ℕ → β}
    (s : ℕ) (g : Seq) (cut : ∀ i ≤ m, f i+s = 2*g i)
    (h : Reads m u f w) (ord : NonemptyTiles m f)
    (dec : ∀ a c, ∀ x y, a+s = 2*x → c+s = 2*y →
      w a = w c → w (a+1) = w (c+1) → z x = z y) :
    NonemptyTiles m g ∧ Reads m u g z := by
  constructor
  · intro i hi
    have := ord i hi
    have := cut (i+1) hi
    have := cut i (by omega)
    omega
  intro i hi j hj e
  obtain ⟨len,eq⟩ := h i hi j hj e
  have := cut (i+1) hi
  have := cut i (by omega)
  have := cut (j+1) hj
  have := cut j (by omega)
  refine ⟨by omega, fun t ht => ?_⟩
  apply dec (f i+2*t) (f j+2*t) _ _ (by omega) (by omega) (eq _ (by omega))
  rw [Nat.add_assoc, Nat.add_assoc (f j)]
  apply eq
  omega

theorem halve_b {a c x y : ℕ} (ea : a%2=c%2)
    (ex : a+a%2=2*x) (ey : c+c%2=2*y)
    (h0 : code b a = code b c) (h1 : code b (a+1) = code b (c+1)) :
    code b x = code b y := by
  have eq := (compare h0).2
  have eq' := (compare h1).2
  unfold code
  rcases show a%2=0 ∨ a%2=1 by omega with e|e
  · rw [show a=2*x by omega,show c=2*y by omega,be,be] at eq
    rw [show a=2*x by omega,show c=2*y by omega,bo,bo] at eq'
    rw [eq,eq']
  · rw [show a=2*(x-1)+1 by omega,show c=2*(y-1)+1 by omega,bo,bo] at eq
    rw [show a+1=2*x by omega,show c+1=2*y by omega,be,be] at eq'
    omega

theorem paperfolding (pal : Mirrored m u) (hm : 0 < m) (pos : NonemptyTiles m f)
    (h : Reads m u f (code b)) : Alt m u := by
  suffices aux : ∀ N : ℕ, ∀ f, NonemptyTiles m f → Reads m u f (code b) →
      f m-f 0 ≤ N → Alt m u from aux _ f pos h le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro f p hh size
    have sym := opposite_of_reads pal p.ordered hh
    have par := tile_parity pal p sym hh
    rcases show (f 0+f m)%2=0 ∨ (f 0+f m)%2=1 by omega with e|e
    · have q := same_parity p.ordered (fun i hi => (par i hi).trans e)
      let g i := (f i+1)/2
      have cut (i : ℕ) (hi : i ≤ m) : f i + f 0%2 = 2*g i := by
        have := q i hi
        unfold g
        omega
      have dec (a c x y : ℕ) (h1 : a+f 0%2=2*x) (h2 : c+f 0%2=2*y)
          (h3 : code b a = code b c) (h4 : code b (a+1) = code b (c+1)) :
          code b x = code b y := halve_b (by omega) (by omega) (by omega) h3 h4
      obtain ⟨pg,hg⟩ := halve_reads _ g cut hh p dec
      have := p 0 hm
      have := p.ordered.le (i := 0+1) (j := m) hm le_rfl
      have := cut 0 (by omega)
      have := cut m le_rfl
      exact ih (N-1) (by omega) g pg hg (by omega)
    · have q := alt_parity p.ordered (fun i hi => (par i hi).trans e)
      intro i hi j hj same
      have := q i (by omega)
      have := q j (by omega)
      have ne := p i hi
      have eq := (compare ((hh i hi j hj same).2 0 (by omega))).1
      simp only [Nat.add_zero] at eq
      omega

end FourLetters

/-! ## Reading consecutive pairs from an odd cut -/

namespace FourLetters

variable {m C D : ℕ} {u f g : Seq} {x y z v : ℕ}

theorem halve_r (a c x y : ℕ) (ex : a+0=2*x) (ey : c+0=2*y)
    (h0 : code r a = code r c) (h1 : code r (a+1) = code r (c+1)) :
    code r x = code r y := by
  have eq := (compare h0).2
  have eq' := (compare h1).2
  rw [show a=2*x by omega, show c=2*y by omega, re, re] at eq
  rw [show a=2*x by omega, show c=2*y by omega, ro, ro] at eq'
  unfold code
  omega

/-- What is seen from a pair starting at an odd position. -/
def duo (x : ℕ) := ((r x + x%2)%2, r (x+1))

theorem halve_odd (cut : ∀ i ≤ m, f i = 2*g i+1)
    (h : Reads m u f (code r)) (ord : NonemptyTiles m f) :
    NonemptyTiles m g ∧ Reads m u g duo := by
  constructor
  · intro i hi
    have := ord i hi
    have := cut (i+1) hi
    have := cut i (by omega)
    omega
  intro i hi j hj e
  obtain ⟨len,eq⟩ := h i hi j hj e
  have := cut (i+1) hi
  have := cut i (by omega)
  have := cut (j+1) hj
  have := cut j (by omega)
  refine ⟨by omega, fun t ht => ?_⟩
  have w := (compare (eq (2*t) (by omega))).2
  have w' := (compare (eq (2*t+1) (by omega))).2
  rw [show f i+2*t=2*(g i+t)+1 by omega,show f j+2*t=2*(g j+t)+1 by omega,ro,ro] at w
  rw [show f i+(2*t+1)=2*(g i+t+1) by omega,
      show f j+(2*t+1)=2*(g j+t+1) by omega,re,re] at w'
  exact Prod.ext w w'

theorem duo_first (p : x < y) (h : EqualBlocks duo x y z v) :
    (r x + x%2)%2 = (r z + z%2)%2 :=
  congrArg Prod.fst (h.2 0 (by omega))

theorem duo_last (p : x < y) (h : EqualBlocks duo x y z v) :
    r y = r v := by
  have := h.1
  have w := congrArg Prod.snd (h.2 (y-x-1) (by omega))
  simp only [duo] at w
  rwa [show x+(y-x-1)+1=y by omega,show z+(y-x-1)+1=v by omega] at w

theorem duo_phase (big : x+1 < y) (h : EqualBlocks duo x y z v) : x%2=z%2 := by
  have w := congrArg Prod.snd (h.2 0 (by omega))
  have w' := congrArg Prod.fst (h.2 1 (by omega))
  simp only [duo,Nat.add_zero] at w w'
  omega

theorem duo_full (p : x < y) (h : EqualBlocks duo x y z v) (e : x%2=z%2)
    (t : ℕ) (ht : t ≤ y-x) : r (x+t) = r (z+t) := by
  cases t with
  | zero =>
    have := duo_first p h
    have := r_lt x
    have := r_lt z
    simp only [Nat.add_zero]
    omega
  | succ t =>
    have w := congrArg Prod.snd (h.2 t (by omega))
    simp only [duo,Nat.add_assoc] at w
    exact w

theorem duo_size (pal : Mirrored m u) (sym : Opposite m f C)
    (h : Reads m u f duo) (i : ℕ) (hi : i < m) (big : f i+1 < f (i+1)) :
    (f (i+1)-f i)%2 = C%2 := by
  have a := duo_phase big (h i hi _ (by omega) (pal i hi).symm)
  have e := sym (i+1) hi
  rw [show m-(i+1)=m-1-i by omega] at e
  omega

theorem duo_odd (pal : Mirrored m u) (alt : Alt m u)
    (pos : NonemptyTiles m f) (sym : Opposite m f (2*D+1))
    (h : Reads m u f duo) : Forced m u f := by
  have odd (i : ℕ) (hi : i < m) : (f (i+1)-f i)%2=1 := by
    have := duo_size pal sym h i hi
    have := pos i hi
    omega
  have q := alt_parity pos.ordered odd
  apply force_odd pal pos.ordered sym odd
  intro i hi j hj e
  have eq := h i hi j hj e
  have := alt i hi j hj e
  have := q i (by omega)
  have := q j (by omega)
  refine ⟨eq.1,fun t ht => ?_⟩
  unfold code
  rw [duo_full (pos i hi) eq (by omega) t ht.le,show (f i+t)%2=(f j+t)%2 by omega]

end FourLetters

/-! ## Adjusting cuts when the sum of opposite cuts is even -/

namespace FourLetters

variable {m D c i j x y z v : ℕ} {u f : Seq}

/-- For an even sum of opposite cuts, each tile gives the same parity check.
The second digit in an odd pair is the digit at the *next* cut. -/
theorem check_const (pal : Mirrored m u) (pos : NonemptyTiles m f)
    (sym : Opposite m f (2*D)) (h : Reads m u f duo) :
    ∃ c < 2, ∀ i < m, (r (f i) + f i%2 + r (f (i+1)))%2 = c := by
  let w (i : ℕ) := (r (f i) + f i%2 + r (f (m-i)))%2
  have step (i : ℕ) (hi : i < m) : w i = w (i+1) ∧
      (r (f i) + f i%2 + r (f (i+1)))%2 = w i := by
    have eq := h i hi _ (by omega) (pal i hi).symm
    have le := duo_last (pos i hi) eq
    have fe := duo_first (pos i hi) eq
    rw [show m-1-i+1=m-i by omega] at le
    rw [show m-1-i=m-(i+1) by omega] at fe
    have := sym (i+1) hi
    unfold w
    constructor <;> omega
  refine ⟨w 0, by unfold w; omega, fun i hi => (step i hi).2.trans ?_⟩
  induction i with
  | zero => rfl
  | succ i ih => exact (step i (by omega)).1.symm.trans (ih (by omega))

/-- Move each cut by at most one to give it the parity of its index. -/
def adj (i x : ℕ) := if x%2=i%2 then x else x+1

def adjust (f : Seq) (i : ℕ) := adj i (f i)

theorem adj_bounds (i x : ℕ) :
    x ≤ adj i x ∧ adj i x ≤ x+1 ∧ adj i x%2=i%2 := by
  unfold adj
  split <;> omega

theorem adj_pos (p : x < y) : adj i x < adj (i+1) y := by
  have := adj_bounds i x
  have := adj_bounds (i+1) y
  omega

theorem adj_one (e : y=x+1) : adj (i+1) y = adj i x + 1 := by
  have := adj_bounds i x
  have := adj_bounds (i+1) y
  omega

theorem adjusted_sym (odd : m%2=1) (sym : Opposite m f (2*D)) :
    Opposite m (adjust f) (2*D+1) := by
  intro i hi
  have := sym i hi
  have := adj_bounds i (f i)
  have := adj_bounds (m-i) (f (m-i))
  unfold adjust
  omega

/-- A local expression for the reflected prefix, up to an additive constant. -/
def E (c i x : ℕ) := if i%2=c then (r x + x%2 + c)%2 else r x

def Bad (c i x y : ℕ) := y=x+1 ∧ i%2 ≠ c

theorem E_lt (c i x : ℕ) : E c i x < 2 := by
  have := r_lt x
  unfold E
  split <;> omega

theorem E_end (eq : (r x + x%2 + r y)%2=c) (e : i%2=c) :
    E c i x = r y := by
  have := r_lt y
  unfold E
  rw [if_pos e]
  omega

theorem E_single (eq : (r x + x%2 + r y)%2=c) (l : y=x+1) :
    E c i x = r (adj i x) := by
  have := r_lt x
  have := r_lt y
  unfold adj E
  rw [← l]
  split_ifs <;> omega

theorem E_step (eq : (r x + x%2 + r y)%2=c) (size : y=x+1 ∨ x%2=y%2) :
    E c i x ≠ E c (i+1) y ↔ Bad c i x y := by
  have := r_lt x
  have := r_lt y
  unfold Bad E
  split_ifs <;> omega

/-- At a repeated variable, regular tiles still read the same digits
after the cut adjustment. -/
theorem adj_match (p : x < y) (h : EqualBlocks duo x y z v)
    (e : i%2=j%2) (a : (r x+x%2+r y)%2=c) (b : (r z+z%2+r v)%2=c)
    (ok : ¬ Bad c i x y) :
    E c i x = E c j z ∧ EqualBlocks r (adj i x) (adj (i+1) y) (adj j z) (adj (j+1) v) := by
  have len := h.1
  by_cases sm : y=x+1
  · have sm' : v=z+1 := by omega
    have k : i%2=c := by unfold Bad at ok; omega
    have eq := (E_end a k).trans ((duo_last p h).trans (E_end b (e.symm.trans k)).symm)
    refine ⟨eq,?_⟩
    rw [adj_one (i := i) sm,adj_one (i := j) sm']
    refine ⟨by omega, fun t ht => ?_⟩
    rw [show t=0 by omega, Nat.add_zero, Nat.add_zero]
    exact (E_single a sm).symm.trans (eq.trans (E_single b sm'))
  have phase := duo_phase (by omega) h
  have l := duo_full p h phase 0 (by omega)
  simp only [Nat.add_zero] at l
  have := adj_bounds i x
  have := adj_bounds j z
  have := adj_bounds (i+1) y
  have := adj_bounds (j+1) v
  have diff : adj i x - x = adj j z - z := by omega
  refine ⟨by unfold E; rw [e,phase,l],by omega,fun t ht => ?_⟩
  have w := duo_full p h phase (adj i x - x + t) (by omega)
  rwa [show x+(adj i x-x+t) = adj i x+t by omega,
      show z+(adj i x-x+t) = adj j z+t by omega] at w

end FourLetters

/-! ## Comparing the local bit to the reflected prefix -/

namespace FourLetters

variable {m D c i j x y z v : ℕ} {u f : Seq}

theorem adj_mismatch (p : x < y) (h : EqualBlocks duo x y z v)
    (e : i%2=j%2) (a : (r x+x%2+r y)%2=c) (b : (r z+z%2+r v)%2=c)
    (ref : y+z=2*D) (bad : Bad c i x y) :
    r (adj i x) ≠ r (adj j z) := by
  obtain ⟨l,ne⟩ := bad
  have := h.1
  have ll : v=z+1 := by omega
  have := duo_first p h
  rw [← E_single (i := i) a l, ← E_single (i := j) b ll]
  unfold E
  rw [if_neg ne,if_neg (show j%2≠c by omega)]
  omega

theorem adj_jump (p : x < y) (h : EqualBlocks duo x y z v)
    (e : i%2=j%2) (a : (r x+x%2+r y)%2=c) (b : (r z+z%2+r v)%2=c)
    (ref : y+z=2*D) (sum : adj (i+1) y+adj j z=2*D+1) :
    P (2*D+1) (adj i x) ≠ P (2*D+1) (adj (i+1) y) ↔ Bad c i x y := by
  have pos := adj_pos (i := i) p
  by_cases bad : Bad c i x y
  · have ne := adj_mismatch p h e a b ref bad
    have l := adj_one (i := i) bad.1
    have := r_lt (adj i x)
    have := r_lt (adj j z)
    have := P_lt (2*D+1) (adj i x)
    rw [l,P_step (by omega),show 2*D+1-adj i x-1=adj j z by omega]
    exact iff_of_true (by omega) bad
  · have match' := (adj_match p h e a b bad).2
    have step := P_equal (C := 2*D+1) (a := adj i x) (L := adj (i+1) y-adj i x) (by omega)
    rw [show 2*D+1-adj i x-(adj (i+1) y-adj i x)=adj j z by omega,
        show adj i x+(adj (i+1) y-adj i x)=adj (i+1) y by omega] at step
    exact iff_of_false (not_not.mpr (step match'.2)) bad

/-- The local expression E and the reflected prefix P change at precisely
the same cuts. This allows all exceptional tiles to be compared at once. -/
theorem adjust_coherent (pal : Mirrored m u) (alt : Alt m u)
    (odd : m%2=1) (pos : NonemptyTiles m f) (sym : Opposite m f (2*D))
    (h : Reads m u f duo) : Coherent m u (adjust f) D := by
  obtain ⟨c,hc,check⟩ := check_const pal pos sym h
  have sym' := adjusted_sym odd sym
  have jmp (i : ℕ) (hi : i < m) :
      jump (2*D+1) (adjust f) i ↔ Bad c i (f i) (f (i+1)) := by
    have hj : m-1-i < m := by omega
    have e := (pal i hi).symm
    have ref := sym (i+1) hi
    have sum := sym' (i+1) hi
    rw [show m-(i+1)=m-1-i by omega] at ref sum
    exact adj_jump (pos i hi) (h i hi _ hj e) (alt i hi _ hj e)
      (check i hi) (check _ hj) ref sum
  have const (i : ℕ) (hi : i ≤ m) :
      (E c i (f i) + P (2*D+1) (adjust f i))%2 =
      (E c 0 (f 0) + P (2*D+1) (adjust f 0))%2 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have size : f (i+1)=f i+1 ∨ f i%2=f (i+1)%2 := by
        have := pos i hi
        have := duo_size pal sym h i hi
        omega
      have pair := (jmp i hi).trans (E_step (i := i) (check i hi) size).symm
      unfold jump at pair
      have := E_lt c i (f i)
      have := E_lt c (i+1) (f (i+1))
      have := P_lt (2*D+1) (adjust f i)
      have := P_lt (2*D+1) (adjust f (i+1))
      apply Eq.trans _ (ih (by omega))
      omega
  refine ⟨fun i hi => (adj_pos (i := i) (pos i hi)).le,sym',?_,?_⟩
  · intro i hi
    have := adj_pos (i := i) (pos i hi)
    have := adj_bounds i (f i)
    have := adj_bounds (i+1) (f (i+1))
    right
    unfold adjust
    omega
  intro i hi j hj cond
  have balance := (const i (by omega)).trans (const j (by omega)).symm
  have pi := (adj_bounds i (f i)).2.2
  have pj := (adj_bounds j (f j)).2.2
  have same : u i = u j ∧ ¬ Bad c i (f i) (f (i+1)) ∧ ¬ Bad c j (f j) (f (j+1)) ∨
      Bad c i (f i) (f (i+1)) ∧ Bad c j (f j) (f (j+1)) := by
    rcases cond with eq|⟨ji,jj⟩
    · have := alt i hi j hj eq
      have := (h i hi j hj eq).1
      have := pos i hi
      have := pos j hj
      unfold Bad
      omega
    · exact .inr ⟨(jmp i hi).mp ji, (jmp j hj).mp jj⟩
  rcases same with ⟨eq,ok,ok'⟩|⟨a,b⟩
  · have e := alt i hi j hj eq
    obtain ⟨s,t⟩ := adj_match (pos i hi) (h i hi j hj eq) e (check i hi) (check j hj) ok
    have := P_lt (2*D+1) (adjust f i)
    have := P_lt (2*D+1) (adjust f j)
    refine ⟨t.1,fun _ => ⟨pi.trans (e.trans pj.symm),.inl ⟨?_,?_,by omega,t.2⟩⟩⟩
    · exact not_not.mp (mt (jmp i hi).mp ok)
    · exact not_not.mp (mt (jmp j hj).mp ok')
  · have li : adjust f (i+1) = adjust f i + 1 := adj_one a.1
    have lj : adjust f (j+1) = adjust f j + 1 := adj_one b.1
    have e : i%2=j%2 := by have := a.2; have := b.2; omega
    refine ⟨by omega,fun _ => ⟨pi.trans (e.trans pj.symm),.inr ⟨li,lj,
      (jmp i hi).mpr a,(jmp j hj).mpr b,?_⟩⟩⟩
    rw [E_single (i := i) (check i hi) a.1,E_single (i := j) (check j hj) b.1] at balance
    exact balance

end FourLetters

/-! ## Reduction to the odd case -/

namespace FourLetters

variable {m : ℕ} {u f : Seq}

/-- For an alternating palindrome, an occurrence in the four-letter
Rudin–Shapiro word entails an occurrence over every finite alphabet. -/
theorem strong (pal : Mirrored m u) (hm : 0 < m) (alt : Alt m u)
    (pos : NonemptyTiles m f) (h : Reads m u f (code r)) :
    ∃ g, NonemptyTiles m g ∧ Forced m u g := by
  suffices aux : ∀ N : ℕ, ∀ f, NonemptyTiles m f → Reads m u f (code r) →
      f m-f 0 ≤ N → ∃ g, NonemptyTiles m g ∧ Forced m u g from aux _ f pos h le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro f p hh size
    have sym := opposite_of_reads pal p.ordered hh
    have par := tile_parity pal p sym hh
    rcases show (f 0+f m)%2=0 ∨ (f 0+f m)%2=1 by omega with e|e
    · have q := same_parity p.ordered (fun i hi => (par i hi).trans e)
      let g i := f i/2
      rcases show f 0%2=0 ∨ f 0%2=1 by omega with z|z
      · have cut (i : ℕ) (hi : i ≤ m) : f i + 0 = 2*g i := by
          have := q i hi
          unfold g
          omega
        obtain ⟨pg,hg⟩ := halve_reads 0 g cut hh p halve_r
        have := p 0 hm
        have := p.ordered.le (i := 0+1) (j := m) hm le_rfl
        have := cut 0 (by omega)
        have := cut m le_rfl
        exact ih (N-1) (by omega) g pg hg (by omega)
      · have cut (i : ℕ) (hi : i ≤ m) : f i = 2*g i+1 := by
          have := q i hi
          unfold g
          omega
        obtain ⟨pg,hg⟩ := halve_odd cut hh p
        have sy := opposite_of_reads pal pg.ordered hg
        let D := (g 0+g m)/2
        rcases show g 0+g m=2*D ∨ g 0+g m=2*D+1 by unfold D; omega with t|t
        · rw [t] at sy
          have coh := adjust_coherent pal alt (mirrored_odd pal alt hm) pg sy hg
          exact ⟨adjust g,fun i hi => adj_pos (pg i hi),coh.force pal⟩
        · rw [t] at sy
          exact ⟨g,pg,duo_odd pal alt pg sy hg⟩
    · rw [show f 0+f m=2*((f 0+f m)/2)+1 by omega] at sym
      exact ⟨f,p,force_odd pal p.ordered sym (fun i hi => (par i hi).trans e) hh⟩

end FourLetters

/-! ## The list representation of a pattern -/

namespace FourLetters

open OMA.S_arxiv_2005_05505

variable {α : Type} {k : ℕ} {p : List ℕ} {w : ℕ → Fin k} {f d : Seq}

def labels (p : List ℕ) (i : ℕ) := p[i]?.getD 0

theorem labels_eq {i : ℕ} (hi : i < p.length) : labels p i = p[i] := by
  unfold labels
  rw [List.getElem?_eq_getElem hi]
  rfl

theorem labels_pal (pal : p.reverse = p) : Mirrored p.length (labels p) := by
  intro i hi
  have eq := List.getElem?_reverse hi
  rw [pal] at eq
  exact congrArg (fun o => o.getD 0) eq.symm

def slice (w : ℕ → α) (a L : ℕ) := List.ofFn (fun j : Fin L => w (a+j))

theorem slice_len (w : ℕ → α) (a L : ℕ) : (slice w a L).length = L :=
  List.length_ofFn

theorem slice_add (w : ℕ → α) (a L M : ℕ) :
    slice w a (L+M) = slice w a L ++ slice w (a+L) M := by
  unfold slice
  rw [List.ofFn_add]
  simp only [Fin.val_castLE, Fin.val_natAdd,Nat.add_assoc]

theorem slice_eq {w : ℕ → α} {a b c d : ℕ} :
    slice w a (b-a) = slice w c (d-c) ↔ EqualBlocks w a b c d := by
  unfold EqualBlocks
  constructor
  · intro h
    have e := congrArg List.length h
    rw [slice_len,slice_len] at e
    refine ⟨e,fun t ht => ?_⟩
    unfold slice at h
    rw [← e,List.ofFn_inj] at h
    exact congrFun h ⟨t,ht⟩
  · rintro ⟨e,h⟩
    unfold slice
    rw [← e,List.ofFn_inj]
    exact funext fun t => h t.val t.isLt

theorem slice_prefix {w : ℕ → α} {a : ℕ} {s t : List α}
    (h : slice w a (s ++ t).length = s ++ t) : slice w a s.length = s := by
  rw [List.length_append,slice_add] at h
  exact List.append_inj_left h (slice_len _ _ _)

theorem image_step (h : ℕ → List α) (i : ℕ) (hi : i < p.length) :
    (p.take (i+1)).flatMap h = (p.take i).flatMap h ++ h (labels p i) := by
  rw [List.take_succ_eq_append_getElem hi,List.flatMap_append,List.flatMap_singleton,labels_eq hi]

theorem extract (occ : Occurs p w) :
    ∃ f, NonemptyTiles p.length f ∧ Reads p.length (labels p) f w := by
  obtain ⟨h,ne,a,all⟩ := occ
  change slice w a (p.flatMap h).length = p.flatMap h at all
  have pref (i : ℕ) :
      slice w a ((p.take i).flatMap h).length = (p.take i).flatMap h := by
    apply slice_prefix (t := (p.drop i).flatMap h)
    rw [← List.flatMap_append,List.take_append_drop]
    exact all
  let f (i : ℕ) := a + ((p.take i).flatMap h).length
  have step (i : ℕ) (hi : i < p.length) :
      f i < f (i+1) ∧ slice w (f i) (f (i+1)-f i) = h (labels p i) := by
    have pos := List.length_pos_of_ne_nil (ne (labels p i) (by
      rw [labels_eq hi]
      exact List.getElem_mem hi))
    have eq := pref (i+1)
    rw [image_step h i hi,List.length_append,slice_add,pref] at eq
    unfold f
    rw [image_step h i hi,List.length_append,← Nat.add_assoc,Nat.add_sub_cancel_left]
    exact ⟨by omega,List.append_cancel_left eq⟩
  refine ⟨f,fun i hi => (step i hi).1,?_⟩
  intro i hi j hj eq
  rw [← slice_eq,(step i hi).2,(step j hj).2,eq]

theorem extract_four (hd : ∀ n, d n < 2) (occ : Occurs p (four d hd)) :
    ∃ f, NonemptyTiles p.length f ∧ Reads p.length (labels p) f (code d) := by
  obtain ⟨f,pos,read⟩ := extract occ
  refine ⟨f,pos,?_⟩
  intro i hi j hj same
  have e := read i hi j hj same
  exact ⟨e.1,fun t ht => congrArg Fin.val (e.2 t ht)⟩

end FourLetters

/-! ## Reconstructing the morphism -/

namespace FourLetters

open OMA.S_arxiv_2005_05505

variable {k : ℕ} {p : List ℕ} {w : ℕ → Fin k} {f : Seq}

/-- Turn a tiling back into a non-erasing morphism by reading any one
representative of each variable. -/
theorem assemble (pos : NonemptyTiles p.length f) (read : Reads p.length (labels p) f w) :
    Occurs p w := by
  classical
  let word (i : ℕ) := slice w (f i) (f (i+1)-f i)
  have choose_word (x : ℕ) : ∃ s, ∀ i < p.length, labels p i = x → word i = s := by
    by_cases ex : ∃ j < p.length, labels p j = x
    · obtain ⟨j,hj,e⟩ := ex
      exact ⟨word j, fun i hi t => slice_eq.mpr (read i hi j hj (t.trans e.symm))⟩
    · exact ⟨[],fun i hi t => (ex ⟨i,hi,t⟩).elim⟩
  choose h good using choose_word
  refine ⟨h,?_,f 0,?_⟩
  · intro x hx
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem hx
    rw [← good x i hi ((labels_eq hi).trans e)]
    apply List.length_pos_iff.mp
    unfold word
    rw [slice_len]
    exact Nat.sub_pos_of_lt (pos i hi)
  have pref (i : ℕ) (hi : i ≤ p.length) :
      slice w (f 0) (f i-f 0) = (p.take i).flatMap h := by
    induction i with
    | zero => simp [slice]
    | succ i ih =>
      have le := pos.ordered.le (i := 0) (j := i) (by omega) (by omega)
      have lt := pos i hi
      rw [image_step h i hi,← ih (by omega),← good (labels p i) i hi rfl]
      change slice w (f 0) (f (i+1)-f 0) = _ ++ word i
      rw [show f (i+1)-f 0 = f i-f 0 + (f (i+1)-f i) by omega,slice_add,
          Nat.add_sub_of_le le]
  have all := pref p.length le_rfl
  rw [List.take_length] at all
  have len := congrArg List.length all
  rw [slice_len] at len
  change slice w (f 0) (p.flatMap h).length = p.flatMap h
  rwa [← len]

theorem unavoidable (pal : p.reverse = p)
    (one : Occurs p (four b b_lt)) (two : Occurs p (four r r_lt)) :
    Occurs p w := by
  by_cases nil : p = []
  · subst p
    exact ⟨fun _ => [], by simp,0,by simp⟩
  have hm := List.length_pos_of_ne_nil nil
  have mir := labels_pal pal
  obtain ⟨_,pos,rd⟩ := extract_four b_lt one
  have alt := paperfolding mir hm pos rd
  obtain ⟨_,pos',rd'⟩ := extract_four r_lt two
  obtain ⟨_,ne,hard⟩ := strong mir hm alt pos' rd'
  obtain ⟨_,_,all⟩ := hard (Fin k)
  obtain ⟨_,_,_,same,read⟩ := all w
  exact assemble (fun i hi => (same _ hi).mp (ne i hi)) read

end FourLetters

open FourLetters OMA.S_arxiv_2005_05505

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_05505.main := by
  rintro p pal ⟨k,w,avoid⟩
  by_cases one : Occurs p (four b b_lt)
  · exact ⟨four r r_lt, fun two => avoid (unavoidable pal one two)⟩
  · exact ⟨four b b_lt, one⟩
