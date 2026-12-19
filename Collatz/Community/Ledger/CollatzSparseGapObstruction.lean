import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace CollatzConjecture.CollatzSparseGapObstruction

open Polynomial
open scoped BigOperators

/-- A finite excess of distinct integer residues rules out divisibility of a
polynomial value. The second polynomial is its low-coefficient part. -/
theorem excess_roots {d : ℕ} (p q : ℤ[X]) (z : ℤ)
    (e m : Fin (d+1) → ℤ) (injective : Function.Injective e)
    (nonzero : q ≠ 0) (degree : q.natDegree ≤ d)
    (obs : ∀ i, m i ∣ z - e i)
    (high : ∀ i, C (m i) ∣ p-q)
    (size : ∀ i, |q.eval (e i)| < m i) :
    ∃ i, ¬ m i ∣ p.eval z := by
  by_contra! all
  apply nonzero
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q injective
  · intro i
    obtain ⟨w,hw⟩ := high i
    have hd : m i ∣ p.eval (e i) - q.eval (e i) := by
      refine ⟨w.eval (e i), ?_⟩
      simpa using congrArg (fun f : ℤ[X] => f.eval (e i)) hw
    have hz := dvd_trans (obs i) (Polynomial.sub_dvd_eval_sub z (e i) p)
    have hp : m i ∣ p.eval (e i) := by simpa using dvd_sub (all i) hz
    apply Int.eq_zero_of_abs_lt_dvd _ (size i)
    simpa using dvd_sub hp hd
  · simp
    omega

/-- Among n+1 ordered disjoint blocks, n token positions miss one block. -/
theorem empty_block {n : ℕ} (lo hi : Fin (n+1) → ℕ)
    (ordered : ∀ i j, i < j → hi i ≤ lo j) (position : Fin n → ℕ) :
    ∃ b, ∀ i, position i < lo b ∨ hi b ≤ position i := by
  by_contra! all
  choose f hf using all
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · have h := ordered i j lt
      have a := hf i
      have c := hf j
      rw [eq] at a
      omega
    · exact same
    · have h := ordered j i gt
      have a := hf i
      have c := hf j
      rw [eq] at a
      omega
  have h := Fintype.card_le_of_injective f inj
  simp at h

/-- An integer coefficient token represents ±2^bit times X^deg. -/
structure Token where
  bit : ℕ
  deg : ℕ
  negative : Bool

def Token.sign (t : Token) : ℤ := if t.negative then -1 else 1

noncomputable def Token.term (t : Token) : ℤ[X] :=
  monomial t.deg ((2:ℤ)^t.bit * t.sign)

noncomputable def encoded {n : ℕ} (t : Fin n → Token) : ℤ[X] := ∑ i, (t i).term

private noncomputable def lowPart {n : ℕ} (t : Fin n → Token) (l : ℕ) : ℤ[X] :=
  ∑ i, if (t i).bit < l then (t i).term else 0

private theorem drop_high {n : ℕ} (t : Fin n → Token) (l h : ℕ)
    (empty : ∀ i, (t i).bit < l ∨ h ≤ (t i).bit) :
    C ((2:ℤ)^h) ∣ encoded t - lowPart t l := by
  unfold encoded lowPart
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  by_cases small : (t i).bit < l
  · simp [small]
  · simp only [small,ite_false,sub_zero]
    obtain ⟨k,hk⟩ := pow_dvd_pow (2:ℤ) ((empty i).resolve_left small)
    refine ⟨monomial (t i).deg (k * (t i).sign), ?_⟩
    simp only [Token.term,hk,Polynomial.C_mul_monomial,mul_assoc]

private theorem low_degree {n d : ℕ} (t : Fin n → Token) (l : ℕ)
    (deg : ∀ i, (t i).deg ≤ d) : (lowPart t l).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  split
  · exact le_trans (Polynomial.natDegree_monomial_le _) (deg i)
  · simp

private theorem low_bound {n d : ℕ} (t : Fin n → Token) (l : ℕ)
    (deg : ∀ i, (t i).deg ≤ d) (x : ℤ) :
    |(lowPart t l).eval x| ≤ (n:ℤ)*2^l*(max 1 |x|)^d := by
  let M : ℤ := 2^l * (max 1 |x|)^d
  unfold lowPart
  change |(evalRingHom x) _| ≤ _
  rw [map_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have one : (1:ℤ) ≤ max 1 |x| := le_max_left _ _
  have each (i : Fin n) :
      |(if (t i).bit < l then (t i).term else 0).eval x| ≤ M := by
    by_cases sm : (t i).bit < l
    · simp only [sm,ite_true,Token.term,eval_monomial,abs_mul,abs_pow]
      have hs : |(t i).sign| = 1 := by unfold Token.sign; split <;> decide
      rw [hs,mul_one]
      dsimp [M]
      rw [abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
      exact mul_le_mul (pow_le_pow_right₀ (by decide) sm.le)
        ((pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _).trans
           (pow_le_pow_right₀ one (deg i))) (by positivity) (by positivity)
    · simp [sm,M]
  calc
    _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum (fun i _ => each i)
    _ = _ := by simp [M,mul_assoc]

/-- A finite-precision integer certificate. The S=n+1 tokens have arbitrary
bit positions. One token is at bit zero and the encoded polynomial is
primitive at two. In each block the supplied d+1 partial integers are
distinct. All other hypotheses concern only positions, observations and
integer size bounds; no root or truncated-polynomial condition is assumed. -/
theorem sparse_exclusion {n d H : ℕ} (t : Fin (n+1) → Token)
    (atZero : (t 0).bit = 0) (primitive : ¬ C (2:ℤ) ∣ encoded t)
    (degrees : ∀ i, (t i).deg ≤ d)
    (lo hi : Fin (n+1) → ℕ) (positive : ∀ b, 0 < lo b)
    (ordered : ∀ i j, i < j → hi i ≤ lo j)
    (e : Fin (n+1) → Fin (d+1) → ℤ)
    (prec : Fin (n+1) → Fin (d+1) → ℕ)
    (different : ∀ b, Function.Injective (e b))
    (inside : ∀ b i, prec b i ≤ hi b)
    (available : ∀ b i, prec b i ≤ H) (z : ℤ)
    (obs : ∀ b i, (2:ℤ)^(prec b i) ∣ z-e b i)
    (space : ∀ b i, ((n+1:ℕ):ℤ)*2^(lo b)*(max 1 |e b i|)^d < 2^(prec b i)) :
    ¬ (2:ℤ)^H ∣ (encoded t).eval z := by
  obtain ⟨b,clean⟩ := empty_block lo hi ordered (fun i => (t i.succ).bit)
  have untouched (i : Fin (n+1)) : (t i).bit < lo b ∨ hi b ≤ (t i).bit :=
    Fin.cases (Or.inl (by simpa [atZero] using positive b)) (fun j => clean j) i
  let q := lowPart t (lo b)
  have nz : q ≠ 0 := by
    intro zero
    apply primitive
    have h := drop_high t (lo b) 1 (fun i => by
      by_cases sm : (t i).bit < lo b
      · exact Or.inl sm
      · exact Or.inr (by have := positive b; omega))
    change C ((2:ℤ)^1) ∣ encoded t - q at h
    simpa [zero] using h
  obtain ⟨i,miss⟩ := excess_roots (encoded t) q z (e b) (fun i => (2:ℤ)^prec b i)
    (different b) nz (low_degree t _ degrees) (obs b)
    (fun i => drop_high t _ _ (fun j => (untouched j).imp_right (le_trans (inside b i))))
    (fun i => (low_bound t _ degrees _).trans_lt (space b i))
  intro hz
  exact miss (dvd_trans (pow_dvd_pow 2 (available b i)) hz)

/-- A positional certificate for a sequence of completion bits. The observed
prefixes are known modulo the next power of two. The only size check on
the data is an inequality between consecutive bit positions. -/
theorem completion_prefix {n d c : ℕ} (t : Fin (n+1) → Token)
    (atZero : (t 0).bit = 0) (primitive : ¬ C (2:ℤ) ∣ encoded t)
    (degrees : ∀ i, (t i).deg ≤ d) (tokens : n+1 ≤ 2^c)
    (L : ℕ → ℕ) (increasing : Monotone L) (first : 0<L 0)
    (e : ℕ → ℤ) (distinct : Function.Injective e) (z : ℤ)
    (small : ∀ j < (n+1)*(d+1), |e j| ≤ 2^(L j+1))
    (obs : ∀ j < (n+1)*(d+1), (2:ℤ)^(L (j+1)) ∣ z-e j)
    (room : ∀ j < (n+1)*(d+1), c+L j+(L j+1)*d < L (j+1)) :
    ¬ (2:ℤ)^(L ((n+1)*(d+1))) ∣ (encoded t).eval z := by
  let idx := fun (b : Fin (n+1)) (i : Fin (d+1)) => b.val*(d+1)+i.val
  have endBlock (b : Fin (n+1)) (i : Fin (d+1)) :
      idx b i < (b.val+1)*(d+1) := by
    dsimp [idx]
    rw [Nat.succ_mul]
    omega
  have endAll (b : Fin (n+1)) : (b.val+1)*(d+1) ≤ (n+1)*(d+1) :=
    Nat.mul_le_mul_right _ b.isLt
  have idxBound (b : Fin (n+1)) (i : Fin (d+1)) :
      idx b i < (n+1)*(d+1) := lt_of_lt_of_le (endBlock b i) (endAll b)
  apply sparse_exclusion t atZero primitive degrees
    (fun b => L (b.val*(d+1))) (fun b => L ((b.val+1)*(d+1)))
    (fun b => first.trans_le (increasing (Nat.zero_le _)))
    (fun b k lt => increasing (Nat.mul_le_mul_right _ lt))
    (fun b i => e (idx b i)) (fun b i => L (idx b i+1))
    (fun b i j he => by
      have h := distinct he
      apply Fin.ext
      exact Nat.add_left_cancel h)
    (fun b i => increasing (endBlock b i))
    (fun b i => increasing (idxBound b i)) z
    (fun b i => obs _ (idxBound b i))
  intro b i
  let j := idx b i
  have jb : j < (n+1)*(d+1) := idxBound b i
  have tok : ((n+1:ℕ):ℤ) ≤ 2^c := by exact_mod_cast tokens
  have po : L (b.val*(d+1)) ≤ L j := increasing (Nat.le_add_right _ _)
  have arg : max 1 |e j| ≤ (2:ℤ)^(L j+1) := max_le
    (one_le_pow₀ (by decide)) (small j jb)
  calc
    _ ≤ (2:ℤ)^c * 2^(L j) * ((2:ℤ)^(L j+1))^d := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by exact le_trans (by decide : (0:ℤ)≤1) (le_max_left _ _)) arg d) (by positivity) (by positivity)
      exact mul_le_mul tok (pow_le_pow_right₀ (by decide) po) (by positivity) (by positivity)
    _ = 2^(c+L j+(L j+1)*d) := by rw [pow_add (2:ℤ) (c+L j) ((L j+1)*d),pow_mul (2:ℤ) (L j+1) d,pow_add (2:ℤ) c (L j)]
    _ < _ := pow_lt_pow_right₀ (by decide) (room j jb)

/-- A verified prefix of 2^37 completions at raw clocks separated by 43 is
enough for any normalized polynomial with (terms)*(degree+1) < 2^37.
Positions in the encoded sum are 2^(raw clock). This is a finite-data
statement and permits arbitrary higher digits and coefficient exponents. -/
theorem stretched37 {n d : ℕ} (t : Fin (n+1) → Token)
    (atZero : (t 0).bit = 0) (primitive : ¬ C (2:ℤ) ∣ encoded t)
    (degrees : ∀ i, (t i).deg ≤ d) (budget : (n+1)*(d+1) < 2^37)
    (s : ℕ → ℕ) (clockOrder : Monotone s)
    (e : ℕ → ℤ) (different : Function.Injective e) (z : ℤ)
    (gap : ∀ j < 2^37-1, s j + 43 ≤ s (j+1))
    (small : ∀ j < 2^37-1, |e j| ≤ 2^(2^(s j)+1))
    (obs : ∀ j < 2^37-1, (2:ℤ)^(2^(s (j+1))) ∣ z-e j) :
    ¬ (2:ℤ)^(2^(s (2^37-1))) ∣ (encoded t).eval z := by
  let K := (n+1)*(d+1)
  have lim : K ≤ 2^37-1 := by dsimp [K]; omega
  have tok : n+1 ≤ 2^37 := by
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)) budget.le
  have db : d ≤ 2^37 := by
    exact (Nat.le_succ d).trans ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans budget.le)
  let L := fun j => 2^(s j)
  have mono : Monotone L := fun i j h => pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (clockOrder h)
  have room (j : ℕ) (hj : j<K) : 37+L j+(L j+1)*d < L (j+1) := by
    have point : 0<L j := by dsimp [L]; positivity
    have mult := Nat.mul_le_mul_left (L j+1) db
    have growth : L j * 2^43 ≤ L (j+1) := by
      calc
        _ = 2^(s j+43) := (pow_add (2:ℕ) (s j) 43).symm
        _ ≤ _ := pow_le_pow_right₀ (by decide) (gap j (lt_of_lt_of_le hj lim))
    norm_num only [Nat.reducePow] at mult growth
    omega
  have reject := completion_prefix t atZero primitive degrees tok L mono (by dsimp [L]; positivity)
    e different z (fun j h => small j (lt_of_lt_of_le h lim))
    (fun j h => obs j (lt_of_lt_of_le h lim)) room
  intro divides
  exact reject (dvd_trans (pow_dvd_pow (2:ℤ) (mono lim)) divides)

/-- Integer formed from the first k occupied positions. -/
def digitWord (L : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => digitWord L k + 2^(L k)

private theorem word_strict (L : ℕ → ℕ) : StrictMono (digitWord L) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp only [digitWord,lt_add_iff_pos_right]
  positivity

private theorem word_small {L : ℕ → ℕ} (inc : StrictMono L) (j : ℕ) :
    |digitWord L (j+1)| ≤ 2^(L j+1) := by
  have base (k : ℕ) : digitWord L k < 2^(L k) := by
    induction k with
    | zero => simp only [digitWord]; positivity
    | succ k ih =>
      calc
        digitWord L (k+1) < (2:ℤ)^(L k+1) := by
          rw [digitWord,pow_succ]
          linarith
        _ ≤ _ := pow_le_pow_right₀ (by decide) (inc (Nat.lt_succ_self k))
  have nonneg := (word_strict L).monotone (Nat.zero_le (j+1))
  change 0 ≤ digitWord L (j+1) at nonneg
  rw [abs_of_nonneg nonneg,digitWord,pow_succ]
  linarith [base j]

private theorem word_tail {L : ℕ → ℕ} (inc : Monotone L) {a b : ℕ} (h : a≤b) :
    (2:ℤ)^(L a) ∣ digitWord L b - digitWord L a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    have hd := dvd_add ih (pow_dvd_pow (2:ℤ) (inc ab))
    convert hd using 1
    simp only [digitWord]
    ring

/-- The candidate's only arithmetic observation is its congruence to the
explicit low digit word. The unused tail of the strictly increasing clock
sequence may be chosen arbitrarily. -/
theorem digit_word37 {n d : ℕ} (t : Fin (n+1) → Token)
    (atZero : (t 0).bit = 0) (primitive : ¬ C (2:ℤ) ∣ encoded t)
    (degrees : ∀ i, (t i).deg ≤ d) (budget : (n+1)*(d+1) < 2^37)
    (s : ℕ → ℕ) (inc : StrictMono s)
    (gap : ∀ j < 2^37-1, s j+43 ≤ s (j+1)) (z : ℤ)
    (obs : (2:ℤ)^(2^(s (2^37-1))) ∣ z-digitWord (fun j => 2^(s j)) (2^37-1)) :
    ¬ (2:ℤ)^(2^(s (2^37-1))) ∣ (encoded t).eval z := by
  let L := fun j => 2^(s j)
  have mono : StrictMono L := fun i j h => pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (inc h)
  apply stretched37 t atZero primitive degrees budget s inc.monotone
    (fun j => digitWord L (j+1))
    (fun _ _ eq => Nat.succ.inj ((word_strict L).injective eq)) z gap
    (fun j _ => word_small mono j)
  intro j hj
  have hi := dvd_trans (pow_dvd_pow (2:ℤ) (mono.monotone hj)) obs
  have tail := word_tail mono.monotone hj
  exact (show (2:ℤ)^(L (j+1)) ∣ z - digitWord L (j+1) by
    convert dvd_add hi tail using 1
    ring)

private theorem digitWord_congr {L L' : ℕ → ℕ} (k : ℕ)
    (h : ∀ j < k, L j = L' j) : digitWord L k = digitWord L' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [digitWord,digitWord,ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),h k (Nat.lt_succ_self _)]

/-- Only observations at the finitely many clocks through 2^37−1 matter.
No condition is placed on the clock function after that index. -/
theorem finite_word37 {n d : ℕ} (t : Fin (n+1) → Token)
    (atZero : (t 0).bit = 0) (primitive : ¬ C (2:ℤ) ∣ encoded t)
    (degrees : ∀ i, (t i).deg ≤ d) (budget : (n+1)*(d+1) < 2^37)
    (s : ℕ → ℕ) (gap : ∀ j < 2^37-1, s j+43 ≤ s (j+1)) (z : ℤ)
    (obs : (2:ℤ)^(2^(s (2^37-1))) ∣ z-digitWord (fun j => 2^(s j)) (2^37-1)) :
    ¬ (2:ℤ)^(2^(s (2^37-1))) ∣ (encoded t).eval z := by
  let k : ℕ := 2^37-1
  let p := fun j => s (min j k)+(j-k)
  have before (j : ℕ) (h : j≤k) : p j = s j := by simp [p,min_eq_left h,Nat.sub_eq_zero_of_le h]
  have after (j : ℕ) (h : k≤j) : p j = s k+(j-k) := by simp [p,min_eq_right h]
  have trueGap (j : ℕ) (h : j<k) : p j+43 ≤ p (j+1) := by
    rw [before j h.le,before (j+1) h]
    exact gap j h
  have inc : StrictMono p := by
    apply strictMono_nat_of_lt_succ
    intro j
    by_cases h : j<k
    · have := trueGap j h
      omega
    · have kj : k≤j := Nat.le_of_not_lt h
      rw [after j kj,after (j+1) (Nat.le_succ_of_le kj)]
      omega
  have w := digitWord_congr (L:=fun j => 2^(p j)) (L':=fun j => 2^(s j)) k
    (fun j hj => congrArg (fun a => 2^a) (before j hj.le))
  have last := before k (le_refl _)
  have input : (2:ℤ)^(2^(p k)) ∣ z-digitWord (fun j => 2^(p j)) k := by
    rw [w,last]
    exact obs
  have out := digit_word37 t atZero primitive degrees budget p inc trueGap z input
  change ¬ (2:ℤ)^(2^(p k)) ∣ (encoded t).eval z at out
  rwa [last] at out

#print axioms finite_word37

#print axioms digit_word37

#print axioms stretched37

#print axioms completion_prefix

#print axioms sparse_exclusion
end CollatzConjecture.CollatzSparseGapObstruction
