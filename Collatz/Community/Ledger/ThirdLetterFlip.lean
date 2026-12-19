import Mathlib

/-!
# Third-letter flip identity `(2,12) <-> (3,26)` (delegate lean-de5b855c8e83)

Exact finite/algebraic statement from n-faa8329a5f sec. 2.

Definitions, exactly as delegated:
* shortcut map `T (2n) = n`, `T (2n+1) = (3(2n+1)+1)/2 = 3n+2`;
* a word is a list of bits, read in orbit order;
* `oddCount w` is the number of ones (sum of the bits);
* `c w` is defined by `c [] = 0`, appending `0` keeps `c`, and
  appending `1` at position `s` sends `c` to `3c + 2^s` — proved
  below as `c_append_zero` / `c_append_one` for the fold `cAux`;
* `Surviving w`: `2^j < 3^(oddCount (w.take j))` at every prefix;
* `Residue w a`: `a < 2^(w.length)` and the parity word of `a`
  under `T` of length `w.length` equals `w`;
* `IdenticalMerge m beta w w' a a'`: same length, both surviving,
  `a`/`a'` residues, `oddCount w = oddCount w' + m`,
  `c w = c w' + beta * 3^(oddCount w')`, and
  `(3^m * a + beta) % 2^(w.length) = a'`;
* `FirstMerge`: identical-merge with no proper prefix pair
  (residues reduced mod `2^t`) identical-merge for the same
  `(m, beta)`.

Results, for any bit suffix `z`, writing `w = 110z`, `wt = 111z`,
`s = 3 + z.length`:
1. `flip_c`: `c wt = c w + 14 * 3^(oddCount w - 2)`, and
   `flip_residue`: for residues `a` of `w` and `a_wt` of `wt`,
   `(27 * a_wt + 26) % 2^s = (9 * a + 12) % 2^s`.
2. `flip_firstMerge_iff`: for any `w'` of length `s` and residues
   `a`, `a_wt`, `a'` of `w`, `wt`, `w'`, `(w, w')` is a `(2,12)`
   first-merge pair iff `(wt, w')` is a `(3,26)` first-merge pair
   and the flip-down word `w = 110z` is surviving.  Together with
   `existsUnique_residue` (every bit word has exactly one residue)
   this is the restricted bijection of the delegate: flip maps
   `(2,12)` first-merge pairs with prefix `110` bijectively to
   `(3,26)` first-merge pairs with prefix `111` whose flip-down
   word is surviving, same `w'`, preserving first-merge status.

No claim is made that all `(2,12)`/`(3,26)` pairs lie in this class
(open; census `s ≤ 32` only).  No axioms beyond the standard ones,
no outside results assumed.  S cover / StepOnS / pointwise Q(B) /
callbacks / ChartAsk remain open regardless.
-/

namespace CollatzConjecture.ThirdLetterFlip

/-- Shortcut Collatz map: `T (2n) = n`, `T (2n+1) = (3(2n+1)+1)/2`. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

theorem T_two_mul (n : ℕ) : T (2 * n) = n := by
  unfold T
  rw [ite_eq_right (by omega)]
  omega

theorem T_two_mul_add_one (n : ℕ) : T (2 * n + 1) = 3 * n + 2 := by
  unfold T
  rw [ite_eq_left (by omega)]
  omega

/-- Number of ones in a bit word. -/
def oddCount : List ℕ → ℕ
  | [] => 0
  | b :: w => b + oddCount w

theorem oddCount_append (u v : List ℕ) :
    oddCount (u ++ v) = oddCount u + oddCount v := by
  induction u with
  | nil => simp [oddCount]
  | cons b u ih => simp [oddCount, ih, Nat.add_assoc]

/-- Fold defining `c`: scanning left to right, `pos` is the position
of the next letter and `acc` the `c`-value of the prefix so far. -/
def cAux : ℕ → ℕ → List ℕ → ℕ
  | _, acc, [] => acc
  | pos, acc, b :: w =>
      cAux (pos + 1) (if b = 1 then 3 * acc + 2 ^ pos else acc) w

/-- The affine constant `c_w`. -/
def c (w : List ℕ) : ℕ := cAux 0 0 w

private theorem cAux_append (pos acc : ℕ) (w : List ℕ) (b : ℕ) :
    cAux pos acc (w ++ [b]) =
      if b = 1 then 3 * cAux pos acc w + 2 ^ (pos + w.length)
      else cAux pos acc w := by
  induction w generalizing pos acc with
  | nil => simp [cAux]
  | cons b₀ w ih =>
      simp only [List.cons_append, List.length_cons]
      show cAux (pos + 1) _ (w ++ [b]) = _
      rw [ih]
      by_cases hb : b = 1 <;> simp [hb, cAux, Nat.add_assoc] <;> omega

theorem c_append_zero (w : List ℕ) : c (w ++ [0]) = c w := by
  unfold c
  rw [cAux_append]
  simp

theorem c_append_one (w : List ℕ) :
    c (w ++ [1]) = 3 * c w + 2 ^ w.length := by
  unfold c
  rw [cAux_append]
  simp

/-- A word is a list of bits. -/
def Bits (w : List ℕ) : Prop := ∀ b ∈ w, b = 0 ∨ b = 1

theorem bits_take {w : List ℕ} (hw : Bits w) (t : ℕ) :
    Bits (w.take t) :=
  fun b hb => hw b (List.mem_of_mem_take hb)

/-- Surviving word: `3^(o_j) > 2^j` at every prefix. -/
def Surviving (w : List ℕ) : Prop :=
  ∀ j ∈ List.range (w.length + 1), 1 ≤ j → 2 ^ j < 3 ^ oddCount (w.take j)

/-- Parity word of `a` under `T`, of length `s`, in orbit order. -/
def parityWord : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, s + 1 => a % 2 :: parityWord (T a) s

theorem parityWord_length (a s : ℕ) : (parityWord a s).length = s := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih => simp [parityWord, ih]

theorem parityWord_add (a m n : ℕ) :
    parityWord a (m + n) = parityWord a m ++ parityWord (T^[m] a) n := by
  induction m generalizing a with
  | zero => simp [parityWord]
  | succ m ih =>
      have h : m + 1 + n = (m + n) + 1 := by omega
      rw [h]
      simp only [parityWord, List.cons_append]
      rw [ih]
      congr 1

theorem parityWord_succ_append (a s : ℕ) :
    parityWord a (s + 1) = parityWord a s ++ [(T^[s] a) % 2] := by
  have h := parityWord_add a s 1
  simpa [parityWord] using h

theorem parityWord_take_of_le {a t s : ℕ} (h : t ≤ s) :
    parityWord a t = (parityWord a s).take t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  symm
  calc (parityWord a (t + n)).take t
      = ((parityWord a t) ++ parityWord (T^[t] a) n).take
          (parityWord a t).length := by
        rw [parityWord_add, parityWord_length]
    _ = parityWord a t := List.take_left

/-- `a` is the residue mod `2^(w.length)` with parity word `w`. -/
def Residue (w : List ℕ) (a : ℕ) : Prop :=
  a < 2 ^ w.length ∧ parityWord a w.length = w

/-- Identical-merge pair for `(m, beta)`. -/
def IdenticalMerge (m beta : ℕ) (w w' : List ℕ) (a a' : ℕ) : Prop :=
  w.length = w'.length ∧ Surviving w ∧ Surviving w' ∧
    Residue w a ∧ Residue w' a' ∧
    oddCount w = oddCount w' + m ∧
    c w = c w' + beta * 3 ^ oddCount w' ∧
    (3 ^ m * a + beta) % 2 ^ w.length = a'

/-- First-merge pair: identical-merge, and no proper prefix pair is. -/
def FirstMerge (m beta : ℕ) (w w' : List ℕ) (a a' : ℕ) : Prop :=
  IdenticalMerge m beta w w' a a' ∧
    ∀ t, 1 ≤ t → t < w.length →
      ¬ IdenticalMerge m beta (w.take t) (w'.take t) (a % 2 ^ t) (a' % 2 ^ t)

/-! ### Parity words and congruences -/

private theorem T_modEq_step {x y s : ℕ} (hpar : x % 2 = y % 2)
    (hT : T x ≡ T y [MOD 2 ^ s]) : x ≡ y [MOD 2 ^ (s + 1)] := by
  rcases Nat.even_or_odd x with ⟨n, hn⟩ | ⟨n, hn⟩
  · -- x = n + n, y even
    have hy : y % 2 = 0 := by omega
    obtain ⟨m, hm⟩ : ∃ m, y = 2 * m := ⟨y / 2, by omega⟩
    have hx : x = 2 * n := by omega
    subst hx; subst hm
    rw [T_two_mul, T_two_mul] at hT
    have h := hT.mul_left' 2
    rw [pow_succ']
    exact h
  · have hy : y % 2 = 1 := by omega
    obtain ⟨m, hm⟩ : ∃ m, y = 2 * m + 1 := ⟨y / 2, by omega⟩
    have hx : x = 2 * n + 1 := by omega
    subst hx; subst hm
    rw [T_two_mul_add_one, T_two_mul_add_one] at hT
    have h1 : 3 * n ≡ 3 * m [MOD 2 ^ s] :=
      Nat.ModEq.add_right_cancel' 2 hT
    have h2 : n ≡ m [MOD 2 ^ s / Nat.gcd (2 ^ s) 3] :=
      h1.cancel_left_div_gcd (by positivity)
    have hgcd : Nat.gcd (2 ^ s) 3 = 1 :=
      Nat.Coprime.pow_left s (by decide)
    rw [hgcd, Nat.div_one] at h2
    have h := h2.mul_left' 2
    rw [pow_succ']
    have h3 := h.add_left 1
    simpa [add_comm] using h3

theorem parityWord_eq_iff_modEq (x y s : ℕ) :
    parityWord x s = parityWord y s ↔ x ≡ y [MOD 2 ^ s] := by
  induction s generalizing x y with
  | zero =>
      simp [parityWord, Nat.ModEq, Nat.mod_one]
  | succ s ih =>
      constructor
      · intro h
        simp only [parityWord, List.cons.injEq] at h
        exact T_modEq_step h.1 ((ih (T x) (T y)).mp h.2)
      · intro h
        have hpar : x % 2 = y % 2 := by
          have h2 : x ≡ y [MOD 2] :=
            h.of_dvd ⟨2 ^ s, by rw [pow_succ']⟩
          exact h2
        have hT : T x ≡ T y [MOD 2 ^ s] := by
          -- forward direction: congruence mod 2^(s+1) descends under T
          rcases Nat.even_or_odd x with ⟨n, hn⟩ | ⟨n, hn⟩
          · have hy : y % 2 = 0 := by omega
            obtain ⟨m, hm⟩ : ∃ m, y = 2 * m := ⟨y / 2, by omega⟩
            have hx : x = 2 * n := by omega
            subst hx; subst hm
            rw [T_two_mul, T_two_mul]
            have h' : 2 * n ≡ 2 * m [MOD 2 * 2 ^ s] := by
              rwa [pow_succ'] at h
            have := h'.cancel_left_div_gcd (c := 2) (by positivity)
            have hgcd : Nat.gcd (2 * 2 ^ s) 2 = 2 := by
              apply Nat.gcd_eq_right
              exact ⟨2 ^ s, rfl⟩
            rwa [hgcd, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at this
          · have hy : y % 2 = 1 := by omega
            obtain ⟨m, hm⟩ : ∃ m, y = 2 * m + 1 := ⟨y / 2, by omega⟩
            have hx : x = 2 * n + 1 := by omega
            subst hx; subst hm
            rw [T_two_mul_add_one, T_two_mul_add_one]
            have h' : 2 * n + 1 ≡ 2 * m + 1 [MOD 2 * 2 ^ s] := by
              rwa [pow_succ'] at h
            have h1 : 2 * n ≡ 2 * m [MOD 2 * 2 ^ s] :=
              Nat.ModEq.add_right_cancel' 1 h'
            have h2 : n ≡ m [MOD 2 ^ s] := by
              have := h1.cancel_left_div_gcd (c := 2) (by positivity)
              have hgcd : Nat.gcd (2 * 2 ^ s) 2 = 2 := by
                apply Nat.gcd_eq_right
                exact ⟨2 ^ s, rfl⟩
              rwa [hgcd, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at this
            have h3 := h2.mul_left 3
            have h4 := h3.add_right 2
            simpa using h4
        simp only [parityWord, List.cons.injEq]
        exact ⟨hpar, (ih (T x) (T y)).mpr hT⟩

theorem residue_take {w : List ℕ} {a t : ℕ} (ha : Residue w a)
    (ht : t ≤ w.length) : Residue (w.take t) (a % 2 ^ t) := by
  constructor
  · rw [List.length_take, Nat.min_eq_left ht]
    exact Nat.mod_lt _ (by positivity)
  · rw [List.length_take, Nat.min_eq_left ht]
    have h1 : parityWord (a % 2 ^ t) t = parityWord a t := by
      rw [parityWord_eq_iff_modEq]
      exact Nat.mod_modEq a (2 ^ t)
    rw [h1, parityWord_take_of_le ht, ha.2]

theorem surviving_take {w : List ℕ} (hw : Surviving w) {t : ℕ}
    (ht : t ≤ w.length) : Surviving (w.take t) := by
  intro j hj hj1
  rw [List.length_take, Nat.min_eq_left ht] at hj
  have hjle : j ≤ t := by
    have := List.mem_range.mp hj
    omega
  have h := hw j (List.mem_range.mpr (by omega)) hj1
  rw [List.take_take, Nat.min_eq_left hjle]
  exact h

/-! ### Existence and uniqueness of residues -/

private theorem iterate_add_mul_pow (s : ℕ) (x k : ℕ) :
    T^[s] (x + k * 2 ^ s) = T^[s] x + k * 3 ^ oddCount (parityWord x s) := by
  induction s generalizing x k with
  | zero => simp [parityWord, oddCount]
  | succ s ih =>
      have hpar : (x + k * 2 ^ (s + 1)) % 2 = x % 2 := by
        have hdvd : 2 ∣ k * 2 ^ (s + 1) :=
          ⟨k * 2 ^ s, by rw [pow_succ]; ring⟩
        omega
      have hT : T (x + k * 2 ^ (s + 1)) =
          T x + (if x % 2 = 1 then 3 * k else k) * 2 ^ s := by
        have harg : x + k * 2 ^ (s + 1) = x + 2 * (k * 2 ^ s) := by
          rw [pow_succ]; ring
        rcases Nat.even_or_odd x with ⟨n, hn⟩ | ⟨n, hn⟩
        · have hx : x = 2 * n := by omega
          have hx0 : x % 2 = 0 := by omega
          rw [harg, hx0, hx]
          simp only [if_neg (by norm_num : ¬(0 : ℕ) = 1)]
          have e : 2 * n + 2 * (k * 2 ^ s) = 2 * (n + k * 2 ^ s) := by ring
          rw [e, T_two_mul, T_two_mul]
        · have hx : x = 2 * n + 1 := by omega
          have hx1 : x % 2 = 1 := by omega
          rw [harg, hx1, hx]
          simp only [if_true]
          have e : 2 * n + 1 + 2 * (k * 2 ^ s) =
              2 * (n + k * 2 ^ s) + 1 := by ring
          rw [e, T_two_mul_add_one, T_two_mul_add_one]
          ring
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hT]
      by_cases hx : x % 2 = 1
      · simp only [hx, if_true]
        rw [ih (T x) (3 * k)]
        simp only [parityWord, hx, oddCount]
        rw [pow_add]
        ring
      · simp only [hx, if_false]
        rw [ih (T x) k]
        have hx0 : x % 2 = 0 := by omega
        simp only [parityWord, hx0, oddCount, zero_add]

theorem existsUnique_residue {w : List ℕ} (hw : Bits w) :
    ∃! a, Residue w a := by
  have hex : ∃ a, Residue w a := by
    have key : ∀ w : List ℕ, Bits w → ∃ a, Residue w a := by
      intro w
      induction w using List.reverseRecOn with
      | nil => intro _; exact ⟨0, by simp [Residue, parityWord]⟩
      | append_singleton w b ih =>
        intro hw
        have hw' : Bits w := fun x hx => hw x (List.mem_append_left _ hx)
        have hb : b = 0 ∨ b = 1 := hw b (by simp)
        obtain ⟨a, ha⟩ := ih hw'
        -- candidates a and a + 2^w.length flip the next parity bit
        have hlen : (w ++ [b]).length = w.length + 1 := by simp
        have hnext : (T^[w.length] (a + 2 ^ w.length)) % 2 =
            1 - (T^[w.length] a) % 2 := by
          have h := iterate_add_mul_pow w.length a 1
          rw [ha.2] at h
          simp only [one_mul] at h
          rw [h]
          have hodd : (3 ^ oddCount w) % 2 = 1 := by
            rw [Nat.pow_mod]
            simp
          have hx2 : (T^[w.length] a) % 2 < 2 :=
            Nat.mod_lt _ (by norm_num)
          rw [Nat.add_mod, hodd]
          omega
        have hpar : ∀ x : ℕ, x % 2 ^ w.length = a % 2 ^ w.length →
            parityWord x w.length = w := by
          intro x hx
          have : parityWord x w.length = parityWord a w.length := by
            rw [parityWord_eq_iff_modEq]
            exact hx
          rwa [ha.2] at this
        by_cases hchoice : (T^[w.length] a) % 2 = b
        · refine ⟨a, ?_, ?_⟩
          · rw [hlen]
            have ha1 := ha.1
            have hpow : 2 ^ w.length ≤ 2 ^ (w.length + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · rw [hlen, parityWord_succ_append, hpar a rfl, hchoice]
        · refine ⟨a + 2 ^ w.length, ?_, ?_⟩
          · rw [hlen, pow_succ]
            have ha1 := ha.1
            omega
          · rw [hlen, parityWord_succ_append,
              hpar _ (by rw [Nat.add_mod_right]), hnext]
            congr 1
            have h1 : (T^[w.length] a) % 2 = 0 ∨
                (T^[w.length] a) % 2 = 1 := by omega
            rcases hb with rfl | rfl <;> rcases h1 with h1 | h1 <;>
              simp_all
    exact key w hw
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, ?_⟩
  intro a' ha'
  have hmod : a' ≡ a [MOD 2 ^ w.length] := by
    rw [← parityWord_eq_iff_modEq, ha'.2, ha.2]
  exact hmod.eq_of_lt_of_lt ha'.1 ha.1

/-! ### The `c` fold is affine in the accumulator -/

private theorem cAux_affine : ∀ (w : List ℕ), Bits w → ∀ (pos acc : ℕ),
    cAux pos acc w = 3 ^ oddCount w * acc + cAux pos 0 w := by
  intro w
  induction w with
  | nil => intro _ pos acc; simp [cAux, oddCount]
  | cons b w ih =>
      intro hw pos acc
      have hb : b = 0 ∨ b = 1 := hw b (by simp)
      have hw' : Bits w := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      rcases hb with rfl | rfl
      · simp only [cAux, oddCount, zero_add]
        rw [if_neg (by norm_num : ¬(0 : ℕ) = 1),
          if_neg (by norm_num : ¬(0 : ℕ) = 1),
          ih hw' (pos + 1) acc, ih hw' (pos + 1) 0]
      · simp only [cAux, oddCount, mul_zero, zero_add]
        rw [if_true, if_true,
          ih hw' (pos + 1) (3 * acc + 2 ^ pos), ih hw' (pos + 1) (2 ^ pos)]
        rw [pow_add]
        ring

private theorem cAux_pos_zero : ∀ (w : List ℕ), Bits w → ∀ (pos : ℕ),
    cAux pos 0 w = 2 ^ pos * c w := by
  intro w
  induction w with
  | nil => intro _ pos; simp [cAux, c]
  | cons b w ih =>
      intro hw pos
      have hb : b = 0 ∨ b = 1 := hw b (by simp)
      have hw' : Bits w := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      rcases hb with rfl | rfl
      · have e1 : cAux pos 0 (0 :: w) = cAux (pos + 1) 0 w := by
          simp [cAux]
        have e2 : c (0 :: w) = cAux 1 0 w := by
          simp [c, cAux]
        rw [e1, ih hw' (pos + 1), e2, ih hw' 1]
        rw [pow_succ, pow_one]
        ring
      · have e1 : cAux pos 0 (1 :: w) = cAux (pos + 1) (2 ^ pos) w := by
          simp [cAux]
        have e2 : c (1 :: w) = cAux 1 1 w := by
          simp [c, cAux]
        rw [e1, cAux_affine w hw' (pos + 1) (2 ^ pos), ih hw' (pos + 1),
          e2, cAux_affine w hw' 1 1, ih hw' 1]
        rw [pow_succ, pow_one]
        ring

private theorem c_prefix110 {z : List ℕ} (hz : Bits z) :
    c ([1, 1, 0] ++ z) = 5 * 3 ^ oddCount z + 8 * c z := by
  have e : c ([1, 1, 0] ++ z) = cAux 3 5 z := rfl
  rw [e, cAux_affine z hz 3 5, cAux_pos_zero z hz 3]
  ring

private theorem c_prefix111 {z : List ℕ} (hz : Bits z) :
    c ([1, 1, 1] ++ z) = 19 * 3 ^ oddCount z + 8 * c z := by
  have e : c ([1, 1, 1] ++ z) = cAux 3 19 z := rfl
  rw [e, cAux_affine z hz 3 19, cAux_pos_zero z hz 3]
  ring

/-- Flip identity (1a): `c (111z) - c (110z) = 14 * 3^(o_w - 2)`. -/
theorem flip_c {z : List ℕ} (hz : Bits z) :
    c ([1, 1, 1] ++ z) = c ([1, 1, 0] ++ z) +
      14 * 3 ^ (oddCount ([1, 1, 0] ++ z) - 2) := by
  rw [c_prefix111 hz, c_prefix110 hz]
  have ho : oddCount ([1, 1, 0] ++ z) = 2 + oddCount z := by
    rw [oddCount_append]
    rfl
  rw [ho]
  simp only [Nat.add_sub_cancel_left]
  ring

/-! ### Residue flip identity -/

private theorem residue110_form {z : List ℕ} {a : ℕ}
    (ha : Residue ([1, 1, 0] ++ z) a) :
    ∃ r, a = 8 * r + 3 ∧ T^[3] a = 9 * r + 4 ∧
      parityWord (T^[3] a) z.length = z := by
  have hlen : ([1, 1, 0] ++ z).length = 3 + z.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hsplit := parityWord_add a 3 z.length
  rw [← hlen, ha.2] at hsplit
  have hpre : parityWord a 3 = [1, 1, 0] := by
    have h := congrArg (List.take 3) hsplit
    simpa [parityWord_length] using h.symm
  have hsuf : parityWord (T^[3] a) z.length = z := by
    have h := congrArg (List.drop 3) hsplit
    simpa [parityWord_length] using h.symm
  -- bits of a: 1, 1, 0
  have hpre' : [a % 2, (T a) % 2, (T (T a)) % 2] = [1, 1, 0] := hpre
  simp only [List.cons.injEq] at hpre'
  obtain ⟨h0, h1, h2, -⟩ := hpre'
  obtain ⟨n, hn⟩ : ∃ n, a = 2 * n + 1 := ⟨a / 2, by omega⟩
  have hTa : T a = 3 * n + 2 := by rw [hn]; exact T_two_mul_add_one n
  have hnodd : n % 2 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have hT2a : T (T a) = 9 * k + 8 := by
    rw [hTa, hk]
    have : 3 * (2 * k + 1) + 2 = 2 * (3 * k + 2) + 1 := by ring
    rw [this, T_two_mul_add_one]
    ring
  have hkeven : k % 2 = 0 := by omega
  obtain ⟨r, hr⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
  refine ⟨r, by omega, ?_, hsuf⟩
  have hT3 : T^[3] a = T (T (T a)) := rfl
  rw [hT3, hT2a, hr]
  have : 9 * (2 * r) + 8 = 2 * (9 * r + 4) := by ring
  rw [this, T_two_mul]

private theorem residue111_form {z : List ℕ} {a : ℕ}
    (ha : Residue ([1, 1, 1] ++ z) a) :
    ∃ r, a = 8 * r + 7 ∧ T^[3] a = 27 * r + 26 ∧
      parityWord (T^[3] a) z.length = z := by
  have hlen : ([1, 1, 1] ++ z).length = 3 + z.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hsplit := parityWord_add a 3 z.length
  rw [← hlen, ha.2] at hsplit
  have hpre : parityWord a 3 = [1, 1, 1] := by
    have h := congrArg (List.take 3) hsplit
    simpa [parityWord_length] using h.symm
  have hsuf : parityWord (T^[3] a) z.length = z := by
    have h := congrArg (List.drop 3) hsplit
    simpa [parityWord_length] using h.symm
  have hpre' : [a % 2, (T a) % 2, (T (T a)) % 2] = [1, 1, 1] := hpre
  simp only [List.cons.injEq] at hpre'
  obtain ⟨h0, h1, h2, -⟩ := hpre'
  obtain ⟨n, hn⟩ : ∃ n, a = 2 * n + 1 := ⟨a / 2, by omega⟩
  have hTa : T a = 3 * n + 2 := by rw [hn]; exact T_two_mul_add_one n
  have hnodd : n % 2 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have hT2a : T (T a) = 9 * k + 8 := by
    rw [hTa, hk]
    have : 3 * (2 * k + 1) + 2 = 2 * (3 * k + 2) + 1 := by ring
    rw [this, T_two_mul_add_one]
    ring
  have hkodd : k % 2 = 1 := by omega
  obtain ⟨r, hr⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
  refine ⟨r, by omega, ?_, hsuf⟩
  have hT3 : T^[3] a = T (T (T a)) := rfl
  rw [hT3, hT2a, hr]
  have : 9 * (2 * r + 1) + 8 = 2 * (9 * r + 8) + 1 := by ring
  rw [this, T_two_mul_add_one]
  ring

/-- Flip identity (1b): `27 * a_wt + 26 = 9 * a_w + 12 (mod 2^s)`. -/
theorem flip_residue {z : List ℕ} {a a_wt : ℕ}
    (ha : Residue ([1, 1, 0] ++ z) a)
    (ha_wt : Residue ([1, 1, 1] ++ z) a_wt) :
    (27 * a_wt + 26) % 2 ^ (3 + z.length) =
      (9 * a + 12) % 2 ^ (3 + z.length) := by
  obtain ⟨r, hr, hTr, hsuf⟩ := residue110_form ha
  obtain ⟨r', hr', hTr', hsuf'⟩ := residue111_form ha_wt
  have hcong : 27 * r' + 26 ≡ 9 * r + 4 [MOD 2 ^ z.length] := by
    have h : parityWord (T^[3] a_wt) z.length =
        parityWord (T^[3] a) z.length := by rw [hsuf', hsuf]
    rw [parityWord_eq_iff_modEq, hTr', hTr] at h
    exact h
  have h8 := hcong.mul_left' 8
  have h9 := h8.add_left 7
  have hmod : 2 ^ (3 + z.length) = 8 * 2 ^ z.length := by
    rw [pow_add]
    norm_num
  rw [hmod]
  have e1 : 27 * a_wt + 26 = 7 + 8 * (27 * r' + 26) := by rw [hr']; ring
  have e2 : 9 * a + 12 = 7 + 8 * (9 * r + 4) := by rw [hr]; ring
  rw [e1, e2]
  exact h9

/-! ### Surviving under the flip -/

private theorem oddCount_take_flip {z : List ℕ} {j : ℕ} :
    oddCount (([1, 1, 1] ++ z).take j) =
      oddCount (([1, 1, 0] ++ z).take j) + (if 3 ≤ j then 1 else 0) := by
  by_cases hj : 3 ≤ j
  · simp only [hj, if_true]
    have e1 : ([1, 1, 1] ++ z).take j = [1, 1, 1] ++ z.take (j - 3) := by
      rw [List.take_append]
      simp [List.take_of_length_le (by simp; omega : ([1, 1, 1] : List ℕ).length ≤ j)]
    have e0 : ([1, 1, 0] ++ z).take j = [1, 1, 0] ++ z.take (j - 3) := by
      rw [List.take_append]
      simp [List.take_of_length_le (by simp; omega : ([1, 1, 0] : List ℕ).length ≤ j)]
    rw [e1, e0, oddCount_append, oddCount_append]
    simp only [oddCount]
    omega
  · simp only [hj, if_false, add_zero]
    have e1 : ([1, 1, 1] ++ z).take j = [1, 1, 1].take j := by
      rw [List.take_append]
      simp [Nat.sub_eq_zero_of_le (by omega : j ≤ 3)]
    have e0 : ([1, 1, 0] ++ z).take j = [1, 1, 0].take j := by
      rw [List.take_append]
      simp [Nat.sub_eq_zero_of_le (by omega : j ≤ 3)]
    rw [e1, e0]
    have hj2 : j ≤ 2 := by omega
    interval_cases j <;> rfl

theorem surviving_flip {z : List ℕ} (h : Surviving ([1, 1, 0] ++ z)) :
    Surviving ([1, 1, 1] ++ z) := by
  intro j hj hj1
  have hlen : ([1, 1, 1] ++ z).length = ([1, 1, 0] ++ z).length := by simp
  have h' := h j (by rwa [hlen] at hj) hj1
  rw [oddCount_take_flip]
  by_cases hj3 : 3 ≤ j
  · simp only [hj3, if_true]
    exact lt_of_lt_of_le h'
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  · simp only [hj3, if_false, add_zero]
    exact h'

/-! ### Identical-merge flip equivalence -/

private theorem identicalMerge_flip_iff {z w' : List ℕ} {a a_wt a' : ℕ}
    (hz : Bits z) (hlen : w'.length = 3 + z.length)
    (ha : Residue ([1, 1, 0] ++ z) a)
    (ha_wt : Residue ([1, 1, 1] ++ z) a_wt)
    (ha' : Residue w' a') (hsw' : Surviving w')
    (hs110 : Surviving ([1, 1, 0] ++ z)) :
    IdenticalMerge 2 12 ([1, 1, 0] ++ z) w' a a' ↔
      IdenticalMerge 3 26 ([1, 1, 1] ++ z) w' a_wt a' := by
  have hlen110 : ([1, 1, 0] ++ z).length = 3 + z.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hlen111 : ([1, 1, 1] ++ z).length = 3 + z.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have ho110 : oddCount ([1, 1, 0] ++ z) = 2 + oddCount z := by
    rw [oddCount_append]; rfl
  have ho111 : oddCount ([1, 1, 1] ++ z) = 3 + oddCount z := by
    rw [oddCount_append]; rfl
  have hc := flip_c hz
  rw [ho110] at hc
  simp only [Nat.add_sub_cancel_left] at hc
  have hres := flip_residue ha ha_wt
  constructor
  · rintro ⟨-, -, -, -, -, ho, hcc, hrr⟩
    refine ⟨by rw [hlen111, hlen], surviving_flip hs110, hsw', ha_wt, ha',
      by omega, ?_, ?_⟩
    · -- c (111z) = c' + 26 * 3^o'
      have hoz : oddCount z = oddCount w' := by omega
      rw [hc, hcc, hoz]
      ring
    · have e : (3 ^ 3 * a_wt + 26) % 2 ^ ([1, 1, 1] ++ z).length =
          (27 * a_wt + 26) % 2 ^ (3 + z.length) := by
        rw [hlen111]; norm_num
      rw [e, hres]
      have e2 : (9 * a + 12) % 2 ^ (3 + z.length) = a' := by
        have := hrr
        rw [hlen110] at this
        norm_num at this
        exact this
      exact e2
  · rintro ⟨-, -, -, -, -, ho, hcc, hrr⟩
    refine ⟨by rw [hlen110, hlen], hs110, hsw', ha, ha',
      by omega, ?_, ?_⟩
    · have hoz : oddCount z = oddCount w' := by omega
      rw [hc, hoz] at hcc
      omega
    · have e : (3 ^ 2 * a + 12) % 2 ^ ([1, 1, 0] ++ z).length =
          (9 * a + 12) % 2 ^ (3 + z.length) := by
        rw [hlen110]; norm_num
      rw [e, ← hres]
      have e2 : (27 * a_wt + 26) % 2 ^ (3 + z.length) = a' := by
        have := hrr
        rw [hlen111] at this
        norm_num at this
        exact this
      exact e2

/-! ### First-merge flip equivalence (the restricted bijection) -/

/-- Flip maps `(2,12)` first-merge pairs with prefix `110`
bijectively to `(3,26)` first-merge pairs with prefix `111` whose
flip-down word is surviving, same `w'`, preserving first-merge
status.  (Residues exist and are unique by `existsUnique_residue`.) -/
theorem flip_firstMerge_iff {z w' : List ℕ} {a a_wt a' : ℕ}
    (hz : Bits z) (hlen : w'.length = 3 + z.length)
    (ha : Residue ([1, 1, 0] ++ z) a)
    (ha_wt : Residue ([1, 1, 1] ++ z) a_wt)
    (ha' : Residue w' a') :
    FirstMerge 2 12 ([1, 1, 0] ++ z) w' a a' ↔
      FirstMerge 3 26 ([1, 1, 1] ++ z) w' a_wt a' ∧
        Surviving ([1, 1, 0] ++ z) := by
  have hlen110 : ([1, 1, 0] ++ z).length = 3 + z.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have hlen111 : ([1, 1, 1] ++ z).length = 3 + z.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  -- prefix equivalence, given the ambient surviving hypotheses
  have hprefix : ∀ (hsw' : Surviving w')
      (hs110 : Surviving ([1, 1, 0] ++ z)) (t : ℕ),
      1 ≤ t → t < 3 + z.length →
      (IdenticalMerge 2 12 (([1, 1, 0] ++ z).take t) (w'.take t)
          (a % 2 ^ t) (a' % 2 ^ t) ↔
        IdenticalMerge 3 26 (([1, 1, 1] ++ z).take t) (w'.take t)
          (a_wt % 2 ^ t) (a' % 2 ^ t)) := by
    intro hsw' hs110 t ht1 htlt
    by_cases ht3 : 3 ≤ t
    · -- apply the core flip equivalence to the suffix z.take (t-3)
      have e110 : ([1, 1, 0] ++ z).take t = [1, 1, 0] ++ z.take (t - 3) := by
        rw [List.take_append]
        simp [List.take_of_length_le (by simp; omega : ([1, 1, 0] : List ℕ).length ≤ t)]
      have e111 : ([1, 1, 1] ++ z).take t = [1, 1, 1] ++ z.take (t - 3) := by
        rw [List.take_append]
        simp [List.take_of_length_le (by simp; omega : ([1, 1, 1] : List ℕ).length ≤ t)]
      rw [e110, e111]
      apply identicalMerge_flip_iff (bits_take hz (t - 3))
      · rw [List.length_take, hlen]
        have h1 : min t (3 + z.length) = t := by omega
        have h2 : (z.take (t - 3)).length = t - 3 := by
          rw [List.length_take]
          omega
        omega
      · have h := residue_take (t := t) ha (w := [1, 1, 0] ++ z) (by rw [hlen110]; omega)
        rwa [e110] at h
      · have h := residue_take (t := t) ha_wt (w := [1, 1, 1] ++ z) (by rw [hlen111]; omega)
        rwa [e111] at h
      · exact residue_take (t := t) ha' (by rw [hlen]; omega)
      · exact surviving_take (t := t) hsw' (by rw [hlen]; omega)
      · have h := surviving_take (t := t) hs110 (by rw [hlen110]; omega)
        rwa [e110] at h
    · -- t = 1 or 2: both prefix merges are impossible
      have ht2 : t ≤ 2 := by omega
      interval_cases t
      · constructor <;> intro h
        · obtain ⟨-, -, -, -, -, ho, -, -⟩ := h
          have e : (([1, 1, 0] ++ z).take 1) = [1] := rfl
          rw [e] at ho
          simp only [oddCount] at ho
          omega
        · obtain ⟨-, -, -, -, -, ho, -, -⟩ := h
          have e : (([1, 1, 1] ++ z).take 1) = [1] := rfl
          rw [e] at ho
          simp only [oddCount] at ho
          omega
      · constructor <;> intro h
        · obtain ⟨-, -, -, -, -, ho, hcc, -⟩ := h
          have e : (([1, 1, 0] ++ z).take 2) = [1, 1] := rfl
          rw [e] at ho hcc
          have ho' : oddCount (w'.take 2) = 0 := by
            simp only [oddCount] at ho
            omega
          rw [ho'] at hcc
          have hc5 : c [1, 1] = 5 := rfl
          simp only [pow_zero] at hcc
          omega
        · obtain ⟨-, -, -, -, -, ho, -, -⟩ := h
          have e : (([1, 1, 1] ++ z).take 2) = [1, 1] := rfl
          rw [e] at ho
          simp only [oddCount] at ho
          omega
  constructor
  · intro h
    obtain ⟨hmerge, hfirst⟩ := h
    have hs110 : Surviving ([1, 1, 0] ++ z) := hmerge.2.1
    have hsw' : Surviving w' := hmerge.2.2.1
    refine ⟨⟨(identicalMerge_flip_iff hz hlen ha ha_wt ha' hsw' hs110).mp
      hmerge, ?_⟩, hs110⟩
    intro t ht1 htlt hpre
    rw [hlen111] at htlt
    exact hfirst t ht1 (by rw [hlen110]; omega)
      ((hprefix hsw' hs110 t ht1 htlt).mpr hpre)
  · rintro ⟨⟨hmerge, hfirst⟩, hs110⟩
    have hsw' : Surviving w' := hmerge.2.2.1
    refine ⟨(identicalMerge_flip_iff hz hlen ha ha_wt ha' hsw' hs110).mpr
      hmerge, ?_⟩
    intro t ht1 htlt hpre
    rw [hlen110] at htlt
    exact hfirst t ht1 (by rw [hlen111]; omega)
      ((hprefix hsw' hs110 t ht1 htlt).mp hpre)

#print axioms flip_c
#print axioms flip_residue
#print axioms flip_firstMerge_iff
#print axioms existsUnique_residue

end CollatzConjecture.ThirdLetterFlip
