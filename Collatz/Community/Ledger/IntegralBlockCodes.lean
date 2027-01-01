import Mathlib

/-!
# Theorem E: integral shift-commuting block codes are shifts or constants

jackrichardson's Theorem E (Principia notes n-edd4408ed6, n-7aaa85025f, n-1689572d93), in an
integer-only form: no `ℤ_[2]`, no continuity.

`T x = x/2` or `(3x+1)/2` on `ℤ`; the parity vector of `x` is `i ↦ par (T^[i] x)`.
A sliding block code with rule `f : (Fin w → Bool) → Bool` sends the parity vector `v` to
`i ↦ f (v (i+0), …, v (i+w-1))`. Hypothesis: the image of the parity vector of every
positive integer is again the parity vector of an integer. Conclusion: `f` is a coordinate
projection (the code is `T^j`), or constantly `false` (the map `≡ 0`), or constantly `true`
(the map `≡ -1`).
-/

namespace CollatzConjecture.Ceiling.IntegralBlockCodes

/-- The shortcut map on `ℤ`. -/
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Parity bit. -/
def par (x : ℤ) : Bool := decide (x % 2 = 1)

lemma par_true {x : ℤ} : par x = true ↔ x % 2 = 1 := by simp [par]

lemma par_false {x : ℤ} : par x = false ↔ x % 2 = 0 := by
  simp [par]

lemma T_even {x : ℤ} (h : x % 2 = 0) : 2 * T x = x := by
  unfold T; rw [if_pos h]; omega

lemma T_odd {x : ℤ} (h : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  unfold T; rw [if_neg (by omega)]; omega

lemma T_two_mul (y : ℤ) : T (2 * y) = y := by
  have := T_even (x := 2 * y) (by omega); omega

lemma iter_two_pow (n : ℕ) (y : ℤ) : T^[n] (2 ^ n * y) = y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm ((2:ℤ)^n) 2, mul_assoc, T_two_mul, ih]

lemma iter_two_pow_le {q n : ℕ} (h : q ≤ n) (y : ℤ) : T^[q] (2 ^ n * y) = 2 ^ (n - q) * y := by
  have : (2:ℤ) ^ n * y = 2 ^ q * (2 ^ (n - q) * y) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  rw [this, iter_two_pow]

lemma par_two_pow_succ (k : ℕ) (y : ℤ) : par (2 ^ (k + 1) * y) = false := by
  rw [par_false, pow_succ, mul_comm ((2:ℤ)^k) 2, mul_assoc, Int.mul_emod_right]

lemma par_iter_two_pow_lt {q n : ℕ} (h : q < n) (y : ℤ) : par (T^[q] (2 ^ n * y)) = false := by
  rw [iter_two_pow_le h.le]
  obtain ⟨k, hk⟩ : ∃ k, n - q = k + 1 := ⟨n - q - 1, by omega⟩
  rw [hk, par_two_pow_succ]

/-! ## Words, `ρ`, and the backward formula -/

/-- Number of ones. -/
def ones : List Bool → ℕ
  | [] => 0
  | b :: u => (if b then 1 else 0) + ones u

/-- `ρ_u = ∑ 3^{k-1-i} 2^{p_i}` over the positions `p_i` of the ones. -/
def rho : List Bool → ℤ
  | [] => 0
  | false :: u => 2 * rho u
  | true :: u => 3 ^ ones u + 2 * rho u

/-- `x` follows the parity word `u` and lands on `y`. -/
def Rel : List Bool → ℤ → ℤ → Prop
  | [], x, y => x = y
  | b :: u, x, y => par x = b ∧ Rel u (T x) y

lemma odd_three_pow (k : ℕ) : (3:ℤ) ^ k % 2 = 1 := by
  have : Odd ((3:ℤ) ^ k) := Odd.pow (by decide)
  rcases this with ⟨r, hr⟩; omega

/-- The backward formula: `Rel u x y ↔ 3^{k(u)} x + ρ_u = 2^{|u|} y`. -/
theorem rel_iff (u : List Bool) : ∀ x y : ℤ,
    Rel u x y ↔ 3 ^ ones u * x + rho u = 2 ^ u.length * y := by
  induction u with
  | nil => intro x y; simp [Rel, ones, rho]
  | cons b u ih =>
    intro x y
    have h3 := odd_three_pow (ones u)
    cases b with
    | false =>
      simp only [Rel, ones, rho, List.length_cons, pow_succ, Bool.false_eq_true, ite_false, zero_add]
      constructor
      · rintro ⟨hp, hr⟩
        have he := T_even (par_false.mp hp)
        have := (ih _ _).mp hr
        linear_combination -(3:ℤ) ^ ones u * he + 2 * this
      · intro h
        have hx : x % 2 = 0 := by
          by_contra hx
          have hx1 : x % 2 = 1 := by omega
          have : (3 ^ ones u * x) % 2 = 1 := by
            rw [Int.mul_emod, h3, hx1]; norm_num
          have h2 : (3 ^ ones u * x) = 2 * (2 ^ u.length * y - rho u) := by linear_combination h
          omega
        refine ⟨par_false.mpr hx, (ih _ _).mpr ?_⟩
        have he := T_even hx
        have : 2 * (3 ^ ones u * T x + rho u) = 2 * (2 ^ u.length * y) := by
          linear_combination h + (3:ℤ) ^ ones u * he
        linarith
    | true =>
      simp only [Rel, ones, rho, ite_true, List.length_cons, pow_succ]
      rw [add_comm 1 (ones u), pow_succ]
      constructor
      · rintro ⟨hp, hr⟩
        have he := T_odd (par_true.mp hp)
        have := (ih _ _).mp hr
        linear_combination -(3:ℤ) ^ ones u * he + 2 * this
      · intro h
        have hx : x % 2 = 1 := by
          by_contra hx
          have hx1 : (3 * x + 1) % 2 = 1 := by omega
          have : (3 ^ ones u * (3 * x + 1)) % 2 = 1 := by
            rw [Int.mul_emod, h3, hx1]; norm_num
          have h2 : (3 ^ ones u * (3 * x + 1)) = 2 * (2 ^ u.length * y - rho u) := by
            linear_combination h
          omega
        refine ⟨par_true.mpr hx, (ih _ _).mpr ?_⟩
        have he := T_odd hx
        have : 2 * (3 ^ ones u * T x + rho u) = 2 * (2 ^ u.length * y) := by
          linear_combination h + (3:ℤ) ^ ones u * he
        linarith

/-- `Rel` from the parities along the way. -/
lemma rel_of_pars (u : List Bool) : ∀ x : ℤ,
    (∀ i < u.length, par (T^[i] x) = u.getD i false) → Rel u x (T^[u.length] x) := by
  induction u with
  | nil => intro x _; simp [Rel]
  | cons b u ih =>
    intro x h
    refine ⟨by simpa using h 0 (by simp), ?_⟩
    rw [List.length_cons, Function.iterate_succ_apply]
    apply ih
    intro i hi
    have := h (i + 1) (by simp; omega)
    simpa [Function.iterate_succ_apply] using this

/-- Parities and endpoint from `Rel`. -/
lemma pars_of_rel (u : List Bool) : ∀ x y : ℤ, Rel u x y →
    (∀ i < u.length, par (T^[i] x) = u.getD i false) ∧ T^[u.length] x = y := by
  induction u with
  | nil => intro x y h; simp [Rel] at h; simp [h]
  | cons b u ih =>
    intro x y h
    obtain ⟨hb, hr⟩ := h
    obtain ⟨h1, h2⟩ := ih _ _ hr
    refine ⟨?_, by simpa [Function.iterate_succ_apply] using h2⟩
    intro i hi
    rcases i with _ | i
    · simpa using hb
    · simpa [Function.iterate_succ_apply] using h1 i (by simp at hi; omega)

/-! ## Terras: congruence mod `2^e` and agreement of the first `e` parities -/

lemma two_dvd_T_sub {x y : ℤ} {e : ℕ} (hpar : x % 2 = y % 2)
    (h : (2:ℤ) ^ (e + 1) ∣ y - x) : (2:ℤ) ^ e ∣ T y - T x := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · have h1 := T_even hx; have h2 := T_even (x := y) (by omega)
    have : (2:ℤ) ^ (e + 1) ∣ 2 * (T y - T x) := by
      have : 2 * (T y - T x) = y - x := by linarith
      rw [this]; exact h
    rw [pow_succ, mul_comm] at this
    exact (mul_dvd_mul_iff_left (by norm_num)).mp this
  · have h1 := T_odd hx; have h2 := T_odd (x := y) (by omega)
    have : (2:ℤ) ^ (e + 1) ∣ 2 * (T y - T x) := by
      have : 2 * (T y - T x) = 3 * (y - x) := by linarith
      rw [this]; exact Dvd.dvd.mul_left h 3
    rw [pow_succ, mul_comm] at this
    exact (mul_dvd_mul_iff_left (by norm_num)).mp this

/-- Congruent mod `2^e` ⇒ the first `e` parities agree. -/
theorem pars_eq_of_dvd (e : ℕ) : ∀ x y : ℤ, (2:ℤ) ^ e ∣ y - x →
    ∀ i < e, par (T^[i] x) = par (T^[i] y) := by
  induction e with
  | zero => intro x y _ i hi; omega
  | succ e ih =>
    intro x y h i hi
    have hpar : x % 2 = y % 2 := by
      have : (2:ℤ) ∣ y - x := (Dvd.intro_left _ rfl : (2:ℤ) ∣ 2 ^ e * 2).trans (by
        rw [← pow_succ]; exact h)
      omega
    rcases i with _ | i
    · simp [par, hpar]
      rfl
    · simp only [Function.iterate_succ_apply]
      exact ih _ _ (two_dvd_T_sub hpar h) i (by omega)

/-- The parity word of length `e`. -/
def pword (x : ℤ) (e : ℕ) : List Bool := List.ofFn (fun i : Fin e => par (T^[i] x))

lemma pword_length (x : ℤ) (e : ℕ) : (pword x e).length = e := by simp [pword]

lemma pword_getD (x : ℤ) (e : ℕ) {i : ℕ} (hi : i < e) :
    (pword x e).getD i false = par (T^[i] x) := by
  simp [pword, List.getD_eq_getElem?_getD, hi]

lemma rel_pword (x : ℤ) (e : ℕ) : Rel (pword x e) x (T^[e] x) := by
  have := rel_of_pars (pword x e) x (by
    intro i hi; rw [pword_length] at hi; rw [pword_getD x e hi])
  rwa [pword_length] at this

/-- Agreement of the first `e` parities ⇒ congruence mod `2^e`. -/
theorem dvd_of_pars_eq (e : ℕ) (x y : ℤ) (h : ∀ i < e, par (T^[i] x) = par (T^[i] y)) :
    (2:ℤ) ^ e ∣ y - x := by
  have hw : pword x e = pword y e := by
    simp only [pword]; congr 1; funext i; exact h i i.2
  have h1 := (rel_iff _ _ _).mp (rel_pword x e)
  have h2 := (rel_iff _ _ _).mp (rel_pword y e)
  rw [hw, pword_length] at h1
  rw [pword_length] at h2
  have hc : IsCoprime ((2:ℤ) ^ e) (3 ^ ones (pword y e)) :=
    IsCoprime.pow (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
  apply hc.dvd_of_dvd_mul_left
  exact ⟨T^[e] y - T^[e] x, by linear_combination h2 - h1⟩

/-- The parity vector is injective on `ℤ`. -/
theorem eq_of_pars_eq {x y : ℤ} (h : ∀ i, par (T^[i] x) = par (T^[i] y)) : x = y := by
  have hd : ∀ e : ℕ, (2:ℤ) ^ e ∣ y - x := fun e => dvd_of_pars_eq e x y (fun i _ => h i)
  obtain ⟨e, he⟩ : ∃ e : ℕ, (y - x).natAbs < 2 ^ e := ⟨_, Nat.lt_two_pow_self⟩
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hd e) (by
    rw [Int.natAbs_pow]; simpa using he)
  omega

/-! ## `2` is a primitive root mod every `3^K` (elementary lifting) -/

lemma four_pow (K : ℕ) : ∃ s : ℤ, (2:ℤ) ^ (2 * 3 ^ K) = 1 + 3 ^ (K + 1) * (1 + 3 * s) := by
  induction K with
  | zero => exact ⟨0, by norm_num⟩
  | succ K ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s + 3 ^ K * (1 + 3 * s) ^ 2 + 3 ^ (2 * K) * (1 + 3 * s) ^ 3, ?_⟩
    have : (2:ℤ) ^ (2 * 3 ^ (K + 1)) = ((2:ℤ) ^ (2 * 3 ^ K)) ^ 3 := by
      rw [← pow_mul]; ring_nf
    rw [this, hs]; ring

lemma not_three_dvd_two_pow (j : ℕ) : ¬ (3:ℤ) ∣ 2 ^ j := by
  intro h
  have := Int.prime_three.dvd_of_dvd_pow h
  omega

/-- For `a, b` prime to `3`, some `2^j a ≡ b (mod 3^K)`. -/
theorem two_pow_hit (K : ℕ) : ∀ a b : ℤ, ¬ (3:ℤ) ∣ a → ¬ (3:ℤ) ∣ b →
    ∃ j : ℕ, (3:ℤ) ^ K ∣ 2 ^ j * a - b := by
  induction K with
  | zero => intro a b _ _; exact ⟨0, by simp⟩
  | succ K ih =>
    intro a b ha hb
    rcases K with _ | K0
    · by_cases h : (3:ℤ) ∣ a - b
      · exact ⟨0, by simpa using h⟩
      · refine ⟨1, ?_⟩
        simp only [zero_add, pow_one]
        have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
        have h2 : b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    · obtain ⟨j, r, hr⟩ := ih a b ha hb
      obtain ⟨s, hs⟩ := four_pow K0
      set X : ℤ := 3 ^ (K0 + 1) with hX
      set α : ℤ := 1 + 3 * s with hα
      set g : ℤ := 2 ^ j * a * α with hg
      have hg3 : ¬ (3:ℤ) ∣ g := by
        intro h
        rcases Int.prime_three.dvd_or_dvd h with h | h
        · rcases Int.prime_three.dvd_or_dvd h with h | h
          · exact not_three_dvd_two_pow j h
          · exact ha h
        · omega
      have hA : (2:ℤ) ^ (2 * 3 ^ K0) = 1 + X * α := hs
      have hX3 : (3:ℤ) ^ (K0 + 1 + 1) = X * 3 := by rw [hX, pow_succ]
      rw [hX3]
      have hr' : 2 ^ j * a - b = X * r := hr
      have : (3:ℤ) ∣ r ∨ (3:ℤ) ∣ r + g ∨ (3:ℤ) ∣ r + 2 * g := by
        have h1 : g % 3 = 1 ∨ g % 3 = 2 := by omega
        have h2 : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega
      rcases this with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨j, q, by rw [hr', hq]; ring⟩
      · refine ⟨j + 2 * 3 ^ K0, q, ?_⟩
        rw [pow_add, hA]
        linear_combination hr' + X * hq
      · refine ⟨j + 2 * 3 ^ K0 * 2, q + 3 ^ K0 * (2 ^ j * a * α ^ 2), ?_⟩
        rw [pow_add, pow_mul, hA]
        have hX' : X = 3 * 3 ^ K0 := by rw [hX, pow_succ, mul_comm]
        rw [hX'] at hr' ⊢
        linear_combination hr' + 3 * 3 ^ K0 * hq

/-- A residue class mod `M` meets `[N, ∞)`. -/
lemma exists_large_dvd {M B : ℤ} (hM : 0 < M) (hc : IsCoprime B M) (A N : ℤ) :
    ∃ t ≥ N, M ∣ A + B * t := by
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨-A * u + M * (|N| + |A * u|), ?_, ?_⟩
  · have h1 : |N| + |A * u| ≤ M * (|N| + |A * u|) := by
      nlinarith [abs_nonneg N, abs_nonneg (A * u)]
    have := le_abs_self N; have := le_abs_self (A * u)
    nlinarith
  · exact ⟨A * v + B * (|N| + |A * u|), by linear_combination (-A) * huv⟩

/-! ## Integers with a prescribed parity prefix -/

lemma coprime_two_three (a b : ℕ) : IsCoprime ((2:ℤ) ^ a) ((3:ℤ) ^ b) :=
  IsCoprime.pow (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)

lemma exists_with_word (u : List Bool) :
    ∃ z : ℤ, ∀ i < u.length, par (T^[i] z) = u.getD i false := by
  obtain ⟨t, -, k, hk⟩ := exists_large_dvd (M := 3 ^ ones u) (B := 2 ^ u.length)
    (by positivity) (coprime_two_three _ _) (-rho u) 0
  refine ⟨k, (pars_of_rel u k t ((rel_iff u k t).mpr (by linear_combination -hk))).1⟩

/-- The window of length `w` of the parity vector of `y`. -/
def win (w : ℕ) (y : ℤ) : Fin w → Bool := fun t => par (T^[t] y)

lemma win_iter (w : ℕ) (i : ℕ) (n : ℤ) (t : Fin w) :
    win w (T^[i] n) t = par (T^[t + i] n) := by
  simp [win, Function.iterate_add_apply]

/-- Every window occurs in the parity vector of some positive `z` with `3 ∤ z`. -/
lemma exists_window (w : ℕ) (u : Fin w → Bool) :
    ∃ z : ℤ, 0 < z ∧ ¬ (3:ℤ) ∣ z ∧ win w z = u := by
  obtain ⟨z0, hz0⟩ := exists_with_word (List.ofFn u)
  obtain ⟨s, hs, hd⟩ := exists_large_dvd (M := 3) (B := 2 ^ w) (by norm_num)
    (by simpa using coprime_two_three w 1) (z0 - 1) (|z0| + 1)
  have h2 : (1:ℤ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
  refine ⟨z0 + 2 ^ w * s, ?_, ?_, ?_⟩
  · have := neg_abs_le z0
    nlinarith [abs_nonneg z0]
  · intro h; omega
  · funext t
    rw [win, ← pars_eq_of_dvd w z0 _ ⟨s, by ring⟩ t t.2]
    have := hz0 t (by simp)
    simpa [List.getD_eq_getElem?_getD] using this

/-! ## Step 1 (Lemma P1): `f(0^w) = 1` forces `f ≡ 1` -/

lemma ones_replicate (a : ℕ) : ones (List.replicate a true) = a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ, ones, ih]; omega

lemma rho_replicate (a : ℕ) : rho (List.replicate a true) = 3 ^ a - 2 ^ a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [List.replicate_succ, rho, ones_replicate, ih]; ring

lemma T_neg_one : T (-1) = -1 := by decide

lemma eq_zero_of_three_pow_dvd {x : ℤ} (h : ∀ a : ℕ, 0 < a → (3:ℤ) ^ a ∣ x) : x = 0 := by
  have hlt : x.natAbs < 3 ^ (x.natAbs + 1) :=
    (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by norm_num) _))
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h (x.natAbs + 1) (Nat.succ_pos _)) (by
    rw [Int.natAbs_pow]; simpa using hlt)

lemma rho_eq_zero (u : List Bool) (h : ones u = 0) : rho u = 0 := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b
    · simp only [ones, Bool.false_eq_true, ite_false, zero_add] at h; simp [rho, ih h]
    · simp [ones] at h

lemma rho_not_dvd (u : List Bool) (h : 0 < ones u) : ¬ (3:ℤ) ∣ rho u := by
  induction u with
  | nil => simp [ones] at h
  | cons b u ih =>
    cases b
    · simp only [ones, Bool.false_eq_true, ite_false, zero_add] at h
      have := ih h; simp only [rho]; omega
    · simp only [rho]
      rcases Nat.eq_zero_or_pos (ones u) with h0 | h0
      · rw [h0, rho_eq_zero u h0]; decide
      · have := ih h0
        obtain ⟨k, hk⟩ : ∃ k, ones u = k + 1 := ⟨ones u - 1, by omega⟩
        rw [hk, pow_succ]; omega

/-- The output word of the code on `x 0^∞`, restricted to the first `|x|` positions. -/
def outWord {v : ℕ} (f : (Fin (v + 1) → Bool) → Bool) : List Bool → List Bool
  | [] => []
  | c :: b => f (fun t => (c :: b).getD t false) :: outWord f b

lemma outWord_length {v : ℕ} (f : (Fin (v + 1) → Bool) → Bool) (x : List Bool) :
    (outWord f x).length = x.length := by
  induction x with
  | nil => rfl
  | cons c b ih => simp [outWord, ih]

lemma outWord_getD {v : ℕ} (f : (Fin (v + 1) → Bool) → Bool) (x : List Bool) :
    ∀ i < x.length, (outWord f x).getD i false = f (fun t => x.getD (i + t) false) := by
  induction x with
  | nil => intro i hi; simp at hi
  | cons c b ih =>
    intro i hi
    rcases i with _ | i
    · simp [outWord]
    · simp only [outWord, List.getD_cons_succ]
      rw [ih i (by simp at hi; omega)]
      congr 1; funext t
      rw [Nat.add_right_comm, List.getD_cons_succ]

lemma ones_append (a b : List Bool) : ones (a ++ b) = ones a + ones b := by
  induction a with
  | nil => simp [ones]
  | cons c a ih => simp only [List.cons_append, ones, ih]; omega

lemma ones_pos_of_mem {u : List Bool} (h : true ∈ u) : 0 < ones u := by
  induction u with
  | nil => simp at h
  | cons c u ih =>
    rcases List.mem_cons.mp h with h | h
    · subst h; simp [ones]
    · have := ih h; simp only [ones]; omega

lemma ones_outWord_append {v : ℕ} (f : (Fin (v + 1) → Bool) → Bool) (a b : List Bool) :
    ones (outWord f b) ≤ ones (outWord f (a ++ b)) := by
  induction a with
  | nil => simp
  | cons c a ih => simp only [List.cons_append, outWord, ones]; omega

lemma getD_ofFn_append {v : ℕ} (y : Fin (v + 1) → Bool) (b : List Bool) (t : Fin (v + 1)) :
    (List.ofFn y ++ b).getD t false = y t := by
  have ht : (t:ℕ) ≤ v := Nat.lt_succ_iff.mp t.2
  rw [List.getD_append _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, -List.ofFn_succ, ht]

lemma ones_outWord_ofFn_append {v : ℕ} (f : (Fin (v + 1) → Bool) → Bool)
    (y : Fin (v + 1) → Bool) (hy : f y = true) (b : List Bool) :
    ones (outWord f b) + 1 ≤ ones (outWord f (List.ofFn y ++ b)) := by
  obtain ⟨c, a, ha⟩ : ∃ c a, List.ofFn y = c :: a := ⟨y 0, List.ofFn fun i => y i.succ, List.ofFn_succ⟩
  have : outWord f (List.ofFn y ++ b) = f y :: outWord f (a ++ b) := by
    have e : (fun t : Fin (v + 1) => (c :: (a ++ b)).getD t false) = y := by
      funext t; rw [← List.cons_append, ← ha, getD_ofFn_append]
    rw [ha, List.cons_append, outWord, e]
  rw [this]
  have := ones_outWord_append f a b
  simp only [ones, hy, ite_true]; omega

/-- `y^a`. -/
def rep {v : ℕ} (y : Fin (v + 1) → Bool) : ℕ → List Bool
  | 0 => []
  | a + 1 => List.ofFn y ++ rep y a

section Code

variable {v : ℕ} (f : (Fin (v + 1) → Bool) → Bool) (φ : ℤ → ℤ)

/-- `φ` is the map induced on positive integers by the block code `f`. -/
def Induces : Prop := ∀ n : ℤ, 0 < n → ∀ i : ℕ, f (win (v + 1) (T^[i] n)) = par (T^[i] (φ n))

variable {f φ}

lemma win_zeros {y : ℤ} {i a : ℕ} (h : i + v < a) :
    win (v + 1) (T^[i] (2 ^ a * y)) = fun _ => false := by
  funext t
  rw [win_iter]
  exact par_iter_two_pow_lt (by omega) y

/-- **Lemma P1.** -/
theorem step1 (hφ : Induces f φ) (h0 : f (fun _ => false) = true) (u : Fin (v + 1) → Bool) :
    f u = true := by
  obtain ⟨z, hz, -, hzu⟩ := exists_window (v + 1) u
  have hpos : 0 < (2:ℤ) ^ v * z := by positivity
  have key : ∀ a : ℕ, 0 < a → (3:ℤ) ^ a ∣ φ (2 ^ v * z) + 1 := by
    intro a ha
    have hn : 0 < (2:ℤ) ^ (v + a) * z := by positivity
    set g := φ (2 ^ (v + a) * z)
    have hp : ∀ i < a, par (T^[i] g) = true := by
      intro i hi
      rw [← hφ _ hn i, win_zeros (by omega), h0]
    have htail : T^[a] g = φ (2 ^ v * z) := by
      apply eq_of_pars_eq
      intro q
      rw [← Function.iterate_add_apply, ← hφ _ hn, ← hφ _ hpos, Function.iterate_add_apply,
        iter_two_pow_le (by omega), Nat.add_sub_cancel]
    have hr := rel_of_pars (List.replicate a true) g (by
      intro i hi
      simp only [List.length_replicate] at hi
      rw [hp i hi]; simp [List.getD_eq_getElem?_getD, hi])
    rw [rel_iff, ones_replicate, rho_replicate, List.length_replicate, htail] at hr
    have : (3:ℤ) ^ a ∣ 2 ^ a * (φ (2 ^ v * z) + 1) := ⟨g + 1, by linear_combination -hr⟩
    exact (coprime_two_three a a).symm.dvd_of_dvd_mul_left this
  have hm : φ (2 ^ v * z) = -1 := by
    have := eq_zero_of_three_pow_dvd key; omega
  have := hφ _ hpos v
  rw [iter_two_pow, hzu, hm, Function.iterate_fixed T_neg_one] at this
  rw [this]; decide

/-- **Lemma C** (the key step of Theorem E), in the weak form `mod 3^{min(K,K')}` that the
proof needs. Here `ψ(z) = φ(2^v z)`. -/
theorem lemmaC (hφ : Induces f φ) (h0 : f (fun _ => false) = false) (x : List Bool)
    {z : ℤ} (hz : 0 < z) (hz3 : ¬ (3:ℤ) ∣ z) :
    (3:ℤ) ^ (min (ones x) (ones (outWord f x))) ∣
      φ (2 ^ v * z) * rho x - 2 ^ v * z * rho (outWord f x) := by
  rcases Nat.eq_zero_or_pos (ones x) with hK | hK
  · simp [hK]
  set L := x.length
  set K := ones x
  set N := v + (rho x).natAbs
  have h3a : ¬ (3:ℤ) ∣ 2 ^ N * 2 ^ L * z := by
    intro h
    rcases Int.prime_three.dvd_or_dvd h with h | h
    · rcases Int.prime_three.dvd_or_dvd h with h | h
      · exact not_three_dvd_two_pow _ h
      · exact not_three_dvd_two_pow _ h
    · exact hz3 h
  obtain ⟨j0, hj0⟩ := two_pow_hit K _ _ h3a (rho_not_dvd x hK)
  set j := j0 + N
  have hpow : (2:ℤ) ^ j0 * (2 ^ N * 2 ^ L * z) = 2 ^ L * (2 ^ j * z) := by
    simp only [j, pow_add]; ring
  rw [hpow] at hj0
  obtain ⟨n, hn⟩ := hj0
  have hvj : v ≤ j := by omega
  -- positivity of `n`
  have hNlt : ((rho x).natAbs : ℤ) < 2 ^ j := by
    have h1 : (rho x).natAbs < 2 ^ (rho x).natAbs := Nat.lt_two_pow_self
    have h2 : 2 ^ (rho x).natAbs ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1.trans_le h2
  have hnpos : 0 < n := by
    have h1 : (2:ℤ) ^ j ≤ 2 ^ L * (2 ^ j * z) := by
      have hL : (1:ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
      have p2 : (0:ℤ) < 2 ^ j := by positivity
      have a := le_mul_of_one_le_right p2.le (show (1:ℤ) ≤ z from hz)
      have b := le_mul_of_one_le_left (by positivity : (0:ℤ) ≤ 2 ^ j * z) hL
      linarith
    have h2 : rho x ≤ ((rho x).natAbs : ℤ) := Int.le_natAbs
    have h3 : 0 < (3:ℤ) ^ K * n := by rw [← hn]; linarith
    exact pos_of_mul_pos_right h3 (by positivity)
  have hrel : Rel x n (2 ^ j * z) := (rel_iff x n _).mpr (by linear_combination -hn)
  obtain ⟨hx, hT⟩ := pars_of_rel x n _ hrel
  have claim1 : ∀ p < L + j, par (T^[p] n) = x.getD p false := by
    intro p hp
    by_cases hpL : p < L
    · exact hx p hpL
    · rw [List.getD_eq_default _ _ (by omega)]
      have : T^[p] n = T^[p - L] (T^[L] n) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [this, hT]
      exact par_iter_two_pow_lt (by omega) z
  have hm := hφ n hnpos
  set m := φ n
  have claim2 : ∀ i < (outWord f x).length,
      par (T^[i] m) = (outWord f x).getD i false := by
    intro i hi
    rw [outWord_length] at hi
    rw [← hm, outWord_getD f x i hi]
    congr 1; funext t
    rw [win_iter, claim1 _ (by omega), Nat.add_comm]
  have hrel' := rel_of_pars _ m claim2
  rw [outWord_length] at hrel'
  have hpos : 0 < (2:ℤ) ^ v * z := by positivity
  have claim3 : T^[L] m = 2 ^ (j - v) * φ (2 ^ v * z) := by
    apply eq_of_pars_eq
    intro q
    rw [← Function.iterate_add_apply, ← hm, Function.iterate_add_apply, hT]
    by_cases hq : q < j - v
    · rw [par_iter_two_pow_lt hq, win_zeros (by omega), h0]
    · obtain ⟨r, rfl⟩ : ∃ r, q = r + (j - v) := ⟨q - (j - v), by omega⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply, iter_two_pow,
        iter_two_pow_le (by omega), show j - (j - v) = v by omega, hφ _ hpos]
  rw [claim3, rel_iff, outWord_length] at hrel'
  have hsplit : (2:ℤ) ^ j = 2 ^ (j - v) * 2 ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hvj]
  have e : φ (2 ^ v * z) * rho x - 2 ^ v * z * rho (outWord f x) =
      3 ^ ones (outWord f x) * (2 ^ v * z * m) - 3 ^ K * (n * φ (2 ^ v * z)) := by
    rw [hsplit] at hn
    linear_combination (-φ (2 ^ v * z)) * hn - 2 ^ v * z * hrel'
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow 3 (min_le_right _ _)) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow 3 (min_le_left _ _)) _)

/-- **Step 4.** `ψ(z) = φ(2^v z)` is multiplication by `c = φ(2^v)` on `{z > 0, 3 ∤ z}`. -/
theorem step4 (hφ : Induces f φ) (h0 : f (fun _ => false) = false) {y : Fin (v + 1) → Bool}
    (hy : f y = true) (hy1 : ∃ t, y t = true) {z : ℤ} (hz : 0 < z) (hz3 : ¬ (3:ℤ) ∣ z) :
    φ (2 ^ v * z) = φ (2 ^ v) * z := by
  have hmem : true ∈ List.ofFn y := by
    obtain ⟨t, ht⟩ := hy1; rw [List.mem_ofFn']; exact ⟨t, ht⟩
  have hK : ∀ a, a ≤ ones (rep y a) := by
    intro a; induction a with
    | zero => simp
    | succ a ih => simp only [rep, ones_append]; have := ones_pos_of_mem hmem; omega
  have hK' : ∀ a, a ≤ ones (outWord f (rep y a)) := by
    intro a; induction a with
    | zero => simp
    | succ a ih => simp only [rep]; have := ones_outWord_ofFn_append f y hy (rep y a); omega
  have key : ∀ a : ℕ, 0 < a → (3:ℤ) ^ a ∣ φ (2 ^ v * z) - φ (2 ^ v) * z := by
    intro a ha
    have hρ : ¬ (3:ℤ) ∣ rho (rep y a) := rho_not_dvd _ (by have := hK a; omega)
    have hc : IsCoprime ((3:ℤ) ^ a) (rho (rep y a)) :=
      ((Irreducible.coprime_iff_not_dvd Int.prime_three.irreducible).mpr hρ).pow_left
    have hm : a ≤ min (ones (rep y a)) (ones (outWord f (rep y a))) := le_min (hK a) (hK' a)
    have d1 := (pow_dvd_pow 3 hm).trans (lemmaC hφ h0 (rep y a) hz hz3)
    have d2 := (pow_dvd_pow 3 hm).trans
      (lemmaC hφ h0 (rep y a) (z := 1) one_pos (by norm_num))
    rw [mul_one] at d2
    have : (3:ℤ) ^ a ∣ rho (rep y a) * (φ (2 ^ v * z) - φ (2 ^ v) * z) := by
      have := dvd_sub d1 (Dvd.dvd.mul_left d2 z)
      convert this using 1; ring
    exact hc.dvd_of_dvd_mul_left this
  have := eq_zero_of_three_pow_dvd key
  linarith

lemma T_pos {z : ℤ} (hz : 0 < z) (hz3 : ¬ (3:ℤ) ∣ z) : 0 < T z ∧ ¬ (3:ℤ) ∣ T z := by
  rcases Int.emod_two_eq_zero_or_one z with h | h
  · have := T_even h; constructor <;> omega
  · have := T_odd h; constructor <;> omega

lemma T_zero : T 0 = 0 := by decide

/-- `T^n` of `2^i y` for `i ≤ n`. -/
lemma iter_two_pow_ge {i n : ℕ} (h : i ≤ n) (y : ℤ) : T^[n] (2 ^ i * y) = T^[n - i] y := by
  rw [show n = (n - i) + i by omega, Function.iterate_add_apply, iter_two_pow,
    Nat.add_sub_cancel]

/-- The commutation identity `T^w (c z) = T^{w-1} (c T z)` on `{z > 0, 3 ∤ z}`. -/
lemma comm_identity (hφ : Induces f φ) (c : ℤ)
    (hlin : ∀ z : ℤ, 0 < z → ¬ (3:ℤ) ∣ z → φ (2 ^ v * z) = c * z)
    {z : ℤ} (hz : 0 < z) (hz3 : ¬ (3:ℤ) ∣ z) :
    T^[v + 1] (c * z) = T^[v] (c * T z) := by
  obtain ⟨hTz, hTz3⟩ := T_pos hz hz3
  apply eq_of_pars_eq
  intro q
  rw [← hlin _ hz hz3, ← hlin _ hTz hTz3, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply, ← hφ _ (by positivity), ← hφ _ (by positivity)]
  congr 2
  rw [Function.iterate_add_apply, iter_two_pow_ge (by omega), Function.iterate_add_apply,
    iter_two_pow, show v + 1 - v = 1 by omega, Function.iterate_one]

lemma coprime_odd_two_pow {B : ℤ} (hB : B % 2 = 1) (e : ℕ) : IsCoprime B (2 ^ e) := by
  apply IsCoprime.pow_right
  exact ⟨1, -(B / 2), by omega⟩

/-- **Step 5.** If `ψ(z) = c z` with `c ≠ 0`, then `c = 2^i` with `i ≤ v`. -/
theorem step5 (hφ : Induces f φ) (c : ℤ) (hc : c ≠ 0)
    (hlin : ∀ z : ℤ, 0 < z → ¬ (3:ℤ) ∣ z → φ (2 ^ v * z) = c * z) :
    ∃ i ≤ v, c = 2 ^ i := by
  have hid := fun z hz hz3 => comm_identity hφ c hlin (z := z) hz hz3
  -- `c = ± 2^i c'` with `c'` odd
  obtain ⟨i, c', hodd, hc'⟩ : ∃ (i : ℕ) (c' : ℤ), c' % 2 = 1 ∧ c = 2 ^ i * c' := by
    obtain ⟨k, m, hm, hk⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hc)
    obtain ⟨r, rfl⟩ := hm
    rcases Int.natAbs_eq c with h | h
    · exact ⟨k, (2 * r + 1 : ℕ), by push_cast; omega, by rw [h, hk]; push_cast; ring⟩
    · exact ⟨k, -((2 * r + 1 : ℕ) : ℤ), by push_cast; omega, by rw [h, hk]; push_cast; ring⟩
  subst hc'
  by_cases hiv : v + 1 ≤ i
  · exfalso
    have h1 := hid 1 one_pos (by norm_num)
    have hT1 : T 1 = 2 := by decide
    rw [hT1, mul_one, mul_assoc, mul_comm c' 2, ← mul_assoc, ← pow_succ,
      iter_two_pow_le hiv, iter_two_pow_le (by omega)] at h1
    have e : (2:ℤ) ^ (i + 1 - v) = 2 ^ (i - (v + 1)) * 4 := by
      rw [show i + 1 - v = (i - (v + 1)) + 2 by omega, pow_add]; norm_num
    rw [e] at h1
    have : (2:ℤ) ^ (i - (v + 1)) * c' * 3 = 0 := by linear_combination -h1
    have h2 : (2:ℤ) ^ (i - (v + 1)) ≠ 0 := by positivity
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h2 h
      · omega
    · norm_num at h
  replace hiv : i < v + 1 := by omega
  refine ⟨i, by omega, ?_⟩
  set e := v - i
  -- For odd `z > 0`, `3 ∤ z`: `T^e (T (c' z)) = T^e (c' T z)`.
  have hz_id : ∀ z : ℤ, 0 < z → z % 2 = 1 → ¬ (3:ℤ) ∣ z → T^[e] (T (c' * z)) = T^[e] (c' * T z) := by
    intro z hz hz2 hz3
    have := hid z hz hz3
    rw [mul_assoc, iter_two_pow_ge (by omega), mul_assoc, iter_two_pow_ge (by omega),
      show v + 1 - i = e + 1 by omega, Function.iterate_succ_apply] at this
    exact this
  -- choose `z = 1 + 6 s` with `2^e ∣ T (c' z)`
  have hB : (9 * c') % 2 = 1 := by omega
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℤ, 2 * A0 = 3 * c' + 1 := ⟨(3 * c' + 1) / 2, by omega⟩
  obtain ⟨s, hs, q, hq⟩ := exists_large_dvd (M := 2 ^ e) (B := 9 * c') (by positivity)
    (coprime_odd_two_pow hB e) A0 0
  -- the two points
  have hTcz : ∀ t : ℤ, 0 ≤ t → T (c' * (1 + 6 * t)) = A0 + 9 * c' * t := by
    intro t ht
    have hodd' : (c' * (1 + 6 * t)) % 2 = 1 := by
      have : c' * (1 + 6 * t) = c' + 2 * (3 * c' * t) := by ring
      rw [this]; omega
    have := T_odd hodd'
    linarith
  have hcTz : ∀ t : ℤ, 0 ≤ t → c' * T (1 + 6 * t) = A0 + 9 * c' * t + (c' - 1) / 2 := by
    intro t ht
    have hT := T_odd (x := 1 + 6 * t) (by omega)
    have hd : 2 * ((c' - 1) / 2) = c' - 1 := by omega
    have h2 : 2 * (c' * T (1 + 6 * t)) = 2 * (A0 + 9 * c' * t + (c' - 1) / 2) := by
      linear_combination c' * hT - hA0 - hd
    linarith
  set d := (c' - 1) / 2 with hd_def
  have hd : 2 * d = c' - 1 := by omega
  have e1 := hz_id (1 + 6 * s) (by omega) (by omega) (by omega)
  have e2 := hz_id (1 + 6 * (s + 2 ^ e)) (by positivity) (by omega) (by omega)
  rw [hTcz _ hs, hcTz _ hs, hq, iter_two_pow] at e1
  rw [hTcz _ (by positivity), hcTz _ (by positivity),
    show A0 + 9 * c' * (s + 2 ^ e) = 2 ^ e * (q + 9 * c') by linear_combination hq,
    iter_two_pow] at e2
  set a1 := 2 ^ e * q + d
  set a2 := 2 ^ e * (q + 9 * c') + d
  have hw : pword a2 e = pword a1 e := by
    simp only [pword]; congr 1; funext t
    exact (pars_eq_of_dvd e a1 a2 ⟨9 * c', by simp only [a1, a2]; ring⟩ t t.2).symm
  have r1 := (rel_iff _ _ _).mp (rel_pword a1 e)
  have r2 := (rel_iff _ _ _).mp (rel_pword a2 e)
  rw [hw] at r2
  rw [pword_length, ← e1] at r1
  rw [pword_length, ← e2] at r2
  set k := ones (pword a1 e)
  have hk : (3:ℤ) ^ k = 1 := by
    have h1 : ((3:ℤ) ^ k - 1) * (2 ^ e * (9 * c')) = 0 := by
      simp only [a1, a2] at r1 r2; linear_combination r2 - r1
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exfalso
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (by positivity)
      · omega
  have hk0 : k = 0 := by
    rcases k with _ | k
    · rfl
    · exfalso
      have : (1:ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ] at hk; linarith
  rw [hk0, pow_zero, one_mul, rho_eq_zero _ hk0] at r1
  have : d = 0 := by simp only [a1] at r1; linarith
  have : c' = 1 := by omega
  rw [this, mul_one]

end Code

/-! ## Theorem E -/

/-- **Theorem E** (jackrichardson, n-edd4408ed6), integer form. A sliding block code with rule
`f` of window `w` on parity vectors, which sends the parity vector of every positive integer to
the parity vector of an integer, is a coordinate projection (the induced map is `T^j`, `j < w`),
or constantly `0` (the map `≡ 0`), or constantly `1` (the map `≡ -1`). -/
theorem theoremE {w : ℕ} (f : (Fin w → Bool) → Bool)
    (H : ∀ n : ℤ, 0 < n → ∃ m : ℤ, ∀ i : ℕ, f (fun t => par (T^[i + t] n)) = par (T^[i] m)) :
    (∃ j : Fin w, ∀ u, f u = u j) ∨ (∀ u, f u = false) ∨ (∀ u, f u = true) := by
  rcases w with _ | v
  · have hc : ∀ u : Fin 0 → Bool, f u = f (fun _ => false) := fun u => by
      congr 1; funext t; exact t.elim0
    cases h : f (fun _ => false)
    · right; left; intro u; rw [hc, h]
    · right; right; intro u; rw [hc, h]
  choose! φ hφ using H
  have hI : Induces f φ := by
    intro n hn i
    rw [← hφ n hn i]; congr 1; funext t; rw [win_iter, Nat.add_comm]
  by_cases h1 : f (fun _ => false) = true
  · exact Or.inr (Or.inr (step1 hI h1))
  have h0 : f (fun _ => false) = false := by simpa using h1
  by_cases hall : ∀ u, f u = false
  · exact Or.inr (Or.inl hall)
  simp only [not_forall] at hall
  obtain ⟨y, hy⟩ := hall
  have hy' : f y = true := by simpa using hy
  have hy1 : ∃ t, y t = true := by
    by_contra hcon
    have : y = fun _ => false := by
      funext t; by_contra h; exact hcon ⟨t, by simpa using h⟩
    rw [this, h0] at hy'; exact absurd hy' (by decide)
  set c := φ (2 ^ v)
  have hlin : ∀ z : ℤ, 0 < z → ¬ (3:ℤ) ∣ z → φ (2 ^ v * z) = c * z := fun z hz hz3 => by
    rw [step4 hI h0 hy' hy1 hz hz3, mul_comm]
  have hc : c ≠ 0 := by
    intro hc0
    obtain ⟨z, hz, hz3, hzy⟩ := exists_window (v + 1) y
    have := hI _ (by positivity : (0:ℤ) < 2 ^ v * z) v
    rw [iter_two_pow, hzy, hlin z hz hz3, hc0, zero_mul, Function.iterate_fixed T_zero] at this
    rw [this] at hy'; exact absurd hy' (by decide)
  obtain ⟨i, hi, hci⟩ := step5 hI c hc hlin
  left
  refine ⟨⟨v - i, by omega⟩, fun u => ?_⟩
  obtain ⟨z, hz, hz3, hzu⟩ := exists_window (v + 1) u
  have := hI _ (by positivity : (0:ℤ) < 2 ^ v * z) v
  rw [iter_two_pow, hzu, hlin z hz hz3, hci, iter_two_pow_ge hi] at this
  rw [this, ← hzu]; rfl

/-- The three kinds of codes in Theorem E do keep the integers integral. -/
theorem theoremE_converse {w : ℕ} (f : (Fin w → Bool) → Bool)
    (h : (∃ j : Fin w, ∀ u, f u = u j) ∨ (∀ u, f u = false) ∨ (∀ u, f u = true)) :
    ∀ n : ℤ, 0 < n → ∃ m : ℤ, ∀ i : ℕ, f (fun t => par (T^[i + t] n)) = par (T^[i] m) := by
  intro n _
  rcases h with ⟨j, hj⟩ | hf | hf
  · exact ⟨T^[j] n, fun i => by rw [hj, ← Function.iterate_add_apply]⟩
  · exact ⟨0, fun i => by rw [hf, Function.iterate_fixed T_zero]; decide⟩
  · exact ⟨-1, fun i => by rw [hf, Function.iterate_fixed T_neg_one]; decide⟩

/-- **Theorem E**, as a characterisation. -/
theorem theoremE_iff {w : ℕ} (f : (Fin w → Bool) → Bool) :
    (∀ n : ℤ, 0 < n → ∃ m : ℤ, ∀ i : ℕ, f (fun t => par (T^[i + t] n)) = par (T^[i] m)) ↔
    (∃ j : Fin w, ∀ u, f u = u j) ∨ (∀ u, f u = false) ∨ (∀ u, f u = true) :=
  ⟨theoremE f, theoremE_converse f⟩


end CollatzConjecture.Ceiling.IntegralBlockCodes
