import Mathlib
import Collatz.Community.Ledger.IntegralBlockCodes

/-!
# Theorem E in every world `3x+d`, and with target `ℤ_(3)`

`T_d x = x/2` (x even) or `(3x+d)/2` (x odd), for `d` odd with `3 ∤ d`.
A sliding block code with rule `f : (Fin w → Bool) → Bool` sends the parity vector `v` of a
positive integer to `i ↦ f (v (i+0), …, v (i+w-1))`.

* `theoremE_world` / `theoremE_world_iff`: if the image of the `T_d`-parity vector of every
  positive integer is the `T_d`-parity vector of an integer, then `f` is a coordinate projection
  (the map `T_d^j`), or constantly `false` (the map `≡ 0`), or constantly `true` (the map `≡ -d`).
  For `d = 1` this is the landed `IntegralBlockCodes.theoremE_iff`.
* `theoremE_loc` (integer encoding) and `theoremE_rat` / `theoremE_rat_iff` (on `ℚ`): the same
  classification under the weaker hypothesis that the image is the parity vector of a rational
  whose denominator is prime to `6` (odd, so that its parity vector makes sense, and prime to `3`:
  integrality is asked only at the place `3`). Under `T_d`, `m / D` moves as `m` does under
  `T_{dD}`, so the rational form is the integer form with a world `dD` that may depend on `n`.

The proof is the landed one (`IntegralBlockCodes`) with `ρ ↦ dρ`, the fixed point `-1 ↦ -d`, the
instance `z = 1` of Step 5 replaced by `z > |d|`, and denominators carried along: Step 1 and
Lemma C only use that `d` and the denominators are `3`-adic units, Step 4 shows `ψ(z) = c z` with
`c ∈ ℤ_(3)`, and Step 5 shows `c = 2^i` from the defect `d (c' - D) / 2`, which needs `d ≠ 0`.
-/

namespace CollatzConjecture.Ceiling.IntegralBlockCodesWorlds

open CollatzConjecture.Ceiling.IntegralBlockCodes (par par_true par_false ones rho odd_three_pow
  not_three_dvd_two_pow two_pow_hit exists_large_dvd coprime_two_three ones_replicate
  rho_replicate eq_zero_of_three_pow_dvd rho_eq_zero rho_not_dvd outWord outWord_length
  outWord_getD ones_append ones_pos_of_mem ones_outWord_ofFn_append rep coprime_odd_two_pow
  par_two_pow_succ)

/-- The shortcut map of the world `3x+d` on `ℤ`. -/
def T (d x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + d) / 2

/-- World `d = 1` is the landed `IntegralBlockCodes.T`. -/
lemma T_one : T 1 = CollatzConjecture.Ceiling.IntegralBlockCodes.T := by
  funext x; rfl

lemma odd_mul {d D : ℤ} (hd : d % 2 = 1) (hD : D % 2 = 1) : (d * D) % 2 = 1 := by
  rw [Int.mul_emod, hd, hD]; norm_num

lemma T_even (d : ℤ) {x : ℤ} (h : x % 2 = 0) : 2 * T d x = x := by
  unfold T; split_ifs; omega

lemma T_odd {d : ℤ} (hd : d % 2 = 1) {x : ℤ} (h : x % 2 = 1) : 2 * T d x = 3 * x + d := by
  unfold T; split_ifs <;> omega

lemma T_two_mul (d y : ℤ) : T d (2 * y) = y := by
  have := T_even d (x := 2 * y) (by omega); omega

lemma iter_two_pow (d : ℤ) (n : ℕ) (y : ℤ) : (T d)^[n] (2 ^ n * y) = y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm ((2:ℤ)^n) 2, mul_assoc, T_two_mul, ih]

lemma iter_two_pow_le (d : ℤ) {q n : ℕ} (h : q ≤ n) (y : ℤ) :
    (T d)^[q] (2 ^ n * y) = 2 ^ (n - q) * y := by
  have : (2:ℤ) ^ n * y = 2 ^ q * (2 ^ (n - q) * y) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  rw [this, iter_two_pow]

lemma iter_two_pow_ge (d : ℤ) {i n : ℕ} (h : i ≤ n) (y : ℤ) :
    (T d)^[n] (2 ^ i * y) = (T d)^[n - i] y := by
  rw [show n = (n - i) + i by omega, Function.iterate_add_apply, iter_two_pow,
    Nat.add_sub_cancel]

lemma par_iter_two_pow_lt (d : ℤ) {q n : ℕ} (h : q < n) (y : ℤ) :
    par ((T d)^[q] (2 ^ n * y)) = false := by
  rw [iter_two_pow_le d h.le]
  obtain ⟨k, hk⟩ : ∃ k, n - q = k + 1 := ⟨n - q - 1, by omega⟩
  rw [hk, par_two_pow_succ]

lemma T_zero (d : ℤ) : T d 0 = 0 := by unfold T; simp

lemma T_neg_self {e : ℤ} (he : e % 2 = 1) : T e (-e) = -e := by
  unfold T; split_ifs <;> omega

lemma par_neg_self {e : ℤ} (he : e % 2 = 1) : par (-e) = true := par_true.mpr (by omega)

/-! ## Scaling between worlds: `T_{dD} (D x) = D T_d x` for odd `D` -/

lemma par_mul_odd {D : ℤ} (hD : D % 2 = 1) (x : ℤ) : par (D * x) = par x := by
  unfold par
  have : (D * x) % 2 = x % 2 := by
    rw [Int.mul_emod, hD, one_mul, Int.emod_emod_of_dvd _ (dvd_refl 2)]
  rw [this]

lemma T_mul {d D : ℤ} (hd : d % 2 = 1) (hD : D % 2 = 1) (x : ℤ) :
    T (d * D) (D * x) = D * T d x := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · have hDx : (D * x) % 2 = 0 := by rw [Int.mul_emod, hx]; simp
    have h1 := T_even (d * D) hDx
    have h2 := T_even d hx
    have : 2 * T (d * D) (D * x) = 2 * (D * T d x) := by linear_combination h1 - D * h2
    linarith
  · have hDx : (D * x) % 2 = 1 := by rw [Int.mul_emod, hx, hD]; norm_num
    have h1 := T_odd (odd_mul hd hD) hDx
    have h2 := T_odd hd hx
    have : 2 * T (d * D) (D * x) = 2 * (D * T d x) := by linear_combination h1 - D * h2
    linarith

lemma iter_mul {d D : ℤ} (hd : d % 2 = 1) (hD : D % 2 = 1) (i : ℕ) (x : ℤ) :
    (T (d * D))^[i] (D * x) = D * (T d)^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, T_mul hd hD, ih, Function.iterate_succ_apply]

lemma par_iter_mul {d D : ℤ} (hd : d % 2 = 1) (hD : D % 2 = 1) (i : ℕ) (x : ℤ) :
    par ((T (d * D))^[i] (D * x)) = par ((T d)^[i] x) := by
  rw [iter_mul hd hD, par_mul_odd hD]

/-! ## Words and the backward formula in world `d` -/

/-- `x` follows the parity word `u` under `T_d` and lands on `y`. -/
def Rel (d : ℤ) : List Bool → ℤ → ℤ → Prop
  | [], x, y => x = y
  | b :: u, x, y => par x = b ∧ Rel d u (T d x) y

/-- The backward formula: `Rel_d u x y ↔ 3^{k(u)} x + d ρ_u = 2^{|u|} y`. -/
theorem rel_iff {d : ℤ} (hd : d % 2 = 1) (u : List Bool) : ∀ x y : ℤ,
    Rel d u x y ↔ 3 ^ ones u * x + d * rho u = 2 ^ u.length * y := by
  induction u with
  | nil => intro x y; simp [Rel, ones, rho]
  | cons b u ih =>
    intro x y
    have h3 := odd_three_pow (ones u)
    cases b with
    | false =>
      simp only [Rel, ones, rho, List.length_cons, pow_succ, Bool.false_eq_true, ite_false,
        zero_add]
      constructor
      · rintro ⟨hp, hr⟩
        have he := T_even d (par_false.mp hp)
        have := (ih _ _).mp hr
        linear_combination -(3:ℤ) ^ ones u * he + 2 * this
      · intro h
        have hx : x % 2 = 0 := by
          by_contra hx
          have hx1 : x % 2 = 1 := by omega
          have : (3 ^ ones u * x) % 2 = 1 := by
            rw [Int.mul_emod, h3, hx1]; norm_num
          have h2 : (3 ^ ones u * x) = 2 * (2 ^ u.length * y - d * rho u) := by
            linear_combination h
          omega
        refine ⟨par_false.mpr hx, (ih _ _).mpr ?_⟩
        have he := T_even d hx
        have : 2 * (3 ^ ones u * T d x + d * rho u) = 2 * (2 ^ u.length * y) := by
          linear_combination h + (3:ℤ) ^ ones u * he
        linarith
    | true =>
      simp only [Rel, ones, rho, ite_true, List.length_cons, pow_succ]
      rw [add_comm 1 (ones u), pow_succ]
      constructor
      · rintro ⟨hp, hr⟩
        have he := T_odd hd (par_true.mp hp)
        have := (ih _ _).mp hr
        linear_combination -(3:ℤ) ^ ones u * he + 2 * this
      · intro h
        have hx : x % 2 = 1 := by
          by_contra hx
          have hx1 : (3 * x + d) % 2 = 1 := by omega
          have : (3 ^ ones u * (3 * x + d)) % 2 = 1 := by
            rw [Int.mul_emod, h3, hx1]; norm_num
          have h2 : (3 ^ ones u * (3 * x + d)) = 2 * (2 ^ u.length * y - d * rho u) := by
            linear_combination h
          omega
        refine ⟨par_true.mpr hx, (ih _ _).mpr ?_⟩
        have he := T_odd hd hx
        have : 2 * (3 ^ ones u * T d x + d * rho u) = 2 * (2 ^ u.length * y) := by
          linear_combination h + (3:ℤ) ^ ones u * he
        linarith

lemma rel_of_pars (d : ℤ) (u : List Bool) : ∀ x : ℤ,
    (∀ i < u.length, par ((T d)^[i] x) = u.getD i false) → Rel d u x ((T d)^[u.length] x) := by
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

lemma pars_of_rel (d : ℤ) (u : List Bool) : ∀ x y : ℤ, Rel d u x y →
    (∀ i < u.length, par ((T d)^[i] x) = u.getD i false) ∧ (T d)^[u.length] x = y := by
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

/-! ## Terras in world `d` -/

lemma two_dvd_T_sub {d : ℤ} (hd : d % 2 = 1) {x y : ℤ} {e : ℕ} (hpar : x % 2 = y % 2)
    (h : (2:ℤ) ^ (e + 1) ∣ y - x) : (2:ℤ) ^ e ∣ T d y - T d x := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · have h1 := T_even d hx; have h2 := T_even d (x := y) (by omega)
    have : (2:ℤ) ^ (e + 1) ∣ 2 * (T d y - T d x) := by
      have : 2 * (T d y - T d x) = y - x := by linarith
      rw [this]; exact h
    rw [pow_succ, mul_comm] at this
    exact (mul_dvd_mul_iff_left (by norm_num)).mp this
  · have h1 := T_odd hd hx; have h2 := T_odd hd (x := y) (by omega)
    have : (2:ℤ) ^ (e + 1) ∣ 2 * (T d y - T d x) := by
      have : 2 * (T d y - T d x) = 3 * (y - x) := by linarith
      rw [this]; exact Dvd.dvd.mul_left h 3
    rw [pow_succ, mul_comm] at this
    exact (mul_dvd_mul_iff_left (by norm_num)).mp this

theorem pars_eq_of_dvd {d : ℤ} (hd : d % 2 = 1) (e : ℕ) : ∀ x y : ℤ, (2:ℤ) ^ e ∣ y - x →
    ∀ i < e, par ((T d)^[i] x) = par ((T d)^[i] y) := by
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
      exact ih _ _ (two_dvd_T_sub hd hpar h) i (by omega)

/-- The parity word of length `e` in world `d`. -/
def pword (d x : ℤ) (e : ℕ) : List Bool := List.ofFn (fun i : Fin e => par ((T d)^[i] x))

lemma pword_length (d x : ℤ) (e : ℕ) : (pword d x e).length = e := by simp [pword]

lemma pword_getD (d x : ℤ) (e : ℕ) {i : ℕ} (hi : i < e) :
    (pword d x e).getD i false = par ((T d)^[i] x) := by
  simp [pword, List.getD_eq_getElem?_getD, hi]

lemma rel_pword (d x : ℤ) (e : ℕ) : Rel d (pword d x e) x ((T d)^[e] x) := by
  have := rel_of_pars d (pword d x e) x (by
    intro i hi; rw [pword_length] at hi; rw [pword_getD d x e hi])
  rwa [pword_length] at this

theorem dvd_of_pars_eq {d : ℤ} (hd : d % 2 = 1) (e : ℕ) (x y : ℤ)
    (h : ∀ i < e, par ((T d)^[i] x) = par ((T d)^[i] y)) : (2:ℤ) ^ e ∣ y - x := by
  have hw : pword d x e = pword d y e := by
    simp only [pword]; congr 1; funext i; exact h i i.2
  have h1 := (rel_iff hd _ _ _).mp (rel_pword d x e)
  have h2 := (rel_iff hd _ _ _).mp (rel_pword d y e)
  rw [hw, pword_length] at h1
  rw [pword_length] at h2
  have hc : IsCoprime ((2:ℤ) ^ e) (3 ^ ones (pword d y e)) := coprime_two_three _ _
  apply hc.dvd_of_dvd_mul_left
  exact ⟨(T d)^[e] y - (T d)^[e] x, by linear_combination h2 - h1⟩

/-- The `T_d`-parity vector is injective on `ℤ`. -/
theorem eq_of_pars_eq {d : ℤ} (hd : d % 2 = 1) {x y : ℤ}
    (h : ∀ i, par ((T d)^[i] x) = par ((T d)^[i] y)) : x = y := by
  have hd' : ∀ e : ℕ, (2:ℤ) ^ e ∣ y - x := fun e => dvd_of_pars_eq hd e x y (fun i _ => h i)
  obtain ⟨e, he⟩ : ∃ e : ℕ, (y - x).natAbs < 2 ^ e := ⟨_, Nat.lt_two_pow_self⟩
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hd' e) (by
    rw [Int.natAbs_pow]; simpa using he)
  omega

/-- Equal parity vectors in the worlds `dD₁`, `dD₂` mean equal rationals `x₁/D₁ = x₂/D₂`. -/
theorem cross_eq {d : ℤ} (hd : d % 2 = 1) {D₁ D₂ x₁ x₂ : ℤ} (h₁ : D₁ % 2 = 1) (h₂ : D₂ % 2 = 1)
    (h : ∀ i, par ((T (d * D₁))^[i] x₁) = par ((T (d * D₂))^[i] x₂)) : D₂ * x₁ = D₁ * x₂ := by
  apply eq_of_pars_eq (odd_mul (odd_mul hd h₁) h₂)
  intro i
  rw [par_iter_mul (odd_mul hd h₁) h₂, show d * D₁ * D₂ = d * D₂ * D₁ by ring,
    par_iter_mul (odd_mul hd h₂) h₁]
  exact h i

/-! ## Integers with a prescribed parity prefix -/

lemma exists_with_word {d : ℤ} (hd : d % 2 = 1) (u : List Bool) :
    ∃ z : ℤ, ∀ i < u.length, par ((T d)^[i] z) = u.getD i false := by
  obtain ⟨t, -, k, hk⟩ := exists_large_dvd (M := 3 ^ ones u) (B := 2 ^ u.length)
    (by positivity) (coprime_two_three _ _) (-(d * rho u)) 0
  exact ⟨k, (pars_of_rel d u k t ((rel_iff hd u k t).mpr (by linear_combination -hk))).1⟩

/-- The window of length `w` of the `T_d`-parity vector of `y`. -/
def win (d : ℤ) (w : ℕ) (y : ℤ) : Fin w → Bool := fun t => par ((T d)^[t] y)

lemma win_iter (d : ℤ) (w : ℕ) (i : ℕ) (n : ℤ) (t : Fin w) :
    win d w ((T d)^[i] n) t = par ((T d)^[t + i] n) := by
  simp [win, Function.iterate_add_apply]

lemma exists_window {d : ℤ} (hd : d % 2 = 1) (w : ℕ) (u : Fin w → Bool) :
    ∃ z : ℤ, 0 < z ∧ ¬ (3:ℤ) ∣ z ∧ win d w z = u := by
  obtain ⟨z0, hz0⟩ := exists_with_word hd (List.ofFn u)
  obtain ⟨s, hs, hdv⟩ := exists_large_dvd (M := 3) (B := 2 ^ w) (by norm_num)
    (by simpa using coprime_two_three w 1) (z0 - 1) (|z0| + 1)
  have h2 : (1:ℤ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
  refine ⟨z0 + 2 ^ w * s, ?_, ?_, ?_⟩
  · have := neg_abs_le z0
    nlinarith [abs_nonneg z0]
  · intro h; omega
  · funext t
    rw [win, ← pars_eq_of_dvd hd w z0 _ ⟨s, by ring⟩ t t.2]
    have := hz0 t (by simp)
    simpa [List.getD_eq_getElem?_getD] using this

lemma coprime_three_pow_of_not_dvd {x : ℤ} (h : ¬ (3:ℤ) ∣ x) (a : ℕ) : IsCoprime ((3:ℤ) ^ a) x :=
  ((Irreducible.coprime_iff_not_dvd Int.prime_three.irreducible).mpr h).pow_left

lemma not_three_dvd_mul {x y : ℤ} (hx : ¬ (3:ℤ) ∣ x) (hy : ¬ (3:ℤ) ∣ y) : ¬ (3:ℤ) ∣ x * y := by
  intro h
  rcases Int.prime_three.dvd_or_dvd h with h | h
  · exact hx h
  · exact hy h

/-! ## Block codes with values in `ℤ_(3)` (integer encoding) -/

section Code

variable {d : ℤ} {v : ℕ} {f : (Fin (v + 1) → Bool) → Bool} {φ D : ℤ → ℤ}

/-- The block code `f` sends the `T_d`-parity vector of `n > 0` to the `T_{d D(n)}`-parity
vector of `φ n`, i.e. to the `T_d`-parity vector of the rational `φ n / D n`. -/
def Induces (d : ℤ) (f : (Fin (v + 1) → Bool) → Bool) (φ D : ℤ → ℤ) : Prop :=
  ∀ n : ℤ, 0 < n → ∀ i : ℕ, f (win d (v + 1) ((T d)^[i] n)) = par ((T (d * D n))^[i] (φ n))

/-- The denominators are `6`-adic units. -/
def GoodDen (D : ℤ → ℤ) : Prop := ∀ n : ℤ, 0 < n → D n % 2 = 1 ∧ ¬ (3:ℤ) ∣ D n

lemma win_zeros (d : ℤ) {y : ℤ} {i a : ℕ} (h : i + v < a) :
    win d (v + 1) ((T d)^[i] (2 ^ a * y)) = fun _ => false := by
  funext t
  rw [win_iter]
  exact par_iter_two_pow_lt d (by omega) y

/-- **Step 1.** `f(0^w) = 1` forces `f ≡ 1` (the map `≡ -d`). -/
theorem step1 (hd : d % 2 = 1) (hφ : Induces d f φ D) (hD : GoodDen D)
    (h0 : f (fun _ => false) = true) (u : Fin (v + 1) → Bool) : f u = true := by
  obtain ⟨z, hz, -, hzu⟩ := exists_window hd (v + 1) u
  have hpos : 0 < (2:ℤ) ^ v * z := by positivity
  obtain ⟨hD'2, -⟩ := hD _ hpos
  have key : ∀ a : ℕ, 0 < a → (3:ℤ) ^ a ∣ φ (2 ^ v * z) + d * D (2 ^ v * z) := by
    intro a ha
    have hn : 0 < (2:ℤ) ^ (v + a) * z := by positivity
    obtain ⟨hDg2, hDg3⟩ := hD _ hn
    have hp : ∀ i < a, par ((T (d * D (2 ^ (v + a) * z)))^[i] (φ (2 ^ (v + a) * z))) = true := by
      intro i hi
      rw [← hφ _ hn i, win_zeros d (by omega), h0]
    have htail : D (2 ^ v * z) * (T (d * D (2 ^ (v + a) * z)))^[a] (φ (2 ^ (v + a) * z)) =
        D (2 ^ (v + a) * z) * φ (2 ^ v * z) := by
      apply cross_eq hd hDg2 hD'2
      intro q
      rw [← Function.iterate_add_apply, ← hφ _ hn, ← hφ _ hpos, Function.iterate_add_apply,
        iter_two_pow_le d (by omega), Nat.add_sub_cancel]
    have hr := rel_of_pars (d * D (2 ^ (v + a) * z)) (List.replicate a true)
      (φ (2 ^ (v + a) * z)) (by
        intro i hi
        simp only [List.length_replicate] at hi
        rw [hp i hi]; simp [List.getD_eq_getElem?_getD, hi])
    rw [rel_iff (odd_mul hd hDg2), ones_replicate, rho_replicate, List.length_replicate] at hr
    have : (3:ℤ) ^ a ∣ (2 ^ a * D (2 ^ (v + a) * z)) * (φ (2 ^ v * z) + d * D (2 ^ v * z)) :=
      ⟨φ (2 ^ (v + a) * z) * D (2 ^ v * z) + d * D (2 ^ (v + a) * z) * D (2 ^ v * z), by
        linear_combination -(D (2 ^ v * z)) * hr - 2 ^ a * htail⟩
    exact (IsCoprime.mul_right (coprime_two_three a a).symm
      (coprime_three_pow_of_not_dvd hDg3 a)).dvd_of_dvd_mul_left this
  have hm : φ (2 ^ v * z) = -(d * D (2 ^ v * z)) := by
    have := eq_zero_of_three_pow_dvd key; omega
  have := hφ _ hpos v
  rw [iter_two_pow, hzu, hm, Function.iterate_fixed (T_neg_self (odd_mul hd hD'2))] at this
  rw [this, par_neg_self (odd_mul hd hD'2)]

/-- **Lemma C** in world `d` with denominators. Here `ψ(z) = φ(2^v z) / D(2^v z)`. -/
theorem lemmaC (hd : d % 2 = 1) (hd3 : ¬ (3:ℤ) ∣ d) (hφ : Induces d f φ D) (hD : GoodDen D)
    (h0 : f (fun _ => false) = false) (x : List Bool) {z : ℤ} (hz : 0 < z) (hz3 : ¬ (3:ℤ) ∣ z) :
    (3:ℤ) ^ (min (ones x) (ones (outWord f x))) ∣
      φ (2 ^ v * z) * (d * rho x) - 2 ^ v * z * D (2 ^ v * z) * (d * rho (outWord f x)) := by
  rcases Nat.eq_zero_or_pos (ones x) with hK | hK
  · simp [hK]
  set L := x.length
  set K := ones x
  set N := v + (d * rho x).natAbs
  have h3a : ¬ (3:ℤ) ∣ 2 ^ N * 2 ^ L * z :=
    not_three_dvd_mul (not_three_dvd_mul (not_three_dvd_two_pow _) (not_three_dvd_two_pow _)) hz3
  obtain ⟨j0, hj0⟩ := two_pow_hit K _ _ h3a (not_three_dvd_mul hd3 (rho_not_dvd x hK))
  set j := j0 + N
  have hpow : (2:ℤ) ^ j0 * (2 ^ N * 2 ^ L * z) = 2 ^ L * (2 ^ j * z) := by
    simp only [j, pow_add]; ring
  rw [hpow] at hj0
  obtain ⟨n, hn⟩ := hj0
  have hvj : v ≤ j := by omega
  have hNlt : ((d * rho x).natAbs : ℤ) < 2 ^ j := by
    have h1 : (d * rho x).natAbs < 2 ^ (d * rho x).natAbs := Nat.lt_two_pow_self
    have h2 : 2 ^ (d * rho x).natAbs ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1.trans_le h2
  have hnpos : 0 < n := by
    have h1 : (2:ℤ) ^ j ≤ 2 ^ L * (2 ^ j * z) := by
      have hL : (1:ℤ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
      have p2 : (0:ℤ) < 2 ^ j := by positivity
      have a := le_mul_of_one_le_right p2.le (show (1:ℤ) ≤ z from hz)
      have b := le_mul_of_one_le_left (by positivity : (0:ℤ) ≤ 2 ^ j * z) hL
      linarith
    have h2 : d * rho x ≤ ((d * rho x).natAbs : ℤ) := Int.le_natAbs
    have h3 : 0 < (3:ℤ) ^ K * n := by rw [← hn]; linarith
    exact pos_of_mul_pos_right h3 (by positivity)
  have hrel : Rel d x n (2 ^ j * z) := (rel_iff hd x n _).mpr (by linear_combination -hn)
  obtain ⟨hx, hT⟩ := pars_of_rel d x n _ hrel
  have claim1 : ∀ p < L + j, par ((T d)^[p] n) = x.getD p false := by
    intro p hp
    by_cases hpL : p < L
    · exact hx p hpL
    · rw [List.getD_eq_default _ _ (by omega)]
      have : (T d)^[p] n = (T d)^[p - L] ((T d)^[L] n) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [this, hT]
      exact par_iter_two_pow_lt d (by omega) z
  have hm := hφ n hnpos
  obtain ⟨hE2, hE3⟩ := hD n hnpos
  have hpos : 0 < (2:ℤ) ^ v * z := by positivity
  obtain ⟨hD'2, -⟩ := hD _ hpos
  set m := φ n
  set E := D n
  set φ' := φ (2 ^ v * z)
  set D' := D (2 ^ v * z)
  have claim2 : ∀ i < (outWord f x).length,
      par ((T (d * E))^[i] m) = (outWord f x).getD i false := by
    intro i hi
    rw [outWord_length] at hi
    rw [← hm, outWord_getD f x i hi]
    congr 1; funext t
    rw [win_iter, claim1 _ (by omega), Nat.add_comm]
  have hrel' := rel_of_pars (d * E) _ m claim2
  rw [outWord_length] at hrel'
  have claim3 : D' * (T (d * E))^[L] m = E * (2 ^ (j - v) * φ') := by
    apply cross_eq hd hE2 hD'2
    intro q
    rw [← Function.iterate_add_apply, ← hm, Function.iterate_add_apply, hT]
    by_cases hq : q < j - v
    · rw [par_iter_two_pow_lt _ hq, win_zeros d (by omega), h0]
    · obtain ⟨r, rfl⟩ : ∃ r, q = r + (j - v) := ⟨q - (j - v), by omega⟩
      rw [Function.iterate_add_apply, Function.iterate_add_apply, iter_two_pow,
        iter_two_pow_le d (by omega), show j - (j - v) = v by omega, hφ _ hpos]
  rw [rel_iff (odd_mul hd hE2), outWord_length] at hrel'
  have hsplit : (2:ℤ) ^ j = 2 ^ (j - v) * 2 ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hvj]
  have e : E * (φ' * (d * rho x) - 2 ^ v * z * D' * (d * rho (outWord f x))) =
      3 ^ ones (outWord f x) * (2 ^ v * z * D' * m) - 3 ^ K * (n * φ' * E) := by
    rw [hsplit] at hn
    linear_combination (-(φ' * E)) * hn - 2 ^ v * z * D' * hrel' - 2 ^ v * z * 2 ^ L * claim3
  have hdiv : (3:ℤ) ^ (min (ones x) (ones (outWord f x))) ∣
      E * (φ' * (d * rho x) - 2 ^ v * z * D' * (d * rho (outWord f x))) := by
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow 3 (min_le_right _ _)) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow 3 (min_le_left _ _)) _)
  exact (coprime_three_pow_of_not_dvd hE3 _).dvd_of_dvd_mul_left hdiv

/-- **Step 4.** `ψ(z) = φ(2^v z)/D(2^v z)` is `z ψ(1)` on `{z > 0, 3 ∤ z}`. -/
theorem step4 (hd : d % 2 = 1) (hd3 : ¬ (3:ℤ) ∣ d) (hφ : Induces d f φ D) (hD : GoodDen D)
    (h0 : f (fun _ => false) = false) {y : Fin (v + 1) → Bool}
    (hy : f y = true) (hy1 : ∃ t, y t = true) {z : ℤ} (hz : 0 < z) (hz3 : ¬ (3:ℤ) ∣ z) :
    D (2 ^ v) * φ (2 ^ v * z) = z * D (2 ^ v * z) * φ (2 ^ v) := by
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
  have key : ∀ a : ℕ, 0 < a →
      (3:ℤ) ^ a ∣ D (2 ^ v) * φ (2 ^ v * z) - z * D (2 ^ v * z) * φ (2 ^ v) := by
    intro a ha
    have hρ : ¬ (3:ℤ) ∣ d * rho (rep y a) :=
      not_three_dvd_mul hd3 (rho_not_dvd _ (by have := hK a; omega))
    have hm : a ≤ min (ones (rep y a)) (ones (outWord f (rep y a))) := le_min (hK a) (hK' a)
    have d1 := (pow_dvd_pow 3 hm).trans (lemmaC hd hd3 hφ hD h0 (rep y a) hz hz3)
    have d2 := (pow_dvd_pow 3 hm).trans
      (lemmaC hd hd3 hφ hD h0 (rep y a) (z := 1) one_pos (by norm_num))
    simp only [mul_one] at d2
    have : (3:ℤ) ^ a ∣ (d * rho (rep y a)) *
        (D (2 ^ v) * φ (2 ^ v * z) - z * D (2 ^ v * z) * φ (2 ^ v)) := by
      have := dvd_sub (Dvd.dvd.mul_left d1 (D (2 ^ v))) (Dvd.dvd.mul_left d2 (z * D (2 ^ v * z)))
      convert this using 1; ring
    exact (coprime_three_pow_of_not_dvd hρ a).dvd_of_dvd_mul_left this
  have := eq_zero_of_three_pow_dvd key
  linarith

/-- After Step 4 every value lives in the single world `d D(2^v)`, as `c z` with `c = φ(2^v)`. -/
lemma induces_lin (hd : d % 2 = 1) (hφ : Induces d f φ D) (hD : GoodDen D)
    (hlin : ∀ z : ℤ, 0 < z → ¬ (3:ℤ) ∣ z →
      D (2 ^ v) * φ (2 ^ v * z) = z * D (2 ^ v * z) * φ (2 ^ v))
    {z : ℤ} (hz : 0 < z) (hz3 : ¬ (3:ℤ) ∣ z) (i : ℕ) :
    f (win d (v + 1) ((T d)^[i] (2 ^ v * z))) = par ((T (d * D (2 ^ v)))^[i] (φ (2 ^ v) * z)) := by
  have hpos : 0 < (2:ℤ) ^ v * z := by positivity
  obtain ⟨hDz, -⟩ := hD _ hpos
  obtain ⟨hD1, -⟩ := hD _ (by positivity : (0:ℤ) < 2 ^ v)
  rw [hφ _ hpos, ← par_iter_mul (odd_mul hd hDz) hD1, ← par_iter_mul (odd_mul hd hD1) hDz,
    hlin z hz hz3, show d * D (2 ^ v * z) * D (2 ^ v) = d * D (2 ^ v) * D (2 ^ v * z) by ring,
    show z * D (2 ^ v * z) * φ (2 ^ v) = D (2 ^ v * z) * (φ (2 ^ v) * z) by ring]

end Code

/-! ## Steps 5: the two-world commutation identity -/

section Lin

variable {d e c : ℤ} {v : ℕ} {f : (Fin (v + 1) → Bool) → Bool}

lemma T_pos (hd : d % 2 = 1) (hd3 : ¬ (3:ℤ) ∣ d) {z : ℤ} (hz : |d| < z) (hz3 : ¬ (3:ℤ) ∣ z) :
    0 < T d z ∧ ¬ (3:ℤ) ∣ T d z := by
  have h1 := neg_abs_le d; have h2 := le_abs_self d
  rcases Int.emod_two_eq_zero_or_one z with h | h
  · have := T_even d h; constructor <;> omega
  · have := T_odd hd h; constructor <;> omega

/-- `T_e^{w}(c z) = T_e^{w-1}(c T_d z)` for `z > |d|`, `3 ∤ z`. -/
lemma comm_identity (hd : d % 2 = 1) (hd3 : ¬ (3:ℤ) ∣ d) (he : e % 2 = 1)
    (hL : ∀ z : ℤ, 0 < z → ¬ (3:ℤ) ∣ z → ∀ i : ℕ,
      f (win d (v + 1) ((T d)^[i] (2 ^ v * z))) = par ((T e)^[i] (c * z)))
    {z : ℤ} (hz : |d| < z) (hz3 : ¬ (3:ℤ) ∣ z) :
    (T e)^[v + 1] (c * z) = (T e)^[v] (c * T d z) := by
  obtain ⟨hTz, hTz3⟩ := T_pos hd hd3 hz hz3
  have hz0 : 0 < z := lt_of_le_of_lt (abs_nonneg d) hz
  apply eq_of_pars_eq he
  intro q
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← hL _ hz0 hz3,
    ← hL _ hTz hTz3]
  congr 2
  rw [Function.iterate_add_apply, iter_two_pow_ge d (by omega), Function.iterate_add_apply,
    iter_two_pow, show v + 1 - v = 1 by omega, Function.iterate_one]

/-- **Step 5.** If `T_e^{w}(c z) = T_e^{w-1}(c T_d z)` for all `z > |d|`, `3 ∤ z`, with
`e = d D₀`, `c ≠ 0`, then `c = 2^i D₀` with `i ≤ v`; i.e. `ψ = c z / D₀ = 2^i z`. -/
theorem step5 (hd : d % 2 = 1) {D₀ : ℤ} (hD₀ : D₀ % 2 = 1) (hc : c ≠ 0)
    (hid : ∀ z : ℤ, |d| < z → ¬ (3:ℤ) ∣ z →
      (T (d * D₀))^[v + 1] (c * z) = (T (d * D₀))^[v] (c * T d z)) :
    ∃ i ≤ v, c = 2 ^ i * D₀ := by
  have he := odd_mul hd hD₀
  have hdabs := abs_nonneg d
  obtain ⟨i, c', hodd, hc'⟩ : ∃ (i : ℕ) (c' : ℤ), c' % 2 = 1 ∧ c = 2 ^ i * c' := by
    obtain ⟨k, m, hm, hk⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hc)
    obtain ⟨r, rfl⟩ := hm
    rcases Int.natAbs_eq c with h | h
    · exact ⟨k, (2 * r + 1 : ℕ), by push_cast; omega, by rw [h, hk]; push_cast; ring⟩
    · exact ⟨k, -((2 * r + 1 : ℕ) : ℤ), by push_cast; omega, by rw [h, hk]; push_cast; ring⟩
  subst hc'
  by_cases hiv : v + 1 ≤ i
  · exfalso
    have hz0 : (6 * |d| + 1) % 2 = 1 := by omega
    have h1 := hid (6 * |d| + 1) (by omega) (by omega)
    rw [mul_assoc, mul_assoc, iter_two_pow_le _ hiv, iter_two_pow_le _ (by omega)] at h1
    have hTz := T_odd hd hz0
    have ep : (2:ℤ) ^ (i - v) = 2 ^ (i - (v + 1)) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [ep] at h1
    have : (2:ℤ) ^ (i - (v + 1)) * (c' * (2 * (6 * |d| + 1) + d)) = 0 := by
      linear_combination -h1 - (2:ℤ) ^ (i - (v + 1)) * c' * hTz
    have h2 : (2:ℤ) ^ (i - (v + 1)) ≠ 0 := by positivity
    rcases mul_eq_zero.mp this with h | h
    · exact h2 h
    · rcases mul_eq_zero.mp h with h | h
      · omega
      · omega
  replace hiv : i < v + 1 := by omega
  refine ⟨i, by omega, ?_⟩
  set r := v - i
  have hz_id : ∀ z : ℤ, |d| < z → ¬ (3:ℤ) ∣ z →
      (T (d * D₀))^[r] (T (d * D₀) (c' * z)) = (T (d * D₀))^[r] (c' * T d z) := by
    intro z hz hz3
    have := hid z hz hz3
    rw [mul_assoc, iter_two_pow_ge _ (by omega), mul_assoc, iter_two_pow_ge _ (by omega),
      show v + 1 - i = r + 1 by omega, Function.iterate_succ_apply] at this
    exact this
  have hB : (9 * c') % 2 = 1 := by omega
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℤ, 2 * A0 = 3 * c' + d * D₀ := ⟨(3 * c' + d * D₀) / 2, by omega⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, 2 * δ = d * (c' - D₀) := by
    have h : 2 * ((c' - D₀) / 2) = c' - D₀ := by omega
    exact ⟨d * ((c' - D₀) / 2), by linear_combination d * h⟩
  obtain ⟨s, hs, q, hq⟩ := exists_large_dvd (M := 2 ^ r) (B := 9 * c') (by positivity)
    (coprime_odd_two_pow hB r) A0 |d|
  have hTcz : ∀ t : ℤ, T (d * D₀) (c' * (1 + 6 * t)) = A0 + 9 * c' * t := by
    intro t
    have hodd' : (c' * (1 + 6 * t)) % 2 = 1 := by
      have : c' * (1 + 6 * t) = c' + 2 * (3 * c' * t) := by ring
      rw [this]; omega
    have := T_odd he hodd'
    linarith
  have hcTz : ∀ t : ℤ, c' * T d (1 + 6 * t) = A0 + 9 * c' * t + δ := by
    intro t
    have hT := T_odd hd (x := 1 + 6 * t) (by omega)
    have h2 : 2 * (c' * T d (1 + 6 * t)) = 2 * (A0 + 9 * c' * t + δ) := by
      linear_combination c' * hT - hA0 - hδ
    linarith
  have e1 := hz_id (1 + 6 * s) (by omega) (by omega)
  have e2 := hz_id (1 + 6 * (s + 2 ^ r)) (by have h2r : (0:ℤ) < 2 ^ r := (by positivity); omega)
    (by omega)
  rw [hTcz, hcTz, hq, iter_two_pow] at e1
  rw [hTcz, hcTz, show A0 + 9 * c' * (s + 2 ^ r) = 2 ^ r * (q + 9 * c') by linear_combination hq,
    iter_two_pow] at e2
  set a1 := 2 ^ r * q + δ
  set a2 := 2 ^ r * (q + 9 * c') + δ
  have hw : pword (d * D₀) a2 r = pword (d * D₀) a1 r := by
    simp only [pword]; congr 1; funext t
    exact (pars_eq_of_dvd he r a1 a2 ⟨9 * c', by simp only [a1, a2]; ring⟩ t t.2).symm
  have r1 := (rel_iff he _ _ _).mp (rel_pword (d * D₀) a1 r)
  have r2 := (rel_iff he _ _ _).mp (rel_pword (d * D₀) a2 r)
  rw [hw] at r2
  rw [pword_length, ← e1] at r1
  rw [pword_length, ← e2] at r2
  set k := ones (pword (d * D₀) a1 r)
  have hk : (3:ℤ) ^ k = 1 := by
    have h1 : ((3:ℤ) ^ k - 1) * (2 ^ r * (9 * c')) = 0 := by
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
  rw [hk0, pow_zero, one_mul, rho_eq_zero _ hk0, mul_zero, add_zero] at r1
  have hδ0 : δ = 0 := by simp only [a1] at r1; linarith
  have hd0 : d ≠ 0 := by omega
  have : c' - D₀ = 0 := by
    rw [hδ0] at hδ
    rcases mul_eq_zero.mp hδ.symm with h | h
    · exact absurd h hd0
    · exact h
  rw [show c' = D₀ by linarith]

end Lin

/-! ## Theorem E in world `d`, with target `ℤ_(3)` -/

/-- **Theorem E, `ℤ_(3)` form (integer encoding), world `3x+d`.** If the block code `f` sends
the `T_d`-parity vector of every positive integer `n` to the `T_{dD}`-parity vector of an integer
`m`, for some `D` prime to `6` (that is: to the `T_d`-parity vector of the rational `m / D`),
then `f` is a coordinate projection, or constantly `false`, or constantly `true`. -/
theorem theoremE_loc {d : ℤ} (hd : d % 2 = 1) (hd3 : ¬ (3:ℤ) ∣ d) {w : ℕ}
    (f : (Fin w → Bool) → Bool)
    (H : ∀ n : ℤ, 0 < n → ∃ D m : ℤ, D % 2 = 1 ∧ ¬ (3:ℤ) ∣ D ∧
      ∀ i : ℕ, f (fun t => par ((T d)^[i + t] n)) = par ((T (d * D))^[i] m)) :
    (∃ j : Fin w, ∀ u, f u = u j) ∨ (∀ u, f u = false) ∨ (∀ u, f u = true) := by
  rcases w with _ | v
  · have hc : ∀ u : Fin 0 → Bool, f u = f (fun _ => false) := fun u => by
      congr 1; funext t; exact t.elim0
    cases h : f (fun _ => false)
    · right; left; intro u; rw [hc, h]
    · right; right; intro u; rw [hc, h]
  choose! D φ hD2 hD3 hφ using H
  have hD : GoodDen D := fun n hn => ⟨hD2 n hn, hD3 n hn⟩
  have hI : Induces d f φ D := by
    intro n hn i
    rw [← hφ n hn i]; congr 1; funext t; rw [win_iter, Nat.add_comm]
  by_cases h1 : f (fun _ => false) = true
  · exact Or.inr (Or.inr (step1 hd hI hD h1))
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
  have hD0 := hD2 (2 ^ v) (by positivity)
  have hL := fun z (hz : 0 < z) hz3 => induces_lin hd hI hD
    (fun z hz hz3 => step4 hd hd3 hI hD h0 hy' hy1 hz hz3) (z := z) hz hz3
  set c := φ (2 ^ v)
  set D₀ := D (2 ^ v)
  have hc : c ≠ 0 := by
    intro hc0
    obtain ⟨z, hz, hz3, hzy⟩ := exists_window hd (v + 1) y
    have := hL z hz hz3 v
    rw [iter_two_pow, hzy, hc0, zero_mul, Function.iterate_fixed (T_zero _)] at this
    rw [this] at hy'; exact absurd hy' (by decide)
  obtain ⟨i, hi, hci⟩ := step5 hd hD0 hc
    (fun z hz hz3 => comm_identity hd hd3 (odd_mul hd hD0) hL hz hz3)
  left
  refine ⟨⟨v - i, by omega⟩, fun u => ?_⟩
  obtain ⟨z, hz, hz3, hzu⟩ := exists_window hd (v + 1) u
  have := hL z hz hz3 v
  rw [iter_two_pow, hzu, hci, mul_assoc, iter_two_pow_ge _ hi, par_iter_mul hd hD0] at this
  rw [this, ← hzu]; rfl

/-- **Theorem E in world `3x+d`** (`d` odd, `3 ∤ d`), integer target. -/
theorem theoremE_world {d : ℤ} (hd : d % 2 = 1) (hd3 : ¬ (3:ℤ) ∣ d) {w : ℕ}
    (f : (Fin w → Bool) → Bool)
    (H : ∀ n : ℤ, 0 < n → ∃ m : ℤ, ∀ i : ℕ, f (fun t => par ((T d)^[i + t] n)) = par ((T d)^[i] m)) :
    (∃ j : Fin w, ∀ u, f u = u j) ∨ (∀ u, f u = false) ∨ (∀ u, f u = true) := by
  apply theoremE_loc hd hd3 f
  intro n hn
  obtain ⟨m, hm⟩ := H n hn
  exact ⟨1, m, by norm_num, by norm_num, by simpa using hm⟩

/-- The survivors: the projections are `T_d^j`, `false` is the map `≡ 0`, `true` is `≡ -d`. -/
theorem theoremE_world_converse {d : ℤ} (hd : d % 2 = 1) {w : ℕ} (f : (Fin w → Bool) → Bool)
    (h : (∃ j : Fin w, ∀ u, f u = u j) ∨ (∀ u, f u = false) ∨ (∀ u, f u = true)) :
    ∀ n : ℤ, 0 < n → ∃ m : ℤ, ∀ i : ℕ,
      f (fun t => par ((T d)^[i + t] n)) = par ((T d)^[i] m) := by
  intro n _
  rcases h with ⟨j, hj⟩ | hf | hf
  · exact ⟨(T d)^[j] n, fun i => by rw [hj, ← Function.iterate_add_apply]⟩
  · exact ⟨0, fun i => by rw [hf, Function.iterate_fixed (T_zero d)]; decide⟩
  · exact ⟨-d, fun i => by rw [hf, Function.iterate_fixed (T_neg_self hd), par_neg_self hd]⟩

/-- **Theorem E in every world `3x+d`**, as a characterisation. -/
theorem theoremE_world_iff {d : ℤ} (hd : d % 2 = 1) (hd3 : ¬ (3:ℤ) ∣ d) {w : ℕ}
    (f : (Fin w → Bool) → Bool) :
    (∀ n : ℤ, 0 < n → ∃ m : ℤ, ∀ i : ℕ,
      f (fun t => par ((T d)^[i + t] n)) = par ((T d)^[i] m)) ↔
    (∃ j : Fin w, ∀ u, f u = u j) ∨ (∀ u, f u = false) ∨ (∀ u, f u = true) :=
  ⟨theoremE_world hd hd3 f, theoremE_world_converse hd f⟩

/-! ## The rational form: values in `ℤ_(2) ∩ ℤ_(3)` -/

/-- Parity of a rational with odd denominator (= parity of the numerator). -/
def parQ (r : ℚ) : Bool := decide (r.num % 2 = 1)

/-- `T_d` on rationals with odd denominator. -/
def TQ (d : ℤ) (r : ℚ) : ℚ := if parQ r then (3 * r + d) / 2 else r / 2

lemma odd_iff_of_mul {a b : ℤ} (hb : b % 2 = 1) : (a * b) % 2 = a % 2 := by
  rw [Int.mul_emod, hb, mul_one, Int.emod_emod_of_dvd _ (dvd_refl 2)]

lemma parQ_div {m D : ℤ} (hD : D % 2 = 1) (hD0 : 0 < D) : parQ ((m : ℚ) / D) = par m := by
  set r : ℚ := (m : ℚ) / D with hr
  have hdvd : (r.den : ℤ) ∣ D := by
    have := Rat.den_dvd m D
    rwa [Rat.divInt_eq_div] at this
  have hden : (r.den : ℤ) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    have : Odd ((r.den : ℤ) * k) := by rw [← hk]; exact Int.odd_iff.mpr hD
    exact Int.odd_iff.mp (Int.odd_mul.mp this).1
  have hnum : r.num * D = m * r.den := by
    have h1 : (r.num : ℚ) = r * r.den := (Rat.mul_den_eq_num r).symm
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD0.ne'
    have : (r.num : ℚ) * D = m * r.den := by
      rw [h1, hr]; field_simp
    exact_mod_cast this
  have h2 : r.num % 2 = m % 2 := by
    rw [← odd_iff_of_mul hD, hnum, odd_iff_of_mul hden]
  simp only [parQ, par, h2]

lemma parQ_int (m : ℤ) : parQ (m : ℚ) = par m := by
  simpa using parQ_div (m := m) (D := 1) (by norm_num) (by norm_num)

lemma TQ_div {d m D : ℤ} (hd : d % 2 = 1) (hD : D % 2 = 1) (hD0 : 0 < D) :
    TQ d ((m : ℚ) / D) = (T (d * D) m : ℚ) / D := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD0.ne'
  unfold TQ
  rw [parQ_div hD hD0]
  rcases Int.emod_two_eq_zero_or_one m with hm | hm
  · have hp : par m = false := par_false.mpr hm
    have h := T_even (d * D) hm
    have hT : (T (d * D) m : ℚ) = m / 2 := by
      have : (2:ℚ) * T (d * D) m = m := by exact_mod_cast h
      linarith
    rw [hp, hT]; simp only [Bool.false_eq_true, ite_false]; ring
  · have hp : par m = true := par_true.mpr hm
    have h := T_odd (odd_mul hd hD) hm
    have hT : (T (d * D) m : ℚ) = (3 * m + d * D) / 2 := by
      have : (2:ℚ) * T (d * D) m = 3 * m + d * D := by exact_mod_cast h
      linarith
    rw [hp, hT]; simp only [ite_true]; field_simp

lemma TQ_iter {d m D : ℤ} (hd : d % 2 = 1) (hD : D % 2 = 1) (hD0 : 0 < D) (i : ℕ) :
    (TQ d)^[i] ((m : ℚ) / D) = ((T (d * D))^[i] m : ℚ) / D := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, TQ_div hd hD hD0]

lemma parQ_TQ_iter {d : ℤ} (hd : d % 2 = 1) (r : ℚ) (hr2 : ¬ 2 ∣ r.den) (i : ℕ) :
    parQ ((TQ d)^[i] r) = par ((T (d * r.den))^[i] r.num) := by
  have hD : ((r.den : ℕ) : ℤ) % 2 = 1 := by omega
  have hD0 : (0 : ℤ) < (r.den : ℕ) := by exact_mod_cast r.den_pos
  have := TQ_iter (m := r.num) hd hD hD0 i
  rw [Int.cast_natCast, Rat.num_div_den] at this
  rw [this]
  have h := parQ_div (m := (T (d * r.den))^[i] r.num) hD hD0
  rwa [Int.cast_natCast] at h

/-- **Theorem E with target `ℤ_(3)`, world `3x+d`.** Suppose the block code `f` sends the
`T_d`-parity vector of every positive integer to the `T_d`-parity vector of a rational whose
denominator is prime to `6` (odd: a `2`-adic integer; prime to `3`: integral at the place `3`,
with any other primes allowed in the denominator). Then `f` is a coordinate projection, or
constantly `false`, or constantly `true`. Every world's integer Theorem E is a special case. -/
theorem theoremE_rat {d : ℤ} (hd : d % 2 = 1) (hd3 : ¬ (3:ℤ) ∣ d) {w : ℕ}
    (f : (Fin w → Bool) → Bool)
    (H : ∀ n : ℤ, 0 < n → ∃ r : ℚ, ¬ 2 ∣ r.den ∧ ¬ 3 ∣ r.den ∧
      ∀ i : ℕ, f (fun t => par ((T d)^[i + t] n)) = parQ ((TQ d)^[i] r)) :
    (∃ j : Fin w, ∀ u, f u = u j) ∨ (∀ u, f u = false) ∨ (∀ u, f u = true) := by
  apply theoremE_loc hd hd3 f
  intro n hn
  obtain ⟨r, hr2, hr3, hr⟩ := H n hn
  refine ⟨r.den, r.num, by omega, by omega, fun i => ?_⟩
  rw [hr i, parQ_TQ_iter hd r hr2 i]

theorem theoremE_rat_iff {d : ℤ} (hd : d % 2 = 1) (hd3 : ¬ (3:ℤ) ∣ d) {w : ℕ}
    (f : (Fin w → Bool) → Bool) :
    (∀ n : ℤ, 0 < n → ∃ r : ℚ, ¬ 2 ∣ r.den ∧ ¬ 3 ∣ r.den ∧
      ∀ i : ℕ, f (fun t => par ((T d)^[i + t] n)) = parQ ((TQ d)^[i] r)) ↔
    (∃ j : Fin w, ∀ u, f u = u j) ∨ (∀ u, f u = false) ∨ (∀ u, f u = true) := by
  refine ⟨theoremE_rat hd hd3 f, fun h n hn => ?_⟩
  obtain ⟨m, hm⟩ := theoremE_world_converse hd f h n hn
  refine ⟨m, by simp, by simp, fun i => ?_⟩
  rw [hm i, parQ_TQ_iter hd _ (by simp) i]
  simp

end CollatzConjecture.Ceiling.IntegralBlockCodesWorlds
