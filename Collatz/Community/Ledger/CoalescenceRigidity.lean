import Mathlib

/-!
# Coalescence rigidity and ray swaps for the shortcut Collatz map

`T x = x / 2` (x even), `T x = (3x+1)/2` (x odd).  For odd `u` the *coalescence ray*
is `v u 0 = u`, `v u (r+1) = 4 * v u r + 1`, so `3 * v u r + 1 = 4^r (3u+1)`.

Contents.
* Item 1: ray algebra.  `T (v u r) = 4^r * T u`, `T^[2r+1] (v u r) = T u`,
  the two-step drop, `v u r ≡ 5 (mod 8)` for `r ≥ 1`, and the reverse four-step drop.
* Item 2: rigidity.  A map with the even rule, `4 ∣ V (4u+1)` and the coalescence identity
  `(C) V^3 (4u+1) = V u` satisfies `V (v u r) = 4^r V u`.  If also `|V y - T y| = o(y)`,
  then `V = T`.
* Item 3: ray swaps.  For odd `a ≠ b` with `a, b ≢ 5 (mod 8)`, exchanging the two rays
  gives a map `swap a b` with the following properties.
  - It satisfies `(C)` for every odd `u`, the even rule, and the mod-3 rule.
  - It obeys the exact error identity `2(3a+1)|swap y - T y| = 3|b-a|(3y+1)` on `ray a`.
  - It closes a cycle whenever the `T`-orbit of `b` reaches `a` while staying off both rays.
  The hypothesis `≢ 5 (mod 8)` is necessary: if `a ≡ b ≡ 5 (mod 8)`, then `(C)` fails at
  `u = (b-1)/4`.
* Instances.  `(265,313)` gives the 5-cycle `235 → 353 → 530 → 265 → 470 → 235`.
  `(433,425)` gives a 19-cycle with relative error at most `12/425`.
-/

namespace CoalescenceRigidity

/-- The shortcut Collatz map. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem T_even (x : ℕ) : T (2 * x) = x := by
  unfold T; rw [if_pos (by omega)]; omega

theorem T_of_even {x : ℕ} (h : x % 2 = 0) : T x = x / 2 := by
  unfold T; rw [if_pos h]

theorem T_of_odd {x : ℕ} (h : x % 2 = 1) : T x = (3 * x + 1) / 2 := by
  unfold T; rw [if_neg (by omega)]

theorem two_mul_T_of_odd {x : ℕ} (h : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  rw [T_of_odd h]; omega

/-- `T` of an odd number is `≡ 2 (mod 3)`. -/
theorem T_odd_mod3 {x : ℕ} (h : x % 2 = 1) : T x % 3 = 2 := by
  rw [T_of_odd h]; omega

theorem T_iter_pow_two (k y : ℕ) : T^[k] (2 ^ k * y) = y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ k) 2, mul_assoc, T_even, ih]

/-! ## Item 1: the coalescence ray -/

/-- The coalescence ray of `u`: `v u 0 = u`, `v u (r+1) = 4 v u r + 1`. -/
def v (u : ℕ) : ℕ → ℕ
  | 0 => u
  | r + 1 => 4 * v u r + 1

@[simp] theorem v_zero (u : ℕ) : v u 0 = u := rfl
theorem v_succ (u r : ℕ) : v u (r + 1) = 4 * v u r + 1 := rfl

/-- Closed form: `3 v_r(u) + 1 = 4^r (3u+1)`. -/
theorem v_closed (u r : ℕ) : 3 * v u r + 1 = 4 ^ r * (3 * u + 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [v_succ, pow_succ]; linarith

theorem v_odd {u : ℕ} (hu : u % 2 = 1) (r : ℕ) : v u r % 2 = 1 := by
  cases r with
  | zero => simpa using hu
  | succ r => rw [v_succ]; omega

theorem v_mod8 {u : ℕ} (hu : u % 2 = 1) (r : ℕ) : v u (r + 1) % 8 = 5 := by
  rw [v_succ]; have := v_odd hu r; omega

theorem v_lt_succ (u r : ℕ) : v u r < v u (r + 1) := by rw [v_succ]; omega

theorem v_strictMono (u : ℕ) : StrictMono (v u) := strictMono_nat_of_lt_succ (v_lt_succ u)

theorem le_v (u r : ℕ) : u ≤ v u r := by
  simpa using (v_strictMono u).monotone (Nat.zero_le r)

theorem pow_mul_le_v (u r : ℕ) : 4 ^ r * u ≤ v u r := by
  have h := v_closed u r
  have : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

/-- `T (v_r(u)) = 4^r T(u)` for odd `u`. -/
theorem T_v (u : ℕ) (hu : u % 2 = 1) (r : ℕ) : T (v u r) = 4 ^ r * T u := by
  have h1 := two_mul_T_of_odd (v_odd hu r)
  have h2 := two_mul_T_of_odd hu
  have h3 := v_closed u r
  have : 2 * T (v u r) = 2 * (4 ^ r * T u) := by rw [h1, h3, ← h2]; ring
  omega

/-- Exact coalescence: `T^[2r+1] (v_r(u)) = T u`. -/
theorem T_iter_coalescence (u : ℕ) (hu : u % 2 = 1) (r : ℕ) :
    T^[2 * r + 1] (v u r) = T u := by
  rw [Function.iterate_succ_apply, T_v u hu, show (4 : ℕ) ^ r = 2 ^ (2 * r) by
    rw [pow_mul]; norm_num, T_iter_pow_two]

/-- Two-step drop: `T^2 (v_{r+1}(u)) = 3 v_r(u) + 1 < v_{r+1}(u)`. -/
theorem v_two_step_drop (u : ℕ) (hu : u % 2 = 1) (r : ℕ) :
    T (T (v u (r + 1))) = 3 * v u r + 1 ∧ 3 * v u r + 1 < v u (r + 1) := by
  refine ⟨?_, ?_⟩
  · rw [T_v u hu, pow_succ, v_closed, ← two_mul_T_of_odd hu,
      show 4 ^ r * 4 * T u = 2 * (2 * (4 ^ r * T u)) by ring, T_even]
    ring
  · rw [v_succ]; have := v_odd hu r; omega

/-- Reverse coalescence: if `u` is odd and `u ≡ 1 (mod 3)`, then `m = (8u+1)/3` is a
start `≡ 3 (mod 4)` with `T m = 4u+1` and `T^4 m = T u < m`. -/
theorem reverse_coalescence (u m : ℕ) (hu : u % 2 = 1) (hu3 : u % 3 = 1)
    (hm : 3 * m = 8 * u + 1) :
    m % 4 = 3 ∧ T m = 4 * u + 1 ∧ T^[4] m = T u ∧ T u < m := by
  have hmo : m % 2 = 1 := by omega
  have h1 : T m = 4 * u + 1 := by rw [T_of_odd hmo]; omega
  have h2 : T (4 * u + 1) = 2 * (3 * u + 1) := by rw [T_of_odd (by omega)]; omega
  have h3 : T (3 * u + 1) = T u := by rw [T_of_even (by omega), T_of_odd hu]
  refine ⟨by omega, h1, ?_, ?_⟩
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rw [h1, h2, T_even, h3]
  · rw [T_of_odd hu]; omega

/-! ## Item 2: rigidity of `(C)` -/

section Rigidity

variable (V : ℕ → ℕ) (heven : ∀ x, V (2 * x) = x)
  (hdiv : ∀ u, u % 2 = 1 → 4 ∣ V (4 * u + 1))
  (hC : ∀ u, u % 2 = 1 → V (V (V (4 * u + 1))) = V u)
include heven hdiv hC

theorem V_four_mul (u : ℕ) (hu : u % 2 = 1) : V (4 * u + 1) = 4 * V u := by
  obtain ⟨k, hk⟩ := hdiv u hu
  have := hC u hu
  rw [hk, show 4 * k = 2 * (2 * k) by ring, heven, heven] at this
  rw [hk, this]

theorem V_ray (u : ℕ) (hu : u % 2 = 1) (r : ℕ) : V (v u r) = 4 ^ r * V u := by
  induction r with
  | zero => simp
  | succ r ih => rw [v_succ, V_four_mul V heven hdiv hC _ (v_odd hu r), ih, pow_succ]; ring

theorem V_ray_dev (u : ℕ) (hu : u % 2 = 1) (r : ℕ) :
    (V (v u r) : ℤ) - T (v u r) = 4 ^ r * ((V u : ℤ) - T u) := by
  rw [V_ray V heven hdiv hC u hu, T_v u hu]; push_cast; ring

/-- **Rigidity.** Under the even rule, `4 ∣ V(4u+1)` and `(C)`, a sublinear deviation
`|V y - T y| = o(y)` forces `V = T`. -/
theorem eq_T_of_sublinear
    (hsub : ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ, ∀ y ≥ Y, |(V y : ℝ) - T y| ≤ ε * y) : V = T := by
  funext x
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · rw [heven, T_even]
  · set u := 2 * k + 1
    have hu : u % 2 = 1 := by omega
    by_contra hne
    obtain ⟨Y, hY⟩ := hsub (1 / (2 * ((u : ℝ) + 1))) (by positivity)
    have hvY : Y ≤ v u Y := by
      have h1 : Y < 4 ^ Y := Nat.lt_pow_self (by norm_num)
      have h2 := pow_mul_le_v u Y
      have h3 : 4 ^ Y ≤ 4 ^ Y * u := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hb := hY _ hvY
    have hdev : ((V (v u Y) : ℝ) - T (v u Y)) = 4 ^ Y * ((V u : ℝ) - T u) := by
      exact_mod_cast V_ray_dev V heven hdiv hC u hu Y
    have hd : (1 : ℝ) ≤ |(V u : ℝ) - T u| := by
      have : (V u : ℤ) - T u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      have h1 : (1 : ℤ) ≤ |(V u : ℤ) - T u| := Int.one_le_abs this
      exact_mod_cast h1
    have hcl : (3 * (v u Y : ℝ) + 1) = 4 ^ Y * (3 * u + 1) := by exact_mod_cast v_closed u Y
    rw [hdev, abs_mul, abs_of_pos (by positivity)] at hb
    have h4 : (0 : ℝ) < 4 ^ Y := by positivity
    have hvle : (v u Y : ℝ) ≤ 4 ^ Y * (u + 1) := by nlinarith
    have : (1 / (2 * ((u : ℝ) + 1))) * (v u Y) ≤ 4 ^ Y / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith

end Rigidity

/-! ## Item 3: ray swaps -/

/-- `y` lies on the coalescence ray of `a`. -/
def OnRay (a y : ℕ) : Prop := ∃ r, v a r = y

theorem not_onRay {a y : ℕ} (ha : a % 2 = 1) (hne : y ≠ a) (h8 : y % 8 ≠ 5) : ¬ OnRay a y := by
  rintro ⟨r, rfl⟩
  cases r with
  | zero => exact hne rfl
  | succ r => exact h8 (v_mod8 ha r)

/-- One step of the ray test: a point `≡ 5 (mod 8)` other than `a` is on `ray a` only if
`(y-1)/4` is. -/
theorem not_onRay' {a y : ℕ} (ha : a % 2 = 1) (hne : y ≠ a)
    (h : y % 8 = 5 → ¬ OnRay a ((y - 1) / 4)) : ¬ OnRay a y := by
  rintro ⟨r, rfl⟩
  cases r with
  | zero => exact hne rfl
  | succ r => exact h (v_mod8 ha r) ⟨r, by rw [v_succ]; omega⟩

theorem not_onRay_of_even {a y : ℕ} (ha : a % 2 = 1) (hy : y % 2 = 0) : ¬ OnRay a y := by
  rintro ⟨r, rfl⟩; have := v_odd ha r; omega

/-- Rays of distinct odd starts `≢ 5 (mod 8)` are disjoint. -/
theorem ray_disjoint {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (ha8 : a % 8 ≠ 5)
    (hb8 : b % 8 ≠ 5) (hab : a ≠ b) : ∀ r s, v a r ≠ v b s := by
  intro r
  induction r with
  | zero =>
    intro s; cases s with
    | zero => simpa using hab
    | succ s => have := v_mod8 hb s; simp only [v_zero]; omega
  | succ r ih =>
    intro s; cases s with
    | zero => have := v_mod8 ha r; simp only [v_zero]; omega
    | succ s => rw [v_succ, v_succ]; have := ih s; omega

open Classical in
/-- Swap the outputs of `T` along the rays of `a` and `b`. -/
noncomputable def swap (a b y : ℕ) : ℕ :=
  if h : OnRay a y then T (v b (Nat.find h))
  else if h' : OnRay b y then T (v a (Nat.find h')) else T y

section Swap

variable {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (ha8 : a % 8 ≠ 5) (hb8 : b % 8 ≠ 5)
  (hab : a ≠ b)

theorem find_eq {a y r : ℕ} (h : OnRay a y) (hr : v a r = y) : Nat.find h = r :=
  (v_strictMono a).injective ((Nat.find_spec h).trans hr.symm)

include ha hb ha8 hb8 hab in
theorem swap_on_a (r : ℕ) : swap a b (v a r) = T (v b r) := by
  have h : OnRay a (v a r) := ⟨r, rfl⟩
  unfold swap; rw [dif_pos h, find_eq h rfl]

include ha hb ha8 hb8 hab in
theorem swap_on_b (s : ℕ) : swap a b (v b s) = T (v a s) := by
  have hn : ¬ OnRay a (v b s) := by
    rintro ⟨r, hr⟩; exact ray_disjoint ha hb ha8 hb8 hab r s hr
  have h : OnRay b (v b s) := ⟨s, rfl⟩
  unfold swap; rw [dif_neg hn, dif_pos h, find_eq h rfl]

theorem swap_off {y : ℕ} (h1 : ¬ OnRay a y) (h2 : ¬ OnRay b y) : swap a b y = T y := by
  unfold swap; rw [dif_neg h1, dif_neg h2]

include ha hb in
theorem swap_of_even {y : ℕ} (hy : y % 2 = 0) : swap a b y = T y :=
  swap_off (not_onRay_of_even ha hy) (not_onRay_of_even hb hy)

include ha hb in
/-- Even rule. -/
theorem swap_even (x : ℕ) : swap a b (2 * x) = x := by
  rw [swap_of_even ha hb (by omega), T_even]

include ha hb in
/-- Mod-3 rule: `swap (2x+1) ≡ 2 (mod 3)`. -/
theorem swap_odd_mod3 (x : ℕ) : swap a b (2 * x + 1) % 3 = 2 := by
  unfold swap
  split_ifs with h h'
  · exact T_odd_mod3 (v_odd hb _)
  · exact T_odd_mod3 (v_odd ha _)
  · exact T_odd_mod3 (by omega)

include ha hb ha8 hb8 hab in
/-- **`(C)` holds everywhere** for the ray swap. -/
theorem swap_C (u : ℕ) (hu : u % 2 = 1) :
    swap a b (swap a b (swap a b (4 * u + 1))) = swap a b u := by
  have key : ∀ X, swap a b (swap a b (4 * X)) = X := fun X => by
    rw [show 4 * X = 2 * (2 * X) by ring, swap_even ha hb, swap_even ha hb]
  by_cases hA : OnRay a (4 * u + 1)
  · obtain ⟨r, hr⟩ := hA
    cases r with
    | zero => exfalso; simp only [v_zero] at hr; omega
    | succ r =>
      have hur : u = v a r := by rw [v_succ] at hr; omega
      rw [← hr, swap_on_a ha hb ha8 hb8 hab, T_v b hb, pow_succ,
        show 4 ^ r * 4 * T b = 4 * (4 ^ r * T b) by ring, key, hur,
        swap_on_a ha hb ha8 hb8 hab, T_v b hb]
  by_cases hB : OnRay b (4 * u + 1)
  · obtain ⟨r, hr⟩ := hB
    cases r with
    | zero => exfalso; simp only [v_zero] at hr; omega
    | succ r =>
      have hur : u = v b r := by rw [v_succ] at hr; omega
      rw [← hr, swap_on_b ha hb ha8 hb8 hab, T_v a ha, pow_succ,
        show 4 ^ r * 4 * T a = 4 * (4 ^ r * T a) by ring, key, hur,
        swap_on_b ha hb ha8 hb8 hab, T_v a ha]
  have huA : ¬ OnRay a u := fun ⟨r, hr⟩ => hA ⟨r + 1, by rw [v_succ, hr]⟩
  have huB : ¬ OnRay b u := fun ⟨r, hr⟩ => hB ⟨r + 1, by rw [v_succ, hr]⟩
  rw [swap_off hA hB, swap_off huA huB, T_of_odd (by omega),
    show (3 * (4 * u + 1) + 1) / 2 = 2 * (3 * u + 1) by omega, swap_even ha hb,
    swap_of_even ha hb (by omega), T_of_even (by omega), T_of_odd hu]

include ha hb ha8 hb8 hab in
/-- Exact deviation on `ray a`: `2(3a+1)|swap y - T y| = 3|b-a|(3y+1)`. -/
theorem swap_dev_ray_a (r : ℕ) :
    2 * (3 * (a : ℤ) + 1) * |(swap a b (v a r) : ℤ) - T (v a r)|
      = 3 * |(b : ℤ) - a| * (3 * v a r + 1) := by
  rw [swap_on_a ha hb ha8 hb8 hab, T_v b hb, T_v a ha]
  have e1 : (2 * T b : ℤ) = 3 * b + 1 := by exact_mod_cast two_mul_T_of_odd hb
  have e2 : (2 * T a : ℤ) = 3 * a + 1 := by exact_mod_cast two_mul_T_of_odd ha
  have e3 : (3 * v a r + 1 : ℤ) = 4 ^ r * (3 * a + 1) := by exact_mod_cast v_closed a r
  have : ((4 ^ r * T b : ℕ) : ℤ) - ((4 ^ r * T a : ℕ) : ℤ) = 4 ^ r * ((T b : ℤ) - T a) := by
    push_cast; ring
  rw [this, e3, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 4 ^ r)]
  have : |(T b : ℤ) - T a| * 2 = 3 * |(b : ℤ) - a| := by
    rw [← abs_two, ← abs_mul, show ((T b : ℤ) - T a) * 2 = 3 * (b - a) by linarith,
      abs_mul]; norm_num
  have h0 : (0 : ℤ) ≤ 3 * a + 1 := by positivity
  nlinarith [abs_nonneg ((T b : ℤ) - T a)]

include ha hb ha8 hb8 hab in
/-- Uniform relative error: `2 min(a,b) |swap y - T y| ≤ 3 |b - a| y` for every `y`. -/
theorem swap_rel_error (y : ℕ) :
    2 * (min a b : ℤ) * |(swap a b y : ℤ) - T y| ≤ 3 * |(b : ℤ) - a| * y := by
  have gen : ∀ {c d : ℕ}, c % 2 = 1 → d % 2 = 1 → ∀ r,
      swap a b (v c r) = T (v d r) → min a b ≤ c →
      2 * (min a b : ℤ) * |(swap a b (v c r) : ℤ) - T (v c r)| ≤ 3 * |(d : ℤ) - c| * v c r := by
    intro c d hc hd r hs hm
    rw [hs, T_v d hd, T_v c hc]
    have e1 : (2 * T d : ℤ) = 3 * d + 1 := by exact_mod_cast two_mul_T_of_odd hd
    have e2 : (2 * T c : ℤ) = 3 * c + 1 := by exact_mod_cast two_mul_T_of_odd hc
    have e4 : ((4 ^ r * c : ℕ) : ℤ) ≤ v c r := by exact_mod_cast pow_mul_le_v c r
    have : ((4 ^ r * T d : ℕ) : ℤ) - ((4 ^ r * T c : ℕ) : ℤ) = 4 ^ r * ((T d : ℤ) - T c) := by
      push_cast; ring
    rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 4 ^ r)]
    have h2 : |(T d : ℤ) - T c| * 2 = 3 * |(d : ℤ) - c| := by
      rw [← abs_two, ← abs_mul, show ((T d : ℤ) - T c) * 2 = 3 * (d - c) by linarith,
        abs_mul]; norm_num
    push_cast at e4
    have hm' : (min a b : ℤ) ≤ c := by exact_mod_cast hm
    have h4 : (0 : ℤ) < 4 ^ r := by positivity
    have hmn : (0 : ℤ) ≤ (min a b : ℤ) := by positivity
    nlinarith [abs_nonneg ((d : ℤ) - c), mul_le_mul_of_nonneg_left hm' h4.le,
      mul_nonneg (abs_nonneg ((d : ℤ) - c)) h4.le]
  by_cases hA : OnRay a y
  · obtain ⟨r, rfl⟩ := hA
    exact gen ha hb r (swap_on_a ha hb ha8 hb8 hab r) (min_le_left _ _)
  by_cases hB : OnRay b y
  · obtain ⟨r, rfl⟩ := hB
    have := gen hb ha r (swap_on_b ha hb ha8 hb8 hab r) (min_le_right _ _)
    rwa [abs_sub_comm (a : ℤ) (b : ℤ)] at this
  rw [swap_off hA hB, sub_self, abs_zero, mul_zero]; positivity

include ha hb ha8 hb8 hab in
/-- **Cycle planting.** If `T^[M+1] b = a` and the intermediate points `T^[j] b`
(`1 ≤ j ≤ M`) avoid both rays, then `T b` is periodic for `swap a b` with period
dividing `M+1`. -/
theorem swap_cycle (M : ℕ) (horb : T^[M + 1] b = a)
    (hoff : ∀ j, 1 ≤ j → j ≤ M → ¬ OnRay a (T^[j] b) ∧ ¬ OnRay b (T^[j] b)) :
    (swap a b)^[M + 1] (T b) = T b := by
  have step : ∀ j, j ≤ M → (swap a b)^[j] (T b) = T^[j + 1] b := by
    intro j
    induction j with
    | zero => intro; simp
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply' T (j + 1)]
      obtain ⟨h1, h2⟩ := hoff (j + 1) (by omega) hj
      exact swap_off h1 h2
  rw [Function.iterate_succ_apply', step M le_rfl, horb]
  simpa using swap_on_a ha hb ha8 hb8 hab 0

end Swap

/-- **The mod-8 hypothesis is necessary.** If `a ≡ b ≡ 5 (mod 8)`, `a ≠ b`, and the two
rays are disjoint, then `(C)` fails for the ray swap at the odd number `u = (b-1)/4`. -/
theorem swap_C_fails_mod8_five {a b : ℕ} (ha8 : a % 8 = 5) (hb8 : b % 8 = 5) (hab : a ≠ b)
    (hdisj : ∀ r s, v a r ≠ v b s) :
    swap a b (swap a b (swap a b (4 * ((b - 1) / 4) + 1))) ≠ swap a b ((b - 1) / 4) := by
  have ha : a % 2 = 1 := by omega
  have hb : b % 2 = 1 := by omega
  set u := (b - 1) / 4 with hu
  have hbu : 4 * u + 1 = b := by omega
  have hbB : swap a b b = T a := by
    have hn : ¬ OnRay a (v b 0) := by rintro ⟨r, hr⟩; exact hdisj r 0 hr
    have h : OnRay b (v b 0) := ⟨0, rfl⟩
    have := (show swap a b (v b 0) = T (v a 0) by
      unfold swap; rw [dif_neg hn, dif_pos h, find_eq h rfl])
    simpa using this
  have huA : ¬ OnRay a u := by
    rintro ⟨r, hr⟩; exact hdisj (r + 1) 0 (by rw [v_succ, hr, v_zero, hbu])
  have huB : ¬ OnRay b u := by
    rintro ⟨r, hr⟩; have := le_v b r; omega
  have e1 : swap a b (4 * u + 1) = 2 * (2 * ((3 * a + 1) / 8)) := by
    rw [hbu, hbB, T_of_odd ha]; omega
  have e4 : swap a b u = (3 * u + 1) / 2 := by
    rw [swap_off huA huB, T_of_odd (show u % 2 = 1 by omega)]
  rw [e1, swap_even ha hb, swap_even ha hb, e4]
  omega

/-- A forward word that starts odd, even, even (`O E E`) forces `b ≡ 5 (mod 8)`. -/
theorem mod8_five_of_OEE {b : ℕ} (hb : b % 2 = 1) (h1 : T b % 2 = 0) (h2 : T (T b) % 2 = 0) :
    b % 8 = 5 := by
  rw [T_of_odd hb] at h1 h2; rw [T_of_even h1] at h2; omega

/-! ## Instances -/

/-- `(265, 313)`: the swap plants the 5-cycle `235 → 353 → 530 → 265 → 470 → 235`. -/
theorem cycle_265_313 :
    swap 265 313 235 = 353 ∧ swap 265 313 353 = 530 ∧ swap 265 313 530 = 265 ∧
    swap 265 313 265 = 470 ∧ swap 265 313 470 = 235 := by
  have ha : (265 : ℕ) % 2 = 1 := by decide
  have hb : (313 : ℕ) % 2 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [swap_off (not_onRay ha (by decide) (by decide)) (not_onRay hb (by decide) (by decide))]
    decide
  · rw [swap_off (not_onRay ha (by decide) (by decide)) (not_onRay hb (by decide) (by decide))]
    decide
  · rw [swap_of_even ha hb (by decide)]; decide
  · have := swap_on_a ha hb (by decide) (by decide) (by decide) 0
    simp only [v_zero] at this; rw [this]; decide
  · rw [swap_of_even ha hb (by decide)]; decide

theorem swap_C_265_313 (u : ℕ) (hu : u % 2 = 1) :
    swap 265 313 (swap 265 313 (swap 265 313 (4 * u + 1))) = swap 265 313 u :=
  swap_C (by decide) (by decide) (by decide) (by decide) (by decide) u hu

/-- `(433, 425)`: `T^[19] 425 = 433` and the orbit avoids both rays, so the swap has a
19-periodic point `T 425 = 638`.  Its relative error is uniformly at most `12/425`. -/
theorem cycle_433_425 : (swap 433 425)^[19] 638 = 638 := by
  have ha : (433 : ℕ) % 2 = 1 := by decide
  have hb : (425 : ℕ) % 2 = 1 := by decide
  have := swap_cycle ha hb (by decide) (by decide) (by decide) 18 (by decide) (by
    intro j h1 h2
    interval_cases j <;>
      first
      | exact ⟨not_onRay ha (by decide) (by decide), not_onRay hb (by decide) (by decide)⟩
      | exact ⟨not_onRay' ha (by decide) (fun _ => not_onRay ha (by decide) (by decide)),
          not_onRay' hb (by decide) (fun _ => not_onRay hb (by decide) (by decide))⟩)
  simpa [T] using this

theorem rel_error_433_425 (y : ℕ) :
    425 * |(swap 433 425 y : ℤ) - T y| ≤ 12 * y := by
  have := swap_rel_error (a := 433) (b := 425) (by decide) (by decide) (by decide) (by decide)
    (by decide) y
  norm_num at this
  linarith

end CoalescenceRigidity
