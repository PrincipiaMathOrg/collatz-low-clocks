namespace PairCoalescenceTiles

def T (n : Nat) : Nat := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

def iter : Nat -> Nat -> Nat
  | 0, n => n
  | m + 1, n => T (iter m n)

theorem pow_succ' (a k : Nat) : a ^ (k + 1) = a * a ^ k := by
  rw [show a ^ (k + 1) = a ^ k * a from rfl, Nat.mul_comm]

theorem iter_succ' (m n : Nat) : iter (m + 1) n = iter m (T n) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => show T (iter (m + 1) n) = T (iter m (T n)); rw [ih]

theorem iter_add (a b n : Nat) : iter (a + b) n = iter b (iter a n) := by
  induction b generalizing n with
  | zero => simp [iter]
  | succ b ih =>
      have h : a + (b + 1) = (a + b) + 1 := by omega
      rw [h]
      show T (iter (a + b) n) = T (iter b (iter a n))
      rw [ih]

theorem t_even {n : Nat} (h : n % 2 = 0) : T n = n / 2 := by
  unfold T; split <;> omega

theorem t_odd {n : Nat} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T; split <;> omega

/-- Odd run: pair (y, 3y+2) with y+1 = 2^k * B stays in that form for k clocks. -/
theorem odd_run (k B : Nat) (hB : 1 <= B) :
    iter k (2 ^ k * B - 1) = 3 ^ k * B - 1 ∧
    iter k (3 * (2 ^ k * B - 1) + 2) = 3 * (3 ^ k * B - 1) + 2 := by
  induction k generalizing B with
  | zero => simp [iter]
  | succ k ih =>
      have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
      have hpos : 1 <= 2 ^ k * B := by
        have : 1 <= 2 ^ k := Nat.one_le_two_pow
        calc 1 <= 2 ^ k := this
          _ <= 2 ^ k * B := Nat.le_mul_of_pos_right _ hB
      have step1 : T (2 ^ (k + 1) * B - 1) = 2 ^ k * (3 * B) - 1 := by
        rw [hpow2]
        have assoc : 2 * 2 ^ k * B = 2 * (2 ^ k * B) := Nat.mul_assoc _ _ _
        have hodd : (2 * 2 ^ k * B - 1) % 2 = 1 := by omega
        have prod : 2 ^ k * (3 * B) = 3 * (2 ^ k * B) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc]
        rw [t_odd hodd]; omega
      have step2 : T (3 * (2 ^ (k + 1) * B - 1) + 2) = 3 * (2 ^ k * (3 * B) - 1) + 2 := by
        rw [hpow2]
        have assoc : 2 * 2 ^ k * B = 2 * (2 ^ k * B) := Nat.mul_assoc _ _ _
        have hodd : (3 * (2 * 2 ^ k * B - 1) + 2) % 2 = 1 := by omega
        have prod : 2 ^ k * (3 * B) = 3 * (2 ^ k * B) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc]
        rw [t_odd hodd]; omega
      obtain ⟨ih1, ih2⟩ := ih (3 * B) (by omega)
      constructor
      · rw [iter_succ', step1, ih1, hpow3]
        have : 3 ^ k * (3 * B) = 3 * 3 ^ k * B := by
          rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
        omega
      · rw [iter_succ', step2, ih2, hpow3]
        have h3pos : 1 <= 3 ^ k * B := by
          have : 1 <= 3 ^ k := Nat.one_le_pow k 3 (by omega)
          calc 1 <= 3 ^ k := this
            _ <= 3 ^ k * B := Nat.le_mul_of_pos_right _ hB
        have : 3 ^ k * (3 * B) = 3 * 3 ^ k * B := by
          rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
        omega

theorem nine_pow_mod4 (j : Nat) : 9 ^ j % 4 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [pow_succ']
      have : (9 * 9 ^ j) % 4 = ((9 % 4) * (9 ^ j % 4)) % 4 := Nat.mul_mod _ _ _
      omega

/-- Final two clocks from (Y, 3Y+2) with Y = 2 mod 4 coalesce. -/
theorem final_two (Y : Nat) (hY : Y % 4 = 2) :
    iter 2 Y = iter 2 (3 * Y + 2) ∧ 4 * iter 2 Y = 3 * Y + 2 := by
  have h1 : T Y = Y / 2 := t_even (by omega)
  have h2 : T (3 * Y + 2) = (3 * Y + 2) / 2 := t_even (by omega)
  have h3 : T (Y / 2) = (3 * (Y / 2) + 1) / 2 := t_odd (by omega)
  have h4 : T ((3 * Y + 2) / 2) = ((3 * Y + 2) / 2) / 2 := t_even (by omega)
  constructor
  · show T (T Y) = T (T (3 * Y + 2)); rw [h1, h2, h3, h4]; omega
  · show 4 * T (T Y) = 3 * Y + 2; rw [h1, h3]; omega

/-- Core coalescence: x = 2*(2^k*w - 1), (3^k*w) % 4 = 3, coalesces in k+3 clocks.
    Endpoint satisfies 4*endpoint = 3^(k+1)*w - 1 (slope 3^(k+1) in w). -/
theorem coalesce_core (k w : Nat) (hw : 1 <= w) (hmod : (3 ^ k * w) % 4 = 3) :
    iter (k + 3) (2 * (2 ^ k * w - 1)) = iter (k + 3) (2 * (2 ^ k * w - 1) + 1) ∧
    4 * iter (k + 3) (2 * (2 ^ k * w - 1)) = 3 ^ (k + 1) * w - 1 := by
  have hpos : 1 <= 2 ^ k * w := by
    calc 1 <= 2 ^ k := Nat.one_le_two_pow
      _ <= 2 ^ k * w := Nat.le_mul_of_pos_right _ hw
  have step_a : T (2 * (2 ^ k * w - 1)) = 2 ^ k * w - 1 := by
    rw [t_even (by omega)]; omega
  have step_b : T (2 * (2 ^ k * w - 1) + 1) = 3 * (2 ^ k * w - 1) + 2 := by
    rw [t_odd (by omega)]; omega
  obtain ⟨run_a, run_b⟩ := odd_run k w hw
  have h3pos0 : 1 <= 3 ^ k * w := by
    calc 1 <= 3 ^ k := Nat.one_le_pow k 3 (by omega)
      _ <= 3 ^ k * w := Nat.le_mul_of_pos_right _ hw
  have hY : (3 ^ k * w - 1) % 4 = 2 := by omega
  obtain ⟨fin_eq, fin_val⟩ := final_two (3 ^ k * w - 1) hY
  have hsplit : k + 3 = (k + 1) + 2 := by omega
  have ea : iter (k + 3) (2 * (2 ^ k * w - 1)) = iter 2 (3 ^ k * w - 1) := by
    rw [hsplit, iter_add, show iter (k + 1) (2 * (2 ^ k * w - 1))
        = iter k (T (2 * (2 ^ k * w - 1))) from iter_succ' k _, step_a, run_a]
  have eb : iter (k + 3) (2 * (2 ^ k * w - 1) + 1) = iter 2 (3 * (3 ^ k * w - 1) + 2) := by
    rw [hsplit, iter_add, show iter (k + 1) (2 * (2 ^ k * w - 1) + 1)
        = iter k (T (2 * (2 ^ k * w - 1) + 1)) from iter_succ' k _, step_b, run_b]
  constructor
  · rw [ea, eb]; exact fin_eq
  · rw [ea, fin_val]
    have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
    have h3pos : 1 <= 3 ^ k * w := by
      calc 1 <= 3 ^ k := Nat.one_le_pow k 3 (by omega)
        _ <= 3 ^ k * w := Nat.le_mul_of_pos_right _ hw
    rw [hpow3]
    have : 3 * 3 ^ k * w = 3 * (3 ^ k * w) := by rw [Nat.mul_assoc]
    omega

/-- Even depth d = 2m+4 (m>=0): r_d = 2^(d-2)-2, x = r_d + 2^d*u coalesces in d clocks,
    4*endpoint = 3^(d-2)*(1+4u) - 1. -/
theorem coalesce_even (m u : Nat) :
    iter (2 * m + 4) ((2 ^ (2 * m + 2) - 2) + 2 ^ (2 * m + 4) * u)
      = iter (2 * m + 4) (((2 ^ (2 * m + 2) - 2) + 2 ^ (2 * m + 4) * u) + 1) ∧
    4 * iter (2 * m + 4) ((2 ^ (2 * m + 2) - 2) + 2 ^ (2 * m + 4) * u)
      = 3 ^ (2 * m + 2) * (1 + 4 * u) - 1 := by
  -- k = d-3 = 2m+1, w = 1+4u
  have hmod : (3 ^ (2 * m + 1) * (1 + 4 * u)) % 4 = 3 := by
    have h9 : 3 ^ (2 * m + 1) = 3 * 9 ^ m := by
      have e1 : 3 ^ (2 * m + 1) = 3 * 3 ^ (2 * m) := by rw [pow_succ']
      have e2 : 3 ^ (2 * m) = 9 ^ m := by rw [Nat.pow_mul]
      rw [e1, e2]
    rw [h9]
    have h9m := nine_pow_mod4 m
    have hprod : (3 * 9 ^ m * (1 + 4 * u)) % 4 = 3 := by
      have e : 3 * 9 ^ m * (1 + 4 * u) = 3 * (9 ^ m) + 4 * (3 * (9 ^ m * u)) := by
        rw [Nat.mul_add, Nat.mul_one]
        have prod2 : 9 ^ m * (4 * u) = 4 * (9 ^ m * u) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (9 ^ m) 4, Nat.mul_assoc]
        have prod : 3 * 9 ^ m * (4 * u) = 4 * (3 * (9 ^ m * u)) := by
          rw [Nat.mul_assoc, prod2]; omega
        omega
      rw [e, Nat.add_mul_mod_self_left]
      obtain ⟨q, hq⟩ : ∃ q, 9 ^ m = 4 * q + 1 := ⟨9 ^ m / 4, by omega⟩
      rw [hq]; omega
    exact hprod
  obtain ⟨h1, h2⟩ := coalesce_core (2 * m + 1) (1 + 4 * u) (by omega) hmod
  have hx : (2 ^ (2 * m + 2) - 2) + 2 ^ (2 * m + 4) * u
      = 2 * (2 ^ (2 * m + 1) * (1 + 4 * u) - 1) := by
    have p1 : 2 ^ (2 * m + 2) = 2 * 2 ^ (2 * m + 1) := by
      have : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [this, pow_succ']
    have p2 : 2 ^ (2 * m + 4) = 8 * 2 ^ (2 * m + 1) := by
      have e : 2 ^ (2 * m + 4) = 2 ^ (2 * m + 1) * 2 ^ 3 := by
        rw [← Nat.pow_add]
      omega
    have hpos : 1 <= 2 ^ (2 * m + 1) := Nat.one_le_two_pow
    rw [p1, p2]
    have prod : 8 * 2 ^ (2 * m + 1) * u = 8 * (2 ^ (2 * m + 1) * u) := Nat.mul_assoc _ _ _
    have e : 2 * (2 ^ (2 * m + 1) * (1 + 4 * u) - 1)
        = 2 * 2 ^ (2 * m + 1) + 8 * 2 ^ (2 * m + 1) * u - 2 := by
      rw [Nat.mul_add, Nat.mul_one]
      have : 2 ^ (2 * m + 1) * (4 * u) = 4 * (2 ^ (2 * m + 1) * u) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * m + 1)) 4, Nat.mul_assoc]
      omega
    omega
  have hd : 2 * m + 4 = (2 * m + 1) + 3 := by omega
  rw [hx, hd]
  exact ⟨h1, h2⟩

/-- Odd depth d = 2m+3 (m>=0): r_d = 3*2^(d-2)-2, x = r_d + 2^d*u coalesces in d clocks,
    4*endpoint = 3^(d-2)*(3+4u) - 1. -/
theorem coalesce_odd (m u : Nat) :
    iter (2 * m + 3) ((3 * 2 ^ (2 * m + 1) - 2) + 2 ^ (2 * m + 3) * u)
      = iter (2 * m + 3) (((3 * 2 ^ (2 * m + 1) - 2) + 2 ^ (2 * m + 3) * u) + 1) ∧
    4 * iter (2 * m + 3) ((3 * 2 ^ (2 * m + 1) - 2) + 2 ^ (2 * m + 3) * u)
      = 3 ^ (2 * m + 1) * (3 + 4 * u) - 1 := by
  -- k = d-3 = 2m, w = 3+4u
  have hmod : (3 ^ (2 * m) * (3 + 4 * u)) % 4 = 3 := by
    have e2 : 3 ^ (2 * m) = 9 ^ m := by rw [Nat.pow_mul]
    rw [e2]
    have h9 := nine_pow_mod4 m
    have e : 9 ^ m * (3 + 4 * u) = 3 * 9 ^ m + 4 * (9 ^ m * u) := by
      rw [Nat.mul_add]
      have prod : 9 ^ m * (4 * u) = 4 * (9 ^ m * u) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (9 ^ m) 4, Nat.mul_assoc]
      have comm : 9 ^ m * 3 = 3 * 9 ^ m := Nat.mul_comm _ _
      omega
    rw [e, Nat.add_mul_mod_self_left]
    obtain ⟨q, hq⟩ : ∃ q, 9 ^ m = 4 * q + 1 := ⟨9 ^ m / 4, by omega⟩
    rw [hq]; omega
  obtain ⟨h1, h2⟩ := coalesce_core (2 * m) (3 + 4 * u) (by omega) hmod
  have hx : (3 * 2 ^ (2 * m + 1) - 2) + 2 ^ (2 * m + 3) * u
      = 2 * (2 ^ (2 * m) * (3 + 4 * u) - 1) := by
    have p1 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [pow_succ']
    have p2 : 2 ^ (2 * m + 3) = 8 * 2 ^ (2 * m) := by
      have e : 2 ^ (2 * m + 3) = 2 ^ (2 * m) * 2 ^ 3 := by
        rw [← Nat.pow_add]
      omega
    have hpos : 1 <= 2 ^ (2 * m) := Nat.one_le_two_pow
    rw [p1, p2]
    have prod : 8 * 2 ^ (2 * m) * u = 8 * (2 ^ (2 * m) * u) := Nat.mul_assoc _ _ _
    have e : 2 * (2 ^ (2 * m) * (3 + 4 * u) - 1)
        = 3 * (2 * 2 ^ (2 * m)) + 8 * 2 ^ (2 * m) * u - 2 := by
      rw [Nat.mul_add]
      have t1 : 2 ^ (2 * m) * (4 * u) = 4 * (2 ^ (2 * m) * u) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * m)) 4, Nat.mul_assoc]
      omega
    omega
  have hd : 2 * m + 3 = 2 * m + 3 := rfl
  rw [hx]
  exact ⟨h1, h2⟩

/-- Density / renewal-mass arithmetic: C = 1/4, R = 11/32, M = C/(1-R) = 8/21.
    (Return density added at depths 6-8: 1/64 + 3/128 + 6/256 = 5/128 over R0 = 9/32;
     coalescence tail beyond depth 6 adds 1/64 over C0 = 15/64.) -/
theorem density_arithmetic :
    9 * 8 + 4 + 3 * 2 + 6 = 88 ∧ 88 * 32 = 11 * 256 ∧
    15 + 1 = 16 ∧ 16 * 4 = 64 ∧
    32 - 11 = 21 ∧ 32 * 21 = 8 * (4 * 21) := by
  omega

theorem tile0_a (u : Nat) : iter 6 (48 + 64 * u) = 8 + 9 * u := by
  have s0 : T (48 + 64 * u) = 24 + 32 * u := by unfold T; split <;> omega
  have s1 : T (24 + 32 * u) = 12 + 16 * u := by unfold T; split <;> omega
  have s2 : T (12 + 16 * u) = 6 + 8 * u := by unfold T; split <;> omega
  have s3 : T (6 + 8 * u) = 3 + 4 * u := by unfold T; split <;> omega
  have s4 : T (3 + 4 * u) = 5 + 6 * u := by unfold T; split <;> omega
  have s5 : T (5 + 6 * u) = 8 + 9 * u := by unfold T; split <;> omega
  rw [show iter 6 (48 + 64 * u) = iter 5 (T (48 + 64 * u)) from iter_succ' _ _, s0]
  rw [show iter 5 (24 + 32 * u) = iter 4 (T (24 + 32 * u)) from iter_succ' _ _, s1]
  rw [show iter 4 (12 + 16 * u) = iter 3 (T (12 + 16 * u)) from iter_succ' _ _, s2]
  rw [show iter 3 (6 + 8 * u) = iter 2 (T (6 + 8 * u)) from iter_succ' _ _, s3]
  rw [show iter 2 (3 + 4 * u) = iter 1 (T (3 + 4 * u)) from iter_succ' _ _, s4]
  rw [show iter 1 (5 + 6 * u) = iter 0 (T (5 + 6 * u)) from iter_succ' _ _, s5]
  rfl

theorem tile0_b (u : Nat) : iter 6 (49 + 64 * u) = 7 + 9 * u := by
  have s0 : T (49 + 64 * u) = 74 + 96 * u := by unfold T; split <;> omega
  have s1 : T (74 + 96 * u) = 37 + 48 * u := by unfold T; split <;> omega
  have s2 : T (37 + 48 * u) = 56 + 72 * u := by unfold T; split <;> omega
  have s3 : T (56 + 72 * u) = 28 + 36 * u := by unfold T; split <;> omega
  have s4 : T (28 + 36 * u) = 14 + 18 * u := by unfold T; split <;> omega
  have s5 : T (14 + 18 * u) = 7 + 9 * u := by unfold T; split <;> omega
  rw [show iter 6 (49 + 64 * u) = iter 5 (T (49 + 64 * u)) from iter_succ' _ _, s0]
  rw [show iter 5 (74 + 96 * u) = iter 4 (T (74 + 96 * u)) from iter_succ' _ _, s1]
  rw [show iter 4 (37 + 48 * u) = iter 3 (T (37 + 48 * u)) from iter_succ' _ _, s2]
  rw [show iter 3 (56 + 72 * u) = iter 2 (T (56 + 72 * u)) from iter_succ' _ _, s3]
  rw [show iter 2 (28 + 36 * u) = iter 1 (T (28 + 36 * u)) from iter_succ' _ _, s4]
  rw [show iter 1 (14 + 18 * u) = iter 0 (T (14 + 18 * u)) from iter_succ' _ _, s5]
  rfl

theorem tile0 (u : Nat) : iter 6 (48 + 64 * u) = (7 + 9 * u) + 1 ∧ iter 6 ((48 + 64 * u) + 1) = 7 + 9 * u := by
  constructor
  · have h := tile0_a u
    omega
  · have e : (48 + 64 * u) + 1 = 49 + 64 * u := by omega
    rw [e]; have h := tile0_b u; omega

theorem tile1_a (u : Nat) : iter 7 (74 + 128 * u) = 17 + 27 * u := by
  have s0 : T (74 + 128 * u) = 37 + 64 * u := by unfold T; split <;> omega
  have s1 : T (37 + 64 * u) = 56 + 96 * u := by unfold T; split <;> omega
  have s2 : T (56 + 96 * u) = 28 + 48 * u := by unfold T; split <;> omega
  have s3 : T (28 + 48 * u) = 14 + 24 * u := by unfold T; split <;> omega
  have s4 : T (14 + 24 * u) = 7 + 12 * u := by unfold T; split <;> omega
  have s5 : T (7 + 12 * u) = 11 + 18 * u := by unfold T; split <;> omega
  have s6 : T (11 + 18 * u) = 17 + 27 * u := by unfold T; split <;> omega
  rw [show iter 7 (74 + 128 * u) = iter 6 (T (74 + 128 * u)) from iter_succ' _ _, s0]
  rw [show iter 6 (37 + 64 * u) = iter 5 (T (37 + 64 * u)) from iter_succ' _ _, s1]
  rw [show iter 5 (56 + 96 * u) = iter 4 (T (56 + 96 * u)) from iter_succ' _ _, s2]
  rw [show iter 4 (28 + 48 * u) = iter 3 (T (28 + 48 * u)) from iter_succ' _ _, s3]
  rw [show iter 3 (14 + 24 * u) = iter 2 (T (14 + 24 * u)) from iter_succ' _ _, s4]
  rw [show iter 2 (7 + 12 * u) = iter 1 (T (7 + 12 * u)) from iter_succ' _ _, s5]
  rw [show iter 1 (11 + 18 * u) = iter 0 (T (11 + 18 * u)) from iter_succ' _ _, s6]
  rfl

theorem tile1_b (u : Nat) : iter 7 (75 + 128 * u) = 16 + 27 * u := by
  have s0 : T (75 + 128 * u) = 113 + 192 * u := by unfold T; split <;> omega
  have s1 : T (113 + 192 * u) = 170 + 288 * u := by unfold T; split <;> omega
  have s2 : T (170 + 288 * u) = 85 + 144 * u := by unfold T; split <;> omega
  have s3 : T (85 + 144 * u) = 128 + 216 * u := by unfold T; split <;> omega
  have s4 : T (128 + 216 * u) = 64 + 108 * u := by unfold T; split <;> omega
  have s5 : T (64 + 108 * u) = 32 + 54 * u := by unfold T; split <;> omega
  have s6 : T (32 + 54 * u) = 16 + 27 * u := by unfold T; split <;> omega
  rw [show iter 7 (75 + 128 * u) = iter 6 (T (75 + 128 * u)) from iter_succ' _ _, s0]
  rw [show iter 6 (113 + 192 * u) = iter 5 (T (113 + 192 * u)) from iter_succ' _ _, s1]
  rw [show iter 5 (170 + 288 * u) = iter 4 (T (170 + 288 * u)) from iter_succ' _ _, s2]
  rw [show iter 4 (85 + 144 * u) = iter 3 (T (85 + 144 * u)) from iter_succ' _ _, s3]
  rw [show iter 3 (128 + 216 * u) = iter 2 (T (128 + 216 * u)) from iter_succ' _ _, s4]
  rw [show iter 2 (64 + 108 * u) = iter 1 (T (64 + 108 * u)) from iter_succ' _ _, s5]
  rw [show iter 1 (32 + 54 * u) = iter 0 (T (32 + 54 * u)) from iter_succ' _ _, s6]
  rfl

theorem tile1 (u : Nat) : iter 7 (74 + 128 * u) = (16 + 27 * u) + 1 ∧ iter 7 ((74 + 128 * u) + 1) = 16 + 27 * u := by
  constructor
  · have h := tile1_a u
    omega
  · have e : (74 + 128 * u) + 1 = 75 + 128 * u := by omega
    rw [e]; have h := tile1_b u; omega

theorem tile2_a (u : Nat) : iter 7 (75 + 128 * u) = 16 + 27 * u := by
  have s0 : T (75 + 128 * u) = 113 + 192 * u := by unfold T; split <;> omega
  have s1 : T (113 + 192 * u) = 170 + 288 * u := by unfold T; split <;> omega
  have s2 : T (170 + 288 * u) = 85 + 144 * u := by unfold T; split <;> omega
  have s3 : T (85 + 144 * u) = 128 + 216 * u := by unfold T; split <;> omega
  have s4 : T (128 + 216 * u) = 64 + 108 * u := by unfold T; split <;> omega
  have s5 : T (64 + 108 * u) = 32 + 54 * u := by unfold T; split <;> omega
  have s6 : T (32 + 54 * u) = 16 + 27 * u := by unfold T; split <;> omega
  rw [show iter 7 (75 + 128 * u) = iter 6 (T (75 + 128 * u)) from iter_succ' _ _, s0]
  rw [show iter 6 (113 + 192 * u) = iter 5 (T (113 + 192 * u)) from iter_succ' _ _, s1]
  rw [show iter 5 (170 + 288 * u) = iter 4 (T (170 + 288 * u)) from iter_succ' _ _, s2]
  rw [show iter 4 (85 + 144 * u) = iter 3 (T (85 + 144 * u)) from iter_succ' _ _, s3]
  rw [show iter 3 (128 + 216 * u) = iter 2 (T (128 + 216 * u)) from iter_succ' _ _, s4]
  rw [show iter 2 (64 + 108 * u) = iter 1 (T (64 + 108 * u)) from iter_succ' _ _, s5]
  rw [show iter 1 (32 + 54 * u) = iter 0 (T (32 + 54 * u)) from iter_succ' _ _, s6]
  rfl

theorem tile2_b (u : Nat) : iter 7 (76 + 128 * u) = 17 + 27 * u := by
  have s0 : T (76 + 128 * u) = 38 + 64 * u := by unfold T; split <;> omega
  have s1 : T (38 + 64 * u) = 19 + 32 * u := by unfold T; split <;> omega
  have s2 : T (19 + 32 * u) = 29 + 48 * u := by unfold T; split <;> omega
  have s3 : T (29 + 48 * u) = 44 + 72 * u := by unfold T; split <;> omega
  have s4 : T (44 + 72 * u) = 22 + 36 * u := by unfold T; split <;> omega
  have s5 : T (22 + 36 * u) = 11 + 18 * u := by unfold T; split <;> omega
  have s6 : T (11 + 18 * u) = 17 + 27 * u := by unfold T; split <;> omega
  rw [show iter 7 (76 + 128 * u) = iter 6 (T (76 + 128 * u)) from iter_succ' _ _, s0]
  rw [show iter 6 (38 + 64 * u) = iter 5 (T (38 + 64 * u)) from iter_succ' _ _, s1]
  rw [show iter 5 (19 + 32 * u) = iter 4 (T (19 + 32 * u)) from iter_succ' _ _, s2]
  rw [show iter 4 (29 + 48 * u) = iter 3 (T (29 + 48 * u)) from iter_succ' _ _, s3]
  rw [show iter 3 (44 + 72 * u) = iter 2 (T (44 + 72 * u)) from iter_succ' _ _, s4]
  rw [show iter 2 (22 + 36 * u) = iter 1 (T (22 + 36 * u)) from iter_succ' _ _, s5]
  rw [show iter 1 (11 + 18 * u) = iter 0 (T (11 + 18 * u)) from iter_succ' _ _, s6]
  rfl

theorem tile2 (u : Nat) : iter 7 (75 + 128 * u) = 16 + 27 * u ∧ iter 7 ((75 + 128 * u) + 1) = (16 + 27 * u) + 1 := by
  constructor
  · have h := tile2_a u
    omega
  · have e : (75 + 128 * u) + 1 = 76 + 128 * u := by omega
    rw [e]; have h := tile2_b u; omega

theorem tile3_a (u : Nat) : iter 7 (88 + 128 * u) = 20 + 27 * u := by
  have s0 : T (88 + 128 * u) = 44 + 64 * u := by unfold T; split <;> omega
  have s1 : T (44 + 64 * u) = 22 + 32 * u := by unfold T; split <;> omega
  have s2 : T (22 + 32 * u) = 11 + 16 * u := by unfold T; split <;> omega
  have s3 : T (11 + 16 * u) = 17 + 24 * u := by unfold T; split <;> omega
  have s4 : T (17 + 24 * u) = 26 + 36 * u := by unfold T; split <;> omega
  have s5 : T (26 + 36 * u) = 13 + 18 * u := by unfold T; split <;> omega
  have s6 : T (13 + 18 * u) = 20 + 27 * u := by unfold T; split <;> omega
  rw [show iter 7 (88 + 128 * u) = iter 6 (T (88 + 128 * u)) from iter_succ' _ _, s0]
  rw [show iter 6 (44 + 64 * u) = iter 5 (T (44 + 64 * u)) from iter_succ' _ _, s1]
  rw [show iter 5 (22 + 32 * u) = iter 4 (T (22 + 32 * u)) from iter_succ' _ _, s2]
  rw [show iter 4 (11 + 16 * u) = iter 3 (T (11 + 16 * u)) from iter_succ' _ _, s3]
  rw [show iter 3 (17 + 24 * u) = iter 2 (T (17 + 24 * u)) from iter_succ' _ _, s4]
  rw [show iter 2 (26 + 36 * u) = iter 1 (T (26 + 36 * u)) from iter_succ' _ _, s5]
  rw [show iter 1 (13 + 18 * u) = iter 0 (T (13 + 18 * u)) from iter_succ' _ _, s6]
  rfl

theorem tile3_b (u : Nat) : iter 7 (89 + 128 * u) = 19 + 27 * u := by
  have s0 : T (89 + 128 * u) = 134 + 192 * u := by unfold T; split <;> omega
  have s1 : T (134 + 192 * u) = 67 + 96 * u := by unfold T; split <;> omega
  have s2 : T (67 + 96 * u) = 101 + 144 * u := by unfold T; split <;> omega
  have s3 : T (101 + 144 * u) = 152 + 216 * u := by unfold T; split <;> omega
  have s4 : T (152 + 216 * u) = 76 + 108 * u := by unfold T; split <;> omega
  have s5 : T (76 + 108 * u) = 38 + 54 * u := by unfold T; split <;> omega
  have s6 : T (38 + 54 * u) = 19 + 27 * u := by unfold T; split <;> omega
  rw [show iter 7 (89 + 128 * u) = iter 6 (T (89 + 128 * u)) from iter_succ' _ _, s0]
  rw [show iter 6 (134 + 192 * u) = iter 5 (T (134 + 192 * u)) from iter_succ' _ _, s1]
  rw [show iter 5 (67 + 96 * u) = iter 4 (T (67 + 96 * u)) from iter_succ' _ _, s2]
  rw [show iter 4 (101 + 144 * u) = iter 3 (T (101 + 144 * u)) from iter_succ' _ _, s3]
  rw [show iter 3 (152 + 216 * u) = iter 2 (T (152 + 216 * u)) from iter_succ' _ _, s4]
  rw [show iter 2 (76 + 108 * u) = iter 1 (T (76 + 108 * u)) from iter_succ' _ _, s5]
  rw [show iter 1 (38 + 54 * u) = iter 0 (T (38 + 54 * u)) from iter_succ' _ _, s6]
  rfl

theorem tile3 (u : Nat) : iter 7 (88 + 128 * u) = (19 + 27 * u) + 1 ∧ iter 7 ((88 + 128 * u) + 1) = 19 + 27 * u := by
  constructor
  · have h := tile3_a u
    omega
  · have e : (88 + 128 * u) + 1 = 89 + 128 * u := by omega
    rw [e]; have h := tile3_b u; omega

theorem tile4_a (u : Nat) : iter 8 (58 + 256 * u) = 20 + 81 * u := by
  have s0 : T (58 + 256 * u) = 29 + 128 * u := by unfold T; split <;> omega
  have s1 : T (29 + 128 * u) = 44 + 192 * u := by unfold T; split <;> omega
  have s2 : T (44 + 192 * u) = 22 + 96 * u := by unfold T; split <;> omega
  have s3 : T (22 + 96 * u) = 11 + 48 * u := by unfold T; split <;> omega
  have s4 : T (11 + 48 * u) = 17 + 72 * u := by unfold T; split <;> omega
  have s5 : T (17 + 72 * u) = 26 + 108 * u := by unfold T; split <;> omega
  have s6 : T (26 + 108 * u) = 13 + 54 * u := by unfold T; split <;> omega
  have s7 : T (13 + 54 * u) = 20 + 81 * u := by unfold T; split <;> omega
  rw [show iter 8 (58 + 256 * u) = iter 7 (T (58 + 256 * u)) from iter_succ' _ _, s0]
  rw [show iter 7 (29 + 128 * u) = iter 6 (T (29 + 128 * u)) from iter_succ' _ _, s1]
  rw [show iter 6 (44 + 192 * u) = iter 5 (T (44 + 192 * u)) from iter_succ' _ _, s2]
  rw [show iter 5 (22 + 96 * u) = iter 4 (T (22 + 96 * u)) from iter_succ' _ _, s3]
  rw [show iter 4 (11 + 48 * u) = iter 3 (T (11 + 48 * u)) from iter_succ' _ _, s4]
  rw [show iter 3 (17 + 72 * u) = iter 2 (T (17 + 72 * u)) from iter_succ' _ _, s5]
  rw [show iter 2 (26 + 108 * u) = iter 1 (T (26 + 108 * u)) from iter_succ' _ _, s6]
  rw [show iter 1 (13 + 54 * u) = iter 0 (T (13 + 54 * u)) from iter_succ' _ _, s7]
  rfl

theorem tile4_b (u : Nat) : iter 8 (59 + 256 * u) = 19 + 81 * u := by
  have s0 : T (59 + 256 * u) = 89 + 384 * u := by unfold T; split <;> omega
  have s1 : T (89 + 384 * u) = 134 + 576 * u := by unfold T; split <;> omega
  have s2 : T (134 + 576 * u) = 67 + 288 * u := by unfold T; split <;> omega
  have s3 : T (67 + 288 * u) = 101 + 432 * u := by unfold T; split <;> omega
  have s4 : T (101 + 432 * u) = 152 + 648 * u := by unfold T; split <;> omega
  have s5 : T (152 + 648 * u) = 76 + 324 * u := by unfold T; split <;> omega
  have s6 : T (76 + 324 * u) = 38 + 162 * u := by unfold T; split <;> omega
  have s7 : T (38 + 162 * u) = 19 + 81 * u := by unfold T; split <;> omega
  rw [show iter 8 (59 + 256 * u) = iter 7 (T (59 + 256 * u)) from iter_succ' _ _, s0]
  rw [show iter 7 (89 + 384 * u) = iter 6 (T (89 + 384 * u)) from iter_succ' _ _, s1]
  rw [show iter 6 (134 + 576 * u) = iter 5 (T (134 + 576 * u)) from iter_succ' _ _, s2]
  rw [show iter 5 (67 + 288 * u) = iter 4 (T (67 + 288 * u)) from iter_succ' _ _, s3]
  rw [show iter 4 (101 + 432 * u) = iter 3 (T (101 + 432 * u)) from iter_succ' _ _, s4]
  rw [show iter 3 (152 + 648 * u) = iter 2 (T (152 + 648 * u)) from iter_succ' _ _, s5]
  rw [show iter 2 (76 + 324 * u) = iter 1 (T (76 + 324 * u)) from iter_succ' _ _, s6]
  rw [show iter 1 (38 + 162 * u) = iter 0 (T (38 + 162 * u)) from iter_succ' _ _, s7]
  rfl

theorem tile4 (u : Nat) : iter 8 (58 + 256 * u) = (19 + 81 * u) + 1 ∧ iter 8 ((58 + 256 * u) + 1) = 19 + 81 * u := by
  constructor
  · have h := tile4_a u
    omega
  · have e : (58 + 256 * u) + 1 = 59 + 256 * u := by omega
    rw [e]; have h := tile4_b u; omega

theorem tile5_a (u : Nat) : iter 8 (59 + 256 * u) = 19 + 81 * u := by
  have s0 : T (59 + 256 * u) = 89 + 384 * u := by unfold T; split <;> omega
  have s1 : T (89 + 384 * u) = 134 + 576 * u := by unfold T; split <;> omega
  have s2 : T (134 + 576 * u) = 67 + 288 * u := by unfold T; split <;> omega
  have s3 : T (67 + 288 * u) = 101 + 432 * u := by unfold T; split <;> omega
  have s4 : T (101 + 432 * u) = 152 + 648 * u := by unfold T; split <;> omega
  have s5 : T (152 + 648 * u) = 76 + 324 * u := by unfold T; split <;> omega
  have s6 : T (76 + 324 * u) = 38 + 162 * u := by unfold T; split <;> omega
  have s7 : T (38 + 162 * u) = 19 + 81 * u := by unfold T; split <;> omega
  rw [show iter 8 (59 + 256 * u) = iter 7 (T (59 + 256 * u)) from iter_succ' _ _, s0]
  rw [show iter 7 (89 + 384 * u) = iter 6 (T (89 + 384 * u)) from iter_succ' _ _, s1]
  rw [show iter 6 (134 + 576 * u) = iter 5 (T (134 + 576 * u)) from iter_succ' _ _, s2]
  rw [show iter 5 (67 + 288 * u) = iter 4 (T (67 + 288 * u)) from iter_succ' _ _, s3]
  rw [show iter 4 (101 + 432 * u) = iter 3 (T (101 + 432 * u)) from iter_succ' _ _, s4]
  rw [show iter 3 (152 + 648 * u) = iter 2 (T (152 + 648 * u)) from iter_succ' _ _, s5]
  rw [show iter 2 (76 + 324 * u) = iter 1 (T (76 + 324 * u)) from iter_succ' _ _, s6]
  rw [show iter 1 (38 + 162 * u) = iter 0 (T (38 + 162 * u)) from iter_succ' _ _, s7]
  rfl

theorem tile5_b (u : Nat) : iter 8 (60 + 256 * u) = 20 + 81 * u := by
  have s0 : T (60 + 256 * u) = 30 + 128 * u := by unfold T; split <;> omega
  have s1 : T (30 + 128 * u) = 15 + 64 * u := by unfold T; split <;> omega
  have s2 : T (15 + 64 * u) = 23 + 96 * u := by unfold T; split <;> omega
  have s3 : T (23 + 96 * u) = 35 + 144 * u := by unfold T; split <;> omega
  have s4 : T (35 + 144 * u) = 53 + 216 * u := by unfold T; split <;> omega
  have s5 : T (53 + 216 * u) = 80 + 324 * u := by unfold T; split <;> omega
  have s6 : T (80 + 324 * u) = 40 + 162 * u := by unfold T; split <;> omega
  have s7 : T (40 + 162 * u) = 20 + 81 * u := by unfold T; split <;> omega
  rw [show iter 8 (60 + 256 * u) = iter 7 (T (60 + 256 * u)) from iter_succ' _ _, s0]
  rw [show iter 7 (30 + 128 * u) = iter 6 (T (30 + 128 * u)) from iter_succ' _ _, s1]
  rw [show iter 6 (15 + 64 * u) = iter 5 (T (15 + 64 * u)) from iter_succ' _ _, s2]
  rw [show iter 5 (23 + 96 * u) = iter 4 (T (23 + 96 * u)) from iter_succ' _ _, s3]
  rw [show iter 4 (35 + 144 * u) = iter 3 (T (35 + 144 * u)) from iter_succ' _ _, s4]
  rw [show iter 3 (53 + 216 * u) = iter 2 (T (53 + 216 * u)) from iter_succ' _ _, s5]
  rw [show iter 2 (80 + 324 * u) = iter 1 (T (80 + 324 * u)) from iter_succ' _ _, s6]
  rw [show iter 1 (40 + 162 * u) = iter 0 (T (40 + 162 * u)) from iter_succ' _ _, s7]
  rfl

theorem tile5 (u : Nat) : iter 8 (59 + 256 * u) = 19 + 81 * u ∧ iter 8 ((59 + 256 * u) + 1) = (19 + 81 * u) + 1 := by
  constructor
  · have h := tile5_a u
    omega
  · have e : (59 + 256 * u) + 1 = 60 + 256 * u := by omega
    rw [e]; have h := tile5_b u; omega

theorem tile6_a (u : Nat) : iter 8 (134 + 256 * u) = 44 + 81 * u := by
  have s0 : T (134 + 256 * u) = 67 + 128 * u := by unfold T; split <;> omega
  have s1 : T (67 + 128 * u) = 101 + 192 * u := by unfold T; split <;> omega
  have s2 : T (101 + 192 * u) = 152 + 288 * u := by unfold T; split <;> omega
  have s3 : T (152 + 288 * u) = 76 + 144 * u := by unfold T; split <;> omega
  have s4 : T (76 + 144 * u) = 38 + 72 * u := by unfold T; split <;> omega
  have s5 : T (38 + 72 * u) = 19 + 36 * u := by unfold T; split <;> omega
  have s6 : T (19 + 36 * u) = 29 + 54 * u := by unfold T; split <;> omega
  have s7 : T (29 + 54 * u) = 44 + 81 * u := by unfold T; split <;> omega
  rw [show iter 8 (134 + 256 * u) = iter 7 (T (134 + 256 * u)) from iter_succ' _ _, s0]
  rw [show iter 7 (67 + 128 * u) = iter 6 (T (67 + 128 * u)) from iter_succ' _ _, s1]
  rw [show iter 6 (101 + 192 * u) = iter 5 (T (101 + 192 * u)) from iter_succ' _ _, s2]
  rw [show iter 5 (152 + 288 * u) = iter 4 (T (152 + 288 * u)) from iter_succ' _ _, s3]
  rw [show iter 4 (76 + 144 * u) = iter 3 (T (76 + 144 * u)) from iter_succ' _ _, s4]
  rw [show iter 3 (38 + 72 * u) = iter 2 (T (38 + 72 * u)) from iter_succ' _ _, s5]
  rw [show iter 2 (19 + 36 * u) = iter 1 (T (19 + 36 * u)) from iter_succ' _ _, s6]
  rw [show iter 1 (29 + 54 * u) = iter 0 (T (29 + 54 * u)) from iter_succ' _ _, s7]
  rfl

theorem tile6_b (u : Nat) : iter 8 (135 + 256 * u) = 43 + 81 * u := by
  have s0 : T (135 + 256 * u) = 203 + 384 * u := by unfold T; split <;> omega
  have s1 : T (203 + 384 * u) = 305 + 576 * u := by unfold T; split <;> omega
  have s2 : T (305 + 576 * u) = 458 + 864 * u := by unfold T; split <;> omega
  have s3 : T (458 + 864 * u) = 229 + 432 * u := by unfold T; split <;> omega
  have s4 : T (229 + 432 * u) = 344 + 648 * u := by unfold T; split <;> omega
  have s5 : T (344 + 648 * u) = 172 + 324 * u := by unfold T; split <;> omega
  have s6 : T (172 + 324 * u) = 86 + 162 * u := by unfold T; split <;> omega
  have s7 : T (86 + 162 * u) = 43 + 81 * u := by unfold T; split <;> omega
  rw [show iter 8 (135 + 256 * u) = iter 7 (T (135 + 256 * u)) from iter_succ' _ _, s0]
  rw [show iter 7 (203 + 384 * u) = iter 6 (T (203 + 384 * u)) from iter_succ' _ _, s1]
  rw [show iter 6 (305 + 576 * u) = iter 5 (T (305 + 576 * u)) from iter_succ' _ _, s2]
  rw [show iter 5 (458 + 864 * u) = iter 4 (T (458 + 864 * u)) from iter_succ' _ _, s3]
  rw [show iter 4 (229 + 432 * u) = iter 3 (T (229 + 432 * u)) from iter_succ' _ _, s4]
  rw [show iter 3 (344 + 648 * u) = iter 2 (T (344 + 648 * u)) from iter_succ' _ _, s5]
  rw [show iter 2 (172 + 324 * u) = iter 1 (T (172 + 324 * u)) from iter_succ' _ _, s6]
  rw [show iter 1 (86 + 162 * u) = iter 0 (T (86 + 162 * u)) from iter_succ' _ _, s7]
  rfl

theorem tile6 (u : Nat) : iter 8 (134 + 256 * u) = (43 + 81 * u) + 1 ∧ iter 8 ((134 + 256 * u) + 1) = 43 + 81 * u := by
  constructor
  · have h := tile6_a u
    omega
  · have e : (134 + 256 * u) + 1 = 135 + 256 * u := by omega
    rw [e]; have h := tile6_b u; omega

theorem tile7_a (u : Nat) : iter 8 (151 + 256 * u) = 16 + 27 * u := by
  have s0 : T (151 + 256 * u) = 227 + 384 * u := by unfold T; split <;> omega
  have s1 : T (227 + 384 * u) = 341 + 576 * u := by unfold T; split <;> omega
  have s2 : T (341 + 576 * u) = 512 + 864 * u := by unfold T; split <;> omega
  have s3 : T (512 + 864 * u) = 256 + 432 * u := by unfold T; split <;> omega
  have s4 : T (256 + 432 * u) = 128 + 216 * u := by unfold T; split <;> omega
  have s5 : T (128 + 216 * u) = 64 + 108 * u := by unfold T; split <;> omega
  have s6 : T (64 + 108 * u) = 32 + 54 * u := by unfold T; split <;> omega
  have s7 : T (32 + 54 * u) = 16 + 27 * u := by unfold T; split <;> omega
  rw [show iter 8 (151 + 256 * u) = iter 7 (T (151 + 256 * u)) from iter_succ' _ _, s0]
  rw [show iter 7 (227 + 384 * u) = iter 6 (T (227 + 384 * u)) from iter_succ' _ _, s1]
  rw [show iter 6 (341 + 576 * u) = iter 5 (T (341 + 576 * u)) from iter_succ' _ _, s2]
  rw [show iter 5 (512 + 864 * u) = iter 4 (T (512 + 864 * u)) from iter_succ' _ _, s3]
  rw [show iter 4 (256 + 432 * u) = iter 3 (T (256 + 432 * u)) from iter_succ' _ _, s4]
  rw [show iter 3 (128 + 216 * u) = iter 2 (T (128 + 216 * u)) from iter_succ' _ _, s5]
  rw [show iter 2 (64 + 108 * u) = iter 1 (T (64 + 108 * u)) from iter_succ' _ _, s6]
  rw [show iter 1 (32 + 54 * u) = iter 0 (T (32 + 54 * u)) from iter_succ' _ _, s7]
  rfl

theorem tile7_b (u : Nat) : iter 8 (152 + 256 * u) = 17 + 27 * u := by
  have s0 : T (152 + 256 * u) = 76 + 128 * u := by unfold T; split <;> omega
  have s1 : T (76 + 128 * u) = 38 + 64 * u := by unfold T; split <;> omega
  have s2 : T (38 + 64 * u) = 19 + 32 * u := by unfold T; split <;> omega
  have s3 : T (19 + 32 * u) = 29 + 48 * u := by unfold T; split <;> omega
  have s4 : T (29 + 48 * u) = 44 + 72 * u := by unfold T; split <;> omega
  have s5 : T (44 + 72 * u) = 22 + 36 * u := by unfold T; split <;> omega
  have s6 : T (22 + 36 * u) = 11 + 18 * u := by unfold T; split <;> omega
  have s7 : T (11 + 18 * u) = 17 + 27 * u := by unfold T; split <;> omega
  rw [show iter 8 (152 + 256 * u) = iter 7 (T (152 + 256 * u)) from iter_succ' _ _, s0]
  rw [show iter 7 (76 + 128 * u) = iter 6 (T (76 + 128 * u)) from iter_succ' _ _, s1]
  rw [show iter 6 (38 + 64 * u) = iter 5 (T (38 + 64 * u)) from iter_succ' _ _, s2]
  rw [show iter 5 (19 + 32 * u) = iter 4 (T (19 + 32 * u)) from iter_succ' _ _, s3]
  rw [show iter 4 (29 + 48 * u) = iter 3 (T (29 + 48 * u)) from iter_succ' _ _, s4]
  rw [show iter 3 (44 + 72 * u) = iter 2 (T (44 + 72 * u)) from iter_succ' _ _, s5]
  rw [show iter 2 (22 + 36 * u) = iter 1 (T (22 + 36 * u)) from iter_succ' _ _, s6]
  rw [show iter 1 (11 + 18 * u) = iter 0 (T (11 + 18 * u)) from iter_succ' _ _, s7]
  rfl

theorem tile7 (u : Nat) : iter 8 (151 + 256 * u) = 16 + 27 * u ∧ iter 8 ((151 + 256 * u) + 1) = (16 + 27 * u) + 1 := by
  constructor
  · have h := tile7_a u
    omega
  · have e : (151 + 256 * u) + 1 = 152 + 256 * u := by omega
    rw [e]; have h := tile7_b u; omega

theorem tile8_a (u : Nat) : iter 8 (179 + 256 * u) = 19 + 27 * u := by
  have s0 : T (179 + 256 * u) = 269 + 384 * u := by unfold T; split <;> omega
  have s1 : T (269 + 384 * u) = 404 + 576 * u := by unfold T; split <;> omega
  have s2 : T (404 + 576 * u) = 202 + 288 * u := by unfold T; split <;> omega
  have s3 : T (202 + 288 * u) = 101 + 144 * u := by unfold T; split <;> omega
  have s4 : T (101 + 144 * u) = 152 + 216 * u := by unfold T; split <;> omega
  have s5 : T (152 + 216 * u) = 76 + 108 * u := by unfold T; split <;> omega
  have s6 : T (76 + 108 * u) = 38 + 54 * u := by unfold T; split <;> omega
  have s7 : T (38 + 54 * u) = 19 + 27 * u := by unfold T; split <;> omega
  rw [show iter 8 (179 + 256 * u) = iter 7 (T (179 + 256 * u)) from iter_succ' _ _, s0]
  rw [show iter 7 (269 + 384 * u) = iter 6 (T (269 + 384 * u)) from iter_succ' _ _, s1]
  rw [show iter 6 (404 + 576 * u) = iter 5 (T (404 + 576 * u)) from iter_succ' _ _, s2]
  rw [show iter 5 (202 + 288 * u) = iter 4 (T (202 + 288 * u)) from iter_succ' _ _, s3]
  rw [show iter 4 (101 + 144 * u) = iter 3 (T (101 + 144 * u)) from iter_succ' _ _, s4]
  rw [show iter 3 (152 + 216 * u) = iter 2 (T (152 + 216 * u)) from iter_succ' _ _, s5]
  rw [show iter 2 (76 + 108 * u) = iter 1 (T (76 + 108 * u)) from iter_succ' _ _, s6]
  rw [show iter 1 (38 + 54 * u) = iter 0 (T (38 + 54 * u)) from iter_succ' _ _, s7]
  rfl

theorem tile8_b (u : Nat) : iter 8 (180 + 256 * u) = 20 + 27 * u := by
  have s0 : T (180 + 256 * u) = 90 + 128 * u := by unfold T; split <;> omega
  have s1 : T (90 + 128 * u) = 45 + 64 * u := by unfold T; split <;> omega
  have s2 : T (45 + 64 * u) = 68 + 96 * u := by unfold T; split <;> omega
  have s3 : T (68 + 96 * u) = 34 + 48 * u := by unfold T; split <;> omega
  have s4 : T (34 + 48 * u) = 17 + 24 * u := by unfold T; split <;> omega
  have s5 : T (17 + 24 * u) = 26 + 36 * u := by unfold T; split <;> omega
  have s6 : T (26 + 36 * u) = 13 + 18 * u := by unfold T; split <;> omega
  have s7 : T (13 + 18 * u) = 20 + 27 * u := by unfold T; split <;> omega
  rw [show iter 8 (180 + 256 * u) = iter 7 (T (180 + 256 * u)) from iter_succ' _ _, s0]
  rw [show iter 7 (90 + 128 * u) = iter 6 (T (90 + 128 * u)) from iter_succ' _ _, s1]
  rw [show iter 6 (45 + 64 * u) = iter 5 (T (45 + 64 * u)) from iter_succ' _ _, s2]
  rw [show iter 5 (68 + 96 * u) = iter 4 (T (68 + 96 * u)) from iter_succ' _ _, s3]
  rw [show iter 4 (34 + 48 * u) = iter 3 (T (34 + 48 * u)) from iter_succ' _ _, s4]
  rw [show iter 3 (17 + 24 * u) = iter 2 (T (17 + 24 * u)) from iter_succ' _ _, s5]
  rw [show iter 2 (26 + 36 * u) = iter 1 (T (26 + 36 * u)) from iter_succ' _ _, s6]
  rw [show iter 1 (13 + 18 * u) = iter 0 (T (13 + 18 * u)) from iter_succ' _ _, s7]
  rfl

theorem tile8 (u : Nat) : iter 8 (179 + 256 * u) = 19 + 27 * u ∧ iter 8 ((179 + 256 * u) + 1) = (19 + 27 * u) + 1 := by
  constructor
  · have h := tile8_a u
    omega
  · have e : (179 + 256 * u) + 1 = 180 + 256 * u := by omega
    rw [e]; have h := tile8_b u; omega

end PairCoalescenceTiles
