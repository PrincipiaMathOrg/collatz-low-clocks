set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 926.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 926, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 926 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 926.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ926

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 926: u = 0 + 926*2 = 1852, B = 1066834, arrivals 82/66. -/
theorem cell0_arrivals :
    iter 82 1066834 = 1 ∧ iter 66 9601505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066834 ↔ P 9601505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 81, value 2. -/
theorem cell0_meet : iter 81 1066834 = iter 81 9601505 := by
  decide +kernel
/-- Cell 1 at j = 926: u = 1 + 926*4 = 3705, B = 2134162, arrivals 137/83. -/
theorem cell1_arrivals :
    iter 137 2134162 = 1 ∧ iter 83 19207457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2134162 ↔ P 19207457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 2134162 = iter 136 19207457 := by
  decide +kernel
/-- Cell 2 at j = 926: u = 7 + 926*8 = 7415, B = 4271122, arrivals 84/184. -/
theorem cell2_arrivals :
    iter 84 4271122 = 1 ∧ iter 184 38440097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4271122 ↔ P 38440097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 4271122 = iter 183 38440097 := by
  decide +kernel
/-- Cell 3 at j = 926: u = 11 + 926*16 = 14827, B = 8540434, arrivals 158/158. -/
theorem cell3_arrivals :
    iter 158 8540434 = 1 ∧ iter 158 76863905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8540434 ↔ P 76863905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 8570. -/
theorem cell3_meet : iter 48 8540434 = iter 48 76863905 := by
  decide +kernel
/-- Cell 4 at j = 926: u = 19 + 926*32 = 29651, B = 17079058, arrivals 159/70. -/
theorem cell4_arrivals :
    iter 159 17079058 = 1 ∧ iter 70 153711521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17079058 ↔ P 153711521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17079058 ≠ iter k 153711521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 926: u = 3 + 926*64 = 59267, B = 34137874, arrivals 114/106. -/
theorem cell5_arrivals :
    iter 114 34137874 = 1 ∧ iter 106 307240865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34137874 ↔ P 307240865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 113, value 2. -/
theorem cell5_meet : iter 113 34137874 = iter 113 307240865 := by
  decide +kernel
/-- Cell 6 at j = 926: u = 99 + 926*128 = 118627, B = 68329234, arrivals 180/156. -/
theorem cell6_arrivals :
    iter 180 68329234 = 1 ∧ iter 156 614963105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68329234 ↔ P 614963105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 68329234 = iter 179 614963105 := by
  decide +kernel
/-- Cell 7 at j = 926: u = 35 + 926*256 = 237091, B = 136564498, arrivals 105/73. -/
theorem cell7_arrivals :
    iter 105 136564498 = 1 ∧ iter 73 1229080481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136564498 ↔ P 1229080481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 104, value 2. -/
theorem cell7_meet : iter 104 136564498 = iter 104 1229080481 := by
  decide +kernel
/-- Cell 8 at j = 926: u = 419 + 926*512 = 474531, B = 273329938, arrivals 74/74. -/
theorem cell8_arrivals :
    iter 74 273329938 = 1 ∧ iter 74 2459969441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273329938 ↔ P 2459969441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 30784340. -/
theorem cell8_meet : iter 19 273329938 = iter 19 2459969441 := by
  decide +kernel
/-- Cell 9 at j = 926: u = 675 + 926*1024 = 948899, B = 546565906, arrivals 75/183. -/
theorem cell9_arrivals :
    iter 75 546565906 = 1 ∧ iter 183 4919093153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546565906 ↔ P 4919093153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 546565906 = iter 182 4919093153 := by
  decide +kernel
/-- Cell 10 at j = 926: u = 163 + 926*2048 = 1896611, B = 1092448018, arrivals 92/92. -/
theorem cell10_arrivals :
    iter 92 1092448018 = 1 ∧ iter 92 9832032161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092448018 ↔ P 9832032161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 58, value 86708. -/
theorem cell10_meet : iter 58 1092448018 = iter 58 9832032161 := by
  decide +kernel
/-- Cell 11 at j = 926: u = 1187 + 926*4096 = 3794083, B = 2185391890, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 2185391890 = 1 ∧ iter 112 19668527009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2185391890 ↔ P 19668527009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 25959467. -/
theorem cell11_meet : iter 27 2185391890 = iter 27 19668527009 := by
  decide +kernel
/-- Cell 12 at j = 926: u = 7331 + 926*8192 = 7593123, B = 4373638930, arrivals 148/162. -/
theorem cell12_arrivals :
    iter 148 4373638930 = 1 ∧ iter 162 39362750369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4373638930 ↔ P 39362750369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 4373638930 = iter 161 39362750369 := by
  decide +kernel
/-- Cell 13 at j = 926: u = 3235 + 926*16384 = 15174819, B = 8740695826, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 8740695826 = 1 ∧ iter 187 78666262433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8740695826 ↔ P 78666262433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 111251. -/
theorem cell13_meet : iter 86 8740695826 = iter 86 78666262433 := by
  decide +kernel
/-- Cell 14 at j = 926: u = 11427 + 926*32768 = 30354595, B = 17484246802, arrivals 142/115. -/
theorem cell14_arrivals :
    iter 142 17484246802 = 1 ∧ iter 115 157358221217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17484246802 ↔ P 157358221217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17484246802 ≠ iter k 157358221217 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 926: u = 27811 + 926*131072 = 121400483, B = 69926678290, arrivals 133/209. -/
theorem cell16_arrivals :
    iter 133 69926678290 = 1 ∧ iter 209 629340104609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69926678290 ↔ P 629340104609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 69926678290 = iter 208 629340104609 := by
  decide +kernel
/-- Cell 17 at j = 926: u = 224419 + 926*262144 = 242969763, B = 139950583570, arrivals 172/294. -/
theorem cell17_arrivals :
    iter 172 139950583570 = 1 ∧ iter 294 1259555252129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139950583570 ↔ P 1259555252129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 293, value 2. -/
theorem cell17_meet : iter 293 139950583570 = iter 293 1259555252129 := by
  decide +kernel
/-- Cell 18 at j = 926: u = 93347 + 926*524288 = 485584035, B = 279696404242, arrivals 119/135. -/
theorem cell18_arrivals :
    iter 119 279696404242 = 1 ∧ iter 135 2517267638177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279696404242 ↔ P 2517267638177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 134, value 2. -/
theorem cell18_meet : iter 134 279696404242 = iter 134 2517267638177 := by
  decide +kernel
/-- Cell 28 at j = 926: u = 409824419 + 926*452984832 = 419873778851, B = 241847296618258, arrivals 205/357. -/
theorem cell28_arrivals :
    iter 205 241847296618258 = 1 ∧ iter 357 2176625669564321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241847296618258 ↔ P 2176625669564321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 356, value 2. -/
theorem cell28_meet : iter 356 241847296618258 = iter 356 2176625669564321 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 926: [4, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17079058 ≠ iter k 153711521 ∧
    iter k 17484246802 ≠ iter k 157358221217 :=
  ⟨cell4_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ926
