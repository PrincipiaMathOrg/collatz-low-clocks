set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2134.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2134, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2134 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2134.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2134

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










/-- Cell 0 at j = 2134: u = 0 + 2134*2 = 4268, B = 2458450, arrivals 110/142. -/
theorem cell0_arrivals :
    iter 110 2458450 = 1 ∧ iter 142 22126049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2458450 ↔ P 22126049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 2458450 = iter 141 22126049 := by
  decide +kernel
/-- Cell 1 at j = 2134: u = 1 + 2134*4 = 8537, B = 4917394, arrivals 173/173. -/
theorem cell1_arrivals :
    iter 173 4917394 = 1 ∧ iter 173 44256545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4917394 ↔ P 44256545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 738443. -/
theorem cell1_meet : iter 17 4917394 = iter 17 44256545 := by
  decide +kernel
/-- Cell 2 at j = 2134: u = 7 + 2134*8 = 17079, B = 9837586, arrivals 117/136. -/
theorem cell2_arrivals :
    iter 117 9837586 = 1 ∧ iter 136 88538273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9837586 ↔ P 88538273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9837586 ≠ iter k 88538273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2134: u = 11 + 2134*16 = 34155, B = 19673362, arrivals 137/137. -/
theorem cell3_arrivals :
    iter 137 19673362 = 1 ∧ iter 137 177060257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19673362 ↔ P 177060257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 61, value 587. -/
theorem cell3_meet : iter 61 19673362 = iter 61 177060257 := by
  decide +kernel
/-- Cell 4 at j = 2134: u = 19 + 2134*32 = 68307, B = 39344914, arrivals 65/138. -/
theorem cell4_arrivals :
    iter 65 39344914 = 1 ∧ iter 138 354104225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39344914 ↔ P 354104225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39344914 ≠ iter k 354104225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2134: u = 3 + 2134*64 = 136579, B = 78669586, arrivals 101/101. -/
theorem cell5_arrivals :
    iter 101 78669586 = 1 ∧ iter 101 708026273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78669586 ↔ P 708026273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 7096268. -/
theorem cell5_meet : iter 32 78669586 = iter 32 708026273 := by
  decide +kernel
/-- Cell 6 at j = 2134: u = 99 + 2134*128 = 273251, B = 157392658, arrivals 94/148. -/
theorem cell6_arrivals :
    iter 94 157392658 = 1 ∧ iter 148 1416533921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157392658 ↔ P 1416533921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 147, value 2. -/
theorem cell6_meet : iter 147 157392658 = iter 147 1416533921 := by
  decide +kernel
/-- Cell 7 at j = 2134: u = 35 + 2134*256 = 546339, B = 314691346, arrivals 122/68. -/
theorem cell7_arrivals :
    iter 122 314691346 = 1 ∧ iter 68 2832222113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314691346 ↔ P 2832222113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 121, value 2. -/
theorem cell7_meet : iter 121 314691346 = iter 121 2832222113 := by
  decide +kernel
/-- Cell 8 at j = 2134: u = 419 + 2134*512 = 1093027, B = 629583634, arrivals 150/118. -/
theorem cell8_arrivals :
    iter 150 629583634 = 1 ∧ iter 118 5666252705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629583634 ↔ P 5666252705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 149, value 2. -/
theorem cell8_meet : iter 149 629583634 = iter 149 5666252705 := by
  decide +kernel
/-- Cell 9 at j = 2134: u = 675 + 2134*1024 = 2185891, B = 1259073298, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 1259073298 = 1 ∧ iter 119 11331659681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1259073298 ↔ P 11331659681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 17055137. -/
theorem cell9_meet : iter 49 1259073298 = iter 49 11331659681 := by
  decide +kernel
/-- Cell 10 at j = 2134: u = 163 + 2134*2048 = 4370595, B = 2517462802, arrivals 106/120. -/
theorem cell10_arrivals :
    iter 106 2517462802 = 1 ∧ iter 120 22657165217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2517462802 ↔ P 22657165217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 119, value 2. -/
theorem cell10_meet : iter 119 2517462802 = iter 119 22657165217 := by
  decide +kernel
/-- Cell 11 at j = 2134: u = 1187 + 2134*4096 = 8742051, B = 5035421458, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 5035421458 = 1 ∧ iter 137 45318793121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5035421458 ↔ P 45318793121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 109, value 4061. -/
theorem cell11_meet : iter 109 5035421458 = iter 109 45318793121 := by
  decide +kernel
/-- Cell 12 at j = 2134: u = 7331 + 2134*8192 = 17489059, B = 10073698066, arrivals 146/154. -/
theorem cell12_arrivals :
    iter 146 10073698066 = 1 ∧ iter 154 90663282593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10073698066 ↔ P 90663282593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 10073698066 = iter 153 90663282593 := by
  decide +kernel
/-- Cell 13 at j = 2134: u = 3235 + 2134*16384 = 34966691, B = 20140814098, arrivals 223/207. -/
theorem cell13_arrivals :
    iter 223 20140814098 = 1 ∧ iter 207 181267326881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20140814098 ↔ P 181267326881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 222, value 2. -/
theorem cell13_meet : iter 222 20140814098 = iter 222 181267326881 := by
  decide +kernel
/-- Cell 14 at j = 2134: u = 11427 + 2134*32768 = 69938339, B = 40284483346, arrivals 148/148. -/
theorem cell14_arrivals :
    iter 148 40284483346 = 1 ∧ iter 148 362560350113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40284483346 ↔ P 362560350113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 7097258. -/
theorem cell14_meet : iter 41 40284483346 = iter 41 362560350113 := by
  decide +kernel
/-- Cell 16 at j = 2134: u = 27811 + 2134*131072 = 279735459, B = 161127624466, arrivals 142/226. -/
theorem cell16_arrivals :
    iter 142 161127624466 = 1 ∧ iter 226 1450148620193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161127624466 ↔ P 1450148620193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 225, value 2. -/
theorem cell16_meet : iter 225 161127624466 = iter 225 1450148620193 := by
  decide +kernel
/-- Cell 17 at j = 2134: u = 224419 + 2134*262144 = 559639715, B = 322352475922, arrivals 113/197. -/
theorem cell17_arrivals :
    iter 113 322352475922 = 1 ∧ iter 197 2901172283297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322352475922 ↔ P 2901172283297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 322352475922 = iter 196 2901172283297 := by
  decide +kernel
/-- Cell 18 at j = 2134: u = 93347 + 2134*524288 = 1118923939, B = 644500188946, arrivals 144/236. -/
theorem cell18_arrivals :
    iter 144 644500188946 = 1 ∧ iter 236 5800501700513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644500188946 ↔ P 5800501700513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 235, value 2. -/
theorem cell18_meet : iter 235 644500188946 = iter 235 5800501700513 := by
  decide +kernel
/-- Cell 28 at j = 2134: u = 409824419 + 2134*452984832 = 967079455907, B = 557037766602514, arrivals 165/233. -/
theorem cell28_arrivals :
    iter 165 557037766602514 = 1 ∧ iter 233 5013339899422625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557037766602514 ↔ P 5013339899422625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 557037766602514 = iter 232 5013339899422625 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2134: [2, 4]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9837586 ≠ iter k 88538273 ∧
    iter k 39344914 ≠ iter k 354104225 :=
  ⟨cell2_never_meet k, cell4_never_meet k⟩

end GuardedOutstandingJ2134
