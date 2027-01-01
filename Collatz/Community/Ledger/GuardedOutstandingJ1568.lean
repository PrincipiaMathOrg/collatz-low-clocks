set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1568.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1568, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1568 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1568.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1568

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










/-- Cell 0 at j = 1568: u = 0 + 1568*2 = 3136, B = 1806418, arrivals 62/189. -/
theorem cell0_arrivals :
    iter 62 1806418 = 1 ∧ iter 189 16257761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1806418 ↔ P 16257761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1806418 ≠ iter k 16257761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1568: u = 1 + 1568*4 = 6273, B = 3613330, arrivals 79/63. -/
theorem cell1_arrivals :
    iter 79 3613330 = 1 ∧ iter 63 32519969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3613330 ↔ P 32519969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 2. -/
theorem cell1_meet : iter 78 3613330 = iter 78 32519969 := by
  decide +kernel
/-- Cell 2 at j = 1568: u = 7 + 1568*8 = 12551, B = 7229458, arrivals 80/88. -/
theorem cell2_arrivals :
    iter 80 7229458 = 1 ∧ iter 88 65065121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7229458 ↔ P 65065121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 87, value 2. -/
theorem cell2_meet : iter 87 7229458 = iter 87 65065121 := by
  decide +kernel
/-- Cell 3 at j = 1568: u = 11 + 1568*16 = 25099, B = 14457106, arrivals 97/181. -/
theorem cell3_arrivals :
    iter 97 14457106 = 1 ∧ iter 181 130113953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14457106 ↔ P 130113953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 14457106 = iter 180 130113953 := by
  decide +kernel
/-- Cell 4 at j = 1568: u = 19 + 1568*32 = 50195, B = 28912402, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 28912402 = 1 ∧ iter 98 260211617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28912402 ↔ P 260211617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 440597. -/
theorem cell4_meet : iter 52 28912402 = iter 52 260211617 := by
  decide +kernel
/-- Cell 5 at j = 1568: u = 3 + 1568*64 = 100355, B = 57804562, arrivals 183/183. -/
theorem cell5_arrivals :
    iter 183 57804562 = 1 ∧ iter 183 520241057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57804562 ↔ P 520241057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 14648303. -/
theorem cell5_meet : iter 21 57804562 = iter 21 520241057 := by
  decide +kernel
/-- Cell 6 at j = 1568: u = 99 + 1568*128 = 200803, B = 115662610, arrivals 100/100. -/
theorem cell6_arrivals :
    iter 100 115662610 = 1 ∧ iter 100 1040963489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115662610 ↔ P 1040963489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 163019. -/
theorem cell6_meet : iter 38 115662610 = iter 38 1040963489 := by
  decide +kernel
/-- Cell 7 at j = 1568: u = 35 + 1568*256 = 401443, B = 231231250, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 231231250 = 1 ∧ iter 104 2081081249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231231250 ↔ P 2081081249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23149235. -/
theorem cell7_meet : iter 16 231231250 = iter 16 2081081249 := by
  decide +kernel
/-- Cell 8 at j = 1568: u = 419 + 1568*512 = 803235, B = 462663442, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 462663442 = 1 ∧ iter 140 4163970977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462663442 ↔ P 4163970977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 34738940. -/
theorem cell8_meet : iter 18 462663442 = iter 18 4163970977 := by
  decide +kernel
/-- Cell 9 at j = 1568: u = 675 + 1568*1024 = 1606307, B = 925232914, arrivals 168/160. -/
theorem cell9_arrivals :
    iter 168 925232914 = 1 ∧ iter 160 8327096225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925232914 ↔ P 8327096225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 925232914 = iter 167 8327096225 := by
  decide +kernel
/-- Cell 10 at j = 1568: u = 163 + 1568*2048 = 3211427, B = 1849782034, arrivals 72/207. -/
theorem cell10_arrivals :
    iter 72 1849782034 = 1 ∧ iter 207 16648038305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1849782034 ↔ P 16648038305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1849782034 ≠ iter k 16648038305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1568: u = 1187 + 1568*4096 = 6423715, B = 3700059922, arrivals 127/135. -/
theorem cell11_arrivals :
    iter 127 3700059922 = 1 ∧ iter 135 33300539297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3700059922 ↔ P 33300539297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 134, value 2. -/
theorem cell11_meet : iter 134 3700059922 = iter 134 33300539297 := by
  decide +kernel
/-- Cell 12 at j = 1568: u = 7331 + 1568*8192 = 12852387, B = 7402974994, arrivals 98/174. -/
theorem cell12_arrivals :
    iter 98 7402974994 = 1 ∧ iter 174 66626774945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7402974994 ↔ P 66626774945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 173, value 2. -/
theorem cell12_meet : iter 173 7402974994 = iter 173 66626774945 := by
  decide +kernel
/-- Cell 13 at j = 1568: u = 3235 + 1568*16384 = 25693347, B = 14799367954, arrivals 137/126. -/
theorem cell13_arrivals :
    iter 137 14799367954 = 1 ∧ iter 126 133194311585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14799367954 ↔ P 133194311585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14799367954 ≠ iter k 133194311585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1568: u = 11427 + 1568*32768 = 51391651, B = 29601591058, arrivals 203/176. -/
theorem cell14_arrivals :
    iter 203 29601591058 = 1 ∧ iter 176 266414319521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29601591058 ↔ P 266414319521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29601591058 ≠ iter k 266414319521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1568: u = 27811 + 1568*131072 = 205548707, B = 118396055314, arrivals 251/251. -/
theorem cell16_arrivals :
    iter 251 118396055314 = 1 ∧ iter 251 1065564497825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118396055314 ↔ P 1065564497825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 112764881. -/
theorem cell16_meet : iter 56 118396055314 = iter 56 1065564497825 := by
  decide +kernel
/-- Cell 17 at j = 1568: u = 224419 + 1568*262144 = 411266211, B = 236889337618, arrivals 103/290. -/
theorem cell17_arrivals :
    iter 103 236889337618 = 1 ∧ iter 290 2132004038561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236889337618 ↔ P 2132004038561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 236889337618 ≠ iter k 2132004038561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1568: u = 93347 + 1568*524288 = 822176931, B = 473573912338, arrivals 115/142. -/
theorem cell18_arrivals :
    iter 115 473573912338 = 1 ∧ iter 142 4262165211041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473573912338 ↔ P 4262165211041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 473573912338 ≠ iter k 4262165211041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1568: u = 409824419 + 1568*452984832 = 710690040995, B = 409357463613202, arrivals 239/239. -/
theorem cell28_arrivals :
    iter 239 409357463613202 = 1 ∧ iter 239 3684217172518817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409357463613202 ↔ P 3684217172518817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 224, value 38. -/
theorem cell28_meet : iter 224 409357463613202 = iter 224 3684217172518817 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1568: [0, 10, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1806418 ≠ iter k 16257761 ∧
    iter k 1849782034 ≠ iter k 16648038305 ∧
    iter k 14799367954 ≠ iter k 133194311585 ∧
    iter k 29601591058 ≠ iter k 266414319521 ∧
    iter k 236889337618 ≠ iter k 2132004038561 ∧
    iter k 473573912338 ≠ iter k 4262165211041 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1568
