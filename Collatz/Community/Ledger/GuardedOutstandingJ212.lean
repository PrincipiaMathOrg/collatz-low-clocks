set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 212.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 212, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 212 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 212.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ212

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










/-- Cell 0 at j = 212: u = 0 + 212*2 = 424, B = 244306, arrivals 156/80. -/
theorem cell0_arrivals :
    iter 156 244306 = 1 ∧ iter 80 2198753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244306 ↔ P 2198753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 155, value 2. -/
theorem cell0_meet : iter 155 244306 = iter 155 2198753 := by
  decide +kernel
/-- Cell 1 at j = 212: u = 1 + 212*4 = 849, B = 489106, arrivals 130/138. -/
theorem cell1_arrivals :
    iter 130 489106 = 1 ∧ iter 138 4401953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489106 ↔ P 4401953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 489106 = iter 137 4401953 := by
  decide +kernel
/-- Cell 2 at j = 212: u = 7 + 212*8 = 1703, B = 981010, arrivals 101/120. -/
theorem cell2_arrivals :
    iter 101 981010 = 1 ∧ iter 120 8829089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981010 ↔ P 8829089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 981010 ≠ iter k 8829089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 212: u = 11 + 212*16 = 3403, B = 1960210, arrivals 113/102. -/
theorem cell3_arrivals :
    iter 113 1960210 = 1 ∧ iter 102 17641889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1960210 ↔ P 17641889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1960210 ≠ iter k 17641889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 212: u = 19 + 212*32 = 6803, B = 3918610, arrivals 122/179. -/
theorem cell4_arrivals :
    iter 122 3918610 = 1 ∧ iter 179 35267489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3918610 ↔ P 35267489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3918610 ≠ iter k 35267489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 212: u = 3 + 212*64 = 13571, B = 7816978, arrivals 150/142. -/
theorem cell5_arrivals :
    iter 150 7816978 = 1 ∧ iter 142 70352801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7816978 ↔ P 70352801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 7816978 = iter 149 70352801 := by
  decide +kernel
/-- Cell 6 at j = 212: u = 99 + 212*128 = 27235, B = 15687442, arrivals 124/105. -/
theorem cell6_arrivals :
    iter 124 15687442 = 1 ∧ iter 105 141186977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15687442 ↔ P 141186977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 15687442 ≠ iter k 141186977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 212: u = 35 + 212*256 = 54307, B = 31280914, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 31280914 = 1 ∧ iter 133 281528225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31280914 ↔ P 281528225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3131624. -/
theorem cell7_meet : iter 16 31280914 = iter 16 281528225 := by
  decide +kernel
/-- Cell 8 at j = 212: u = 419 + 212*512 = 108963, B = 62762770, arrivals 69/107. -/
theorem cell8_arrivals :
    iter 69 62762770 = 1 ∧ iter 107 564864929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62762770 ↔ P 564864929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 106, value 2. -/
theorem cell8_meet : iter 106 62762770 = iter 106 564864929 := by
  decide +kernel
/-- Cell 9 at j = 212: u = 675 + 212*1024 = 217763, B = 125431570, arrivals 89/184. -/
theorem cell9_arrivals :
    iter 89 125431570 = 1 ∧ iter 184 1128884129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125431570 ↔ P 1128884129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 125431570 ≠ iter k 1128884129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 212: u = 163 + 212*2048 = 434339, B = 250179346, arrivals 166/212. -/
theorem cell10_arrivals :
    iter 166 250179346 = 1 ∧ iter 212 2251614113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250179346 ↔ P 2251614113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 211, value 2. -/
theorem cell10_meet : iter 211 250179346 = iter 211 2251614113 := by
  decide +kernel
/-- Cell 11 at j = 212: u = 1187 + 212*4096 = 869539, B = 500854546, arrivals 110/148. -/
theorem cell11_arrivals :
    iter 110 500854546 = 1 ∧ iter 148 4507690913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500854546 ↔ P 4507690913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 147, value 2. -/
theorem cell11_meet : iter 147 500854546 = iter 147 4507690913 := by
  decide +kernel
/-- Cell 12 at j = 212: u = 7331 + 212*8192 = 1744035, B = 1004564242, arrivals 111/130. -/
theorem cell12_arrivals :
    iter 111 1004564242 = 1 ∧ iter 130 9041078177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004564242 ↔ P 9041078177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1004564242 ≠ iter k 9041078177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 212: u = 3235 + 212*16384 = 3476643, B = 2002546450, arrivals 215/158. -/
theorem cell13_arrivals :
    iter 215 2002546450 = 1 ∧ iter 158 18022918049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2002546450 ↔ P 18022918049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2002546450 ≠ iter k 18022918049 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 212: u = 11427 + 212*32768 = 6958243, B = 4007948050, arrivals 197/197. -/
theorem cell14_arrivals :
    iter 197 4007948050 = 1 ∧ iter 197 36071532449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4007948050 ↔ P 36071532449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 5089763. -/
theorem cell14_meet : iter 54 4007948050 = iter 54 36071532449 := by
  decide +kernel
/-- Cell 16 at j = 212: u = 27811 + 212*131072 = 27815075, B = 16021483282, arrivals 145/115. -/
theorem cell16_arrivals :
    iter 145 16021483282 = 1 ∧ iter 115 144193349537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16021483282 ↔ P 144193349537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 144, value 2. -/
theorem cell16_meet : iter 144 16021483282 = iter 144 144193349537 := by
  decide +kernel
/-- Cell 17 at j = 212: u = 224419 + 212*262144 = 55798947, B = 32140193554, arrivals 135/181. -/
theorem cell17_arrivals :
    iter 135 32140193554 = 1 ∧ iter 181 289261741985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32140193554 ↔ P 289261741985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 32140193554 = iter 180 289261741985 := by
  decide +kernel
/-- Cell 18 at j = 212: u = 93347 + 212*524288 = 111242403, B = 64075624210, arrivals 147/201. -/
theorem cell18_arrivals :
    iter 147 64075624210 = 1 ∧ iter 201 576680617889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64075624210 ↔ P 576680617889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 64075624210 = iter 200 576680617889 := by
  decide +kernel
/-- Cell 28 at j = 212: u = 409824419 + 212*452984832 = 96442608803, B = 55550942670610, arrivals 149/263. -/
theorem cell28_arrivals :
    iter 149 55550942670610 = 1 ∧ iter 263 499958484035489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55550942670610 ↔ P 499958484035489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 262, value 2. -/
theorem cell28_meet : iter 262 55550942670610 = iter 262 499958484035489 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 212: [2, 3, 4, 6, 9, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 981010 ≠ iter k 8829089 ∧
    iter k 1960210 ≠ iter k 17641889 ∧
    iter k 3918610 ≠ iter k 35267489 ∧
    iter k 15687442 ≠ iter k 141186977 ∧
    iter k 125431570 ≠ iter k 1128884129 ∧
    iter k 1004564242 ≠ iter k 9041078177 ∧
    iter k 2002546450 ≠ iter k 18022918049 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ212
