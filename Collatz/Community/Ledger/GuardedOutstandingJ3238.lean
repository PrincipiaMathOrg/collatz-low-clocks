set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3238.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3238, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3238 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3238.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3238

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










/-- Cell 0 at j = 3238: u = 0 + 3238*2 = 6476, B = 3730258, arrivals 114/179. -/
theorem cell0_arrivals :
    iter 114 3730258 = 1 ∧ iter 179 33572321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3730258 ↔ P 33572321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3730258 ≠ iter k 33572321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3238: u = 1 + 3238*4 = 12953, B = 7461010, arrivals 77/96. -/
theorem cell1_arrivals :
    iter 77 7461010 = 1 ∧ iter 96 67149089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7461010 ↔ P 67149089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7461010 ≠ iter k 67149089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3238: u = 7 + 3238*8 = 25911, B = 14924818, arrivals 78/238. -/
theorem cell2_arrivals :
    iter 78 14924818 = 1 ∧ iter 238 134323361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14924818 ↔ P 134323361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 237, value 2. -/
theorem cell2_meet : iter 237 14924818 = iter 237 134323361 := by
  decide +kernel
/-- Cell 3 at j = 3238: u = 11 + 3238*16 = 51819, B = 29847826, arrivals 117/125. -/
theorem cell3_arrivals :
    iter 117 29847826 = 1 ∧ iter 125 268630433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29847826 ↔ P 268630433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 124, value 2. -/
theorem cell3_meet : iter 124 29847826 = iter 124 268630433 := by
  decide +kernel
/-- Cell 4 at j = 3238: u = 19 + 3238*32 = 103635, B = 59693842, arrivals 118/99. -/
theorem cell4_arrivals :
    iter 118 59693842 = 1 ∧ iter 99 537244577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59693842 ↔ P 537244577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59693842 ≠ iter k 537244577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3238: u = 3 + 3238*64 = 207235, B = 119367442, arrivals 81/81. -/
theorem cell5_arrivals :
    iter 81 119367442 = 1 ∧ iter 81 1074306977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119367442 ↔ P 1074306977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 15124502. -/
theorem cell5_meet : iter 22 119367442 = iter 22 1074306977 := by
  decide +kernel
/-- Cell 6 at j = 3238: u = 99 + 3238*128 = 414563, B = 238788370, arrivals 128/101. -/
theorem cell6_arrivals :
    iter 128 238788370 = 1 ∧ iter 101 2149095329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238788370 ↔ P 2149095329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 238788370 ≠ iter k 2149095329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3238: u = 35 + 3238*256 = 828963, B = 477482770, arrivals 186/186. -/
theorem cell7_arrivals :
    iter 186 477482770 = 1 ∧ iter 186 4297344929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477482770 ↔ P 4297344929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 82, value 3602. -/
theorem cell7_meet : iter 82 477482770 = iter 82 4297344929 := by
  decide +kernel
/-- Cell 8 at j = 3238: u = 419 + 3238*512 = 1658275, B = 955166482, arrivals 244/68. -/
theorem cell8_arrivals :
    iter 244 955166482 = 1 ∧ iter 68 8596498337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955166482 ↔ P 8596498337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 243, value 2. -/
theorem cell8_meet : iter 243 955166482 = iter 243 8596498337 := by
  decide +kernel
/-- Cell 9 at j = 3238: u = 675 + 3238*1024 = 3316387, B = 1910238994, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1910238994 = 1 ∧ iter 134 17192150945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1910238994 ↔ P 17192150945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 121, value 92. -/
theorem cell9_meet : iter 121 1910238994 = iter 121 17192150945 := by
  decide +kernel
/-- Cell 10 at j = 3238: u = 163 + 3238*2048 = 6631587, B = 3819794194, arrivals 208/208. -/
theorem cell10_arrivals :
    iter 208 3819794194 = 1 ∧ iter 208 34378147745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3819794194 ↔ P 34378147745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 50, value 8623685. -/
theorem cell10_meet : iter 50 3819794194 = iter 50 34378147745 := by
  decide +kernel
/-- Cell 11 at j = 3238: u = 1187 + 3238*4096 = 13264035, B = 7640084242, arrivals 209/106. -/
theorem cell11_arrivals :
    iter 209 7640084242 = 1 ∧ iter 106 68760758177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7640084242 ↔ P 68760758177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7640084242 ≠ iter k 68760758177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3238: u = 7331 + 3238*8192 = 26533027, B = 15283023634, arrivals 107/107. -/
theorem cell12_arrivals :
    iter 107 15283023634 = 1 ∧ iter 107 137547212705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15283023634 ↔ P 137547212705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 39, value 10770158. -/
theorem cell12_meet : iter 39 15283023634 = iter 39 137547212705 := by
  decide +kernel
/-- Cell 13 at j = 3238: u = 3235 + 3238*16384 = 53054627, B = 30559465234, arrivals 108/211. -/
theorem cell13_arrivals :
    iter 108 30559465234 = 1 ∧ iter 211 275035187105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30559465234 ↔ P 275035187105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30559465234 ≠ iter k 275035187105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3238: u = 11427 + 3238*32768 = 106114211, B = 61121785618, arrivals 136/139. -/
theorem cell14_arrivals :
    iter 136 61121785618 = 1 ∧ iter 139 550096070561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61121785618 ↔ P 550096070561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61121785618 ≠ iter k 550096070561 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3238: u = 27811 + 3238*131072 = 424438947, B = 244476833554, arrivals 195/206. -/
theorem cell16_arrivals :
    iter 195 244476833554 = 1 ∧ iter 206 2200291501985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244476833554 ↔ P 2200291501985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 244476833554 ≠ iter k 2200291501985 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3238: u = 224419 + 3238*262144 = 849046691, B = 489050894098, arrivals 177/191. -/
theorem cell17_arrivals :
    iter 177 489050894098 = 1 ∧ iter 191 4401458046881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489050894098 ↔ P 4401458046881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 489050894098 = iter 190 4401458046881 := by
  decide +kernel
/-- Cell 18 at j = 3238: u = 93347 + 3238*524288 = 1697737891, B = 977897025298, arrivals 216/197. -/
theorem cell18_arrivals :
    iter 216 977897025298 = 1 ∧ iter 197 8801073227681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 977897025298 ↔ P 8801073227681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 977897025298 ≠ iter k 8801073227681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3238: u = 409824419 + 3238*452984832 = 1467174710435, B = 845092633210642, arrivals 202/197. -/
theorem cell28_arrivals :
    iter 202 845092633210642 = 1 ∧ iter 197 7605833698895777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845092633210642 ↔ P 7605833698895777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 845092633210642 ≠ iter k 7605833698895777 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3238: [0, 1, 4, 6, 11, 13, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3730258 ≠ iter k 33572321 ∧
    iter k 7461010 ≠ iter k 67149089 ∧
    iter k 59693842 ≠ iter k 537244577 ∧
    iter k 238788370 ≠ iter k 2149095329 ∧
    iter k 7640084242 ≠ iter k 68760758177 ∧
    iter k 30559465234 ≠ iter k 275035187105 ∧
    iter k 61121785618 ≠ iter k 550096070561 ∧
    iter k 244476833554 ≠ iter k 2200291501985 ∧
    iter k 977897025298 ≠ iter k 8801073227681 ∧
    iter k 845092633210642 ≠ iter k 7605833698895777 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3238
