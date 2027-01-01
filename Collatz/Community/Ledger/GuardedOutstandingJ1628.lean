set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1628.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1628, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1628 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1628.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1628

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










/-- Cell 0 at j = 1628: u = 0 + 1628*2 = 3256, B = 1875538, arrivals 89/78. -/
theorem cell0_arrivals :
    iter 89 1875538 = 1 ∧ iter 78 16879841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1875538 ↔ P 16879841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1875538 ≠ iter k 16879841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1628: u = 1 + 1628*4 = 6513, B = 3751570, arrivals 114/90. -/
theorem cell1_arrivals :
    iter 114 3751570 = 1 ∧ iter 90 33764129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3751570 ↔ P 33764129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3751570 = iter 113 33764129 := by
  decide +kernel
/-- Cell 2 at j = 1628: u = 7 + 1628*8 = 13031, B = 7505938, arrivals 107/77. -/
theorem cell2_arrivals :
    iter 107 7505938 = 1 ∧ iter 77 67553441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7505938 ↔ P 67553441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 2. -/
theorem cell2_meet : iter 106 7505938 = iter 106 67553441 := by
  decide +kernel
/-- Cell 3 at j = 1628: u = 11 + 1628*16 = 26059, B = 15010066, arrivals 116/154. -/
theorem cell3_arrivals :
    iter 116 15010066 = 1 ∧ iter 154 135090593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15010066 ↔ P 135090593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 153, value 2. -/
theorem cell3_meet : iter 153 15010066 = iter 153 135090593 := by
  decide +kernel
/-- Cell 4 at j = 1628: u = 19 + 1628*32 = 52115, B = 30018322, arrivals 79/79. -/
theorem cell4_arrivals :
    iter 79 30018322 = 1 ∧ iter 79 270164897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30018322 ↔ P 270164897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 475436. -/
theorem cell4_meet : iter 25 30018322 = iter 25 270164897 := by
  decide +kernel
/-- Cell 5 at j = 1628: u = 3 + 1628*64 = 104195, B = 60016402, arrivals 94/126. -/
theorem cell5_arrivals :
    iter 94 60016402 = 1 ∧ iter 126 540147617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60016402 ↔ P 540147617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 125, value 2. -/
theorem cell5_meet : iter 125 60016402 = iter 125 540147617 := by
  decide +kernel
/-- Cell 6 at j = 1628: u = 99 + 1628*128 = 208483, B = 120086290, arrivals 127/95. -/
theorem cell6_arrivals :
    iter 127 120086290 = 1 ∧ iter 95 1080776609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120086290 ↔ P 1080776609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 120086290 = iter 126 1080776609 := by
  decide +kernel
/-- Cell 7 at j = 1628: u = 35 + 1628*256 = 416803, B = 240078610, arrivals 185/185. -/
theorem cell7_arrivals :
    iter 185 240078610 = 1 ∧ iter 185 2160707489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240078610 ↔ P 2160707489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24034970. -/
theorem cell7_meet : iter 16 240078610 = iter 16 2160707489 := by
  decide +kernel
/-- Cell 8 at j = 1628: u = 419 + 1628*512 = 833955, B = 480358162, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 480358162 = 1 ∧ iter 97 4323223457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480358162 ↔ P 4323223457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 48, value 481988. -/
theorem cell8_meet : iter 48 480358162 = iter 48 4323223457 := by
  decide +kernel
/-- Cell 9 at j = 1628: u = 675 + 1628*1024 = 1667747, B = 960622354, arrivals 114/206. -/
theorem cell9_arrivals :
    iter 114 960622354 = 1 ∧ iter 206 8645601185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 960622354 ↔ P 8645601185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 205, value 2. -/
theorem cell9_meet : iter 205 960622354 = iter 205 8645601185 := by
  decide +kernel
/-- Cell 10 at j = 1628: u = 163 + 1628*2048 = 3334307, B = 1920560914, arrivals 150/123. -/
theorem cell10_arrivals :
    iter 150 1920560914 = 1 ∧ iter 123 17285048225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1920560914 ↔ P 17285048225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1920560914 ≠ iter k 17285048225 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1628: u = 1187 + 1628*4096 = 6669475, B = 3841617682, arrivals 132/116. -/
theorem cell11_arrivals :
    iter 132 3841617682 = 1 ∧ iter 116 34574559137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3841617682 ↔ P 34574559137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 131, value 2. -/
theorem cell11_meet : iter 131 3841617682 = iter 131 34574559137 := by
  decide +kernel
/-- Cell 12 at j = 1628: u = 7331 + 1628*8192 = 13343907, B = 7686090514, arrivals 101/163. -/
theorem cell12_arrivals :
    iter 101 7686090514 = 1 ∧ iter 163 69174814625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7686090514 ↔ P 69174814625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 7686090514 = iter 162 69174814625 := by
  decide +kernel
/-- Cell 13 at j = 1628: u = 3235 + 1628*16384 = 26676387, B = 15365598994, arrivals 153/134. -/
theorem cell13_arrivals :
    iter 153 15365598994 = 1 ∧ iter 134 138290390945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15365598994 ↔ P 138290390945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15365598994 ≠ iter k 138290390945 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1628: u = 11427 + 1628*32768 = 53357731, B = 30734053138, arrivals 103/119. -/
theorem cell14_arrivals :
    iter 103 30734053138 = 1 ∧ iter 119 276606478241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30734053138 ↔ P 276606478241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 118, value 2. -/
theorem cell14_meet : iter 118 30734053138 = iter 118 276606478241 := by
  decide +kernel
/-- Cell 16 at j = 1628: u = 27811 + 1628*131072 = 213413027, B = 122925903634, arrivals 137/137. -/
theorem cell16_arrivals :
    iter 137 122925903634 = 1 ∧ iter 137 1106333132705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122925903634 ↔ P 1106333132705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 5488094. -/
theorem cell16_meet : iter 62 122925903634 = iter 62 1106333132705 := by
  decide +kernel
/-- Cell 17 at j = 1628: u = 224419 + 1628*262144 = 426994851, B = 245949034258, arrivals 92/214. -/
theorem cell17_arrivals :
    iter 92 245949034258 = 1 ∧ iter 214 2213541308321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245949034258 ↔ P 2213541308321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 213, value 2. -/
theorem cell17_meet : iter 213 245949034258 = iter 213 2213541308321 := by
  decide +kernel
/-- Cell 18 at j = 1628: u = 93347 + 1628*524288 = 853634211, B = 491693305618, arrivals 234/158. -/
theorem cell18_arrivals :
    iter 234 491693305618 = 1 ∧ iter 158 4425239750561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491693305618 ↔ P 4425239750561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 233, value 2. -/
theorem cell18_meet : iter 233 491693305618 = iter 233 4425239750561 := by
  decide +kernel
/-- Cell 28 at j = 1628: u = 409824419 + 1628*452984832 = 737869130915, B = 425012619407122, arrivals 304/304. -/
theorem cell28_arrivals :
    iter 304 425012619407122 = 1 ∧ iter 304 3825113574664097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425012619407122 ↔ P 3825113574664097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 4216646774. -/
theorem cell28_meet : iter 61 425012619407122 = iter 61 3825113574664097 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1628: [0, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1875538 ≠ iter k 16879841 ∧
    iter k 1920560914 ≠ iter k 17285048225 ∧
    iter k 15365598994 ≠ iter k 138290390945 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1628
