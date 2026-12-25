set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 240.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 240, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 240 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 240.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ240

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










/-- Cell 0 at j = 240: u = 0 + 240*2 = 480, B = 276562, arrivals 115/50. -/
theorem cell0_arrivals :
    iter 115 276562 = 1 ∧ iter 50 2489057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276562 ↔ P 2489057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 276562 ≠ iter k 2489057 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 240: u = 1 + 240*4 = 961, B = 553618, arrivals 116/78. -/
theorem cell1_arrivals :
    iter 116 553618 = 1 ∧ iter 78 4982561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553618 ↔ P 4982561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 553618 = iter 115 4982561 := by
  decide +kernel
/-- Cell 2 at j = 240: u = 7 + 240*8 = 1927, B = 1110034, arrivals 109/209. -/
theorem cell2_arrivals :
    iter 109 1110034 = 1 ∧ iter 209 9990305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1110034 ↔ P 9990305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 208, value 2. -/
theorem cell2_meet : iter 208 1110034 = iter 208 9990305 := by
  decide +kernel
/-- Cell 3 at j = 240: u = 11 + 240*16 = 3851, B = 2218258, arrivals 137/156. -/
theorem cell3_arrivals :
    iter 137 2218258 = 1 ∧ iter 156 19964321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2218258 ↔ P 19964321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2218258 ≠ iter k 19964321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 240: u = 19 + 240*32 = 7699, B = 4434706, arrivals 119/157. -/
theorem cell4_arrivals :
    iter 119 4434706 = 1 ∧ iter 157 39912353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4434706 ↔ P 39912353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 156, value 2. -/
theorem cell4_meet : iter 156 4434706 = iter 156 39912353 := by
  decide +kernel
/-- Cell 5 at j = 240: u = 3 + 240*64 = 15363, B = 8849170, arrivals 158/82. -/
theorem cell5_arrivals :
    iter 158 8849170 = 1 ∧ iter 82 79642529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8849170 ↔ P 79642529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 8849170 = iter 157 79642529 := by
  decide +kernel
/-- Cell 6 at j = 240: u = 99 + 240*128 = 30819, B = 17751826, arrivals 121/129. -/
theorem cell6_arrivals :
    iter 121 17751826 = 1 ∧ iter 129 159766433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17751826 ↔ P 159766433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 17751826 = iter 128 159766433 := by
  decide +kernel
/-- Cell 7 at j = 240: u = 35 + 240*256 = 61475, B = 35409682, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 35409682 = 1 ∧ iter 122 318687137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35409682 ↔ P 318687137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3544967. -/
theorem cell7_meet : iter 16 35409682 = iter 16 318687137 := by
  decide +kernel
/-- Cell 8 at j = 240: u = 419 + 240*512 = 123299, B = 71020306, arrivals 188/188. -/
theorem cell8_arrivals :
    iter 188 71020306 = 1 ∧ iter 188 639182753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71020306 ↔ P 639182753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 5332538. -/
theorem cell8_meet : iter 18 71020306 = iter 18 639182753 := by
  decide +kernel
/-- Cell 9 at j = 240: u = 675 + 240*1024 = 246435, B = 141946642, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 141946642 = 1 ∧ iter 143 1277519777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141946642 ↔ P 1277519777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 61, value 470. -/
theorem cell9_meet : iter 61 141946642 = iter 61 1277519777 := by
  decide +kernel
/-- Cell 10 at j = 240: u = 163 + 240*2048 = 491683, B = 283209490, arrivals 60/269. -/
theorem cell10_arrivals :
    iter 60 283209490 = 1 ∧ iter 269 2548885409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283209490 ↔ P 2548885409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 283209490 ≠ iter k 2548885409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 240: u = 1187 + 240*4096 = 984227, B = 566914834, arrivals 118/275. -/
theorem cell11_arrivals :
    iter 118 566914834 = 1 ∧ iter 275 5102233505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566914834 ↔ P 5102233505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 566914834 ≠ iter k 5102233505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 240: u = 7331 + 240*8192 = 1973411, B = 1136684818, arrivals 119/192. -/
theorem cell12_arrivals :
    iter 119 1136684818 = 1 ∧ iter 192 10230163361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136684818 ↔ P 10230163361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1136684818 ≠ iter k 10230163361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 240: u = 3235 + 240*16384 = 3935395, B = 2266787602, arrivals 174/120. -/
theorem cell13_arrivals :
    iter 174 2266787602 = 1 ∧ iter 120 20401088417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2266787602 ↔ P 20401088417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 2266787602 = iter 173 20401088417 := by
  decide +kernel
/-- Cell 14 at j = 240: u = 11427 + 240*32768 = 7875747, B = 4536430354, arrivals 110/110. -/
theorem cell14_arrivals :
    iter 110 4536430354 = 1 ∧ iter 110 40827873185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4536430354 ↔ P 40827873185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 52, value 284492. -/
theorem cell14_meet : iter 52 4536430354 = iter 52 40827873185 := by
  decide +kernel
/-- Cell 16 at j = 240: u = 27811 + 240*131072 = 31485091, B = 18135412498, arrivals 196/196. -/
theorem cell16_arrivals :
    iter 196 18135412498 = 1 ∧ iter 196 163218712481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18135412498 ↔ P 163218712481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 75, value 216155. -/
theorem cell16_meet : iter 75 18135412498 = iter 75 163218712481 := by
  decide +kernel
/-- Cell 17 at j = 240: u = 224419 + 240*262144 = 63138979, B = 36368051986, arrivals 197/143. -/
theorem cell17_arrivals :
    iter 197 36368051986 = 1 ∧ iter 143 327312467873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36368051986 ↔ P 327312467873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 36368051986 = iter 196 327312467873 := by
  decide +kernel
/-- Cell 18 at j = 240: u = 93347 + 240*524288 = 125922467, B = 72531341074, arrivals 95/198. -/
theorem cell18_arrivals :
    iter 95 72531341074 = 1 ∧ iter 198 652782069665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72531341074 ↔ P 652782069665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 72531341074 ≠ iter k 652782069665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 240: u = 409824419 + 240*452984832 = 109126184099, B = 62856682041106, arrivals 195/119. -/
theorem cell28_arrivals :
    iter 195 62856682041106 = 1 ∧ iter 119 565710138369953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62856682041106 ↔ P 565710138369953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 194, value 2. -/
theorem cell28_meet : iter 194 62856682041106 = iter 194 565710138369953 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 240: [0, 3, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 276562 ≠ iter k 2489057 ∧
    iter k 2218258 ≠ iter k 19964321 ∧
    iter k 283209490 ≠ iter k 2548885409 ∧
    iter k 566914834 ≠ iter k 5102233505 ∧
    iter k 1136684818 ≠ iter k 10230163361 ∧
    iter k 72531341074 ≠ iter k 652782069665 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ240
