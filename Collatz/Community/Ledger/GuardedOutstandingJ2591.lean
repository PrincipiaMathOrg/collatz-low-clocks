set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2591.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2591, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2591 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2591.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2591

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










/-- Cell 0 at j = 2591: u = 0 + 2591*2 = 5182, B = 2984914, arrivals 101/101. -/
theorem cell0_arrivals :
    iter 101 2984914 = 1 ∧ iter 101 26864225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2984914 ↔ P 26864225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 67313. -/
theorem cell0_meet : iter 34 2984914 = iter 34 26864225 := by
  decide +kernel
/-- Cell 1 at j = 2591: u = 1 + 2591*4 = 10365, B = 5970322, arrivals 121/148. -/
theorem cell1_arrivals :
    iter 121 5970322 = 1 ∧ iter 148 53732897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5970322 ↔ P 53732897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5970322 ≠ iter k 53732897 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2591: u = 7 + 2591*8 = 20735, B = 11943442, arrivals 103/122. -/
theorem cell2_arrivals :
    iter 103 11943442 = 1 ∧ iter 122 107490977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11943442 ↔ P 107490977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11943442 ≠ iter k 107490977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2591: u = 11 + 2591*16 = 41467, B = 23885074, arrivals 85/112. -/
theorem cell3_arrivals :
    iter 85 23885074 = 1 ∧ iter 112 214965665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23885074 ↔ P 214965665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23885074 ≠ iter k 214965665 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2591: u = 19 + 2591*32 = 82931, B = 47768338, arrivals 113/170. -/
theorem cell4_arrivals :
    iter 113 47768338 = 1 ∧ iter 170 429915041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47768338 ↔ P 429915041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47768338 ≠ iter k 429915041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2591: u = 3 + 2591*64 = 165827, B = 95516434, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 95516434 = 1 ∧ iter 144 859647905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95516434 ↔ P 859647905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 13615256. -/
theorem cell5_meet : iter 25 95516434 = iter 25 859647905 := by
  decide +kernel
/-- Cell 6 at j = 2591: u = 99 + 2591*128 = 331747, B = 191086354, arrivals 145/126. -/
theorem cell6_arrivals :
    iter 145 191086354 = 1 ∧ iter 126 1719777185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191086354 ↔ P 1719777185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 191086354 ≠ iter k 1719777185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2591: u = 35 + 2591*256 = 663331, B = 382078738, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 382078738 = 1 ∧ iter 108 3438708641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382078738 ↔ P 3438708641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 86064788. -/
theorem cell7_meet : iter 18 382078738 = iter 18 3438708641 := by
  decide +kernel
/-- Cell 8 at j = 2591: u = 419 + 2591*512 = 1327011, B = 764358418, arrivals 147/204. -/
theorem cell8_arrivals :
    iter 147 764358418 = 1 ∧ iter 204 6879225761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764358418 ↔ P 6879225761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 764358418 ≠ iter k 6879225761 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2591: u = 675 + 2591*1024 = 2653859, B = 1528622866, arrivals 148/118. -/
theorem cell9_arrivals :
    iter 148 1528622866 = 1 ∧ iter 118 13757605793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1528622866 ↔ P 13757605793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 1528622866 = iter 147 13757605793 := by
  decide +kernel
/-- Cell 10 at j = 2591: u = 163 + 2591*2048 = 5306531, B = 3056561938, arrivals 176/138. -/
theorem cell10_arrivals :
    iter 176 3056561938 = 1 ∧ iter 138 27509057441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3056561938 ↔ P 27509057441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 3056561938 = iter 175 27509057441 := by
  decide +kernel
/-- Cell 11 at j = 2591: u = 1187 + 2591*4096 = 10613923, B = 6113619730, arrivals 150/112. -/
theorem cell11_arrivals :
    iter 150 6113619730 = 1 ∧ iter 112 55022577569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6113619730 ↔ P 55022577569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 6113619730 = iter 149 55022577569 := by
  decide +kernel
/-- Cell 12 at j = 2591: u = 7331 + 2591*8192 = 21232803, B = 12230094610, arrivals 94/197. -/
theorem cell12_arrivals :
    iter 94 12230094610 = 1 ∧ iter 197 110070851489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12230094610 ↔ P 110070851489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12230094610 ≠ iter k 110070851489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2591: u = 3235 + 2591*16384 = 42454179, B = 24453607186, arrivals 179/179. -/
theorem cell13_arrivals :
    iter 179 24453607186 = 1 ∧ iter 179 220082464673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24453607186 ↔ P 220082464673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 20. -/
theorem cell13_meet : iter 173 24453607186 = iter 173 220082464673 := by
  decide +kernel
/-- Cell 14 at j = 2591: u = 11427 + 2591*32768 = 84913315, B = 48910069522, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 48910069522 = 1 ∧ iter 153 440190625697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48910069522 ↔ P 440190625697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 118, value 168461. -/
theorem cell14_meet : iter 118 48910069522 = iter 118 440190625697 := by
  decide +kernel
/-- Cell 16 at j = 2591: u = 27811 + 2591*131072 = 339635363, B = 195629969170, arrivals 266/144. -/
theorem cell16_arrivals :
    iter 266 195629969170 = 1 ∧ iter 144 1760669722529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195629969170 ↔ P 1760669722529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 265, value 2. -/
theorem cell16_meet : iter 265 195629969170 = iter 265 1760669722529 := by
  decide +kernel
/-- Cell 17 at j = 2591: u = 224419 + 2591*262144 = 679439523, B = 391357165330, arrivals 202/202. -/
theorem cell17_arrivals :
    iter 202 391357165330 = 1 ∧ iter 202 3522214487969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391357165330 ↔ P 3522214487969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 20. -/
theorem cell17_meet : iter 196 391357165330 = iter 196 3522214487969 := by
  decide +kernel
/-- Cell 18 at j = 2591: u = 93347 + 2591*524288 = 1358523555, B = 782509567762, arrivals 146/127. -/
theorem cell18_arrivals :
    iter 146 782509567762 = 1 ∧ iter 127 7042586109857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782509567762 ↔ P 7042586109857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 782509567762 ≠ iter k 7042586109857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2591: u = 409824419 + 2591*452984832 = 1174093524131, B = 676277869899538, arrivals 184/184. -/
theorem cell28_arrivals :
    iter 184 676277869899538 = 1 ∧ iter 184 6086500829095841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676277869899538 ↔ P 6086500829095841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 33509694611. -/
theorem cell28_meet : iter 46 676277869899538 = iter 46 6086500829095841 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2591: [1, 2, 3, 4, 6, 8, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5970322 ≠ iter k 53732897 ∧
    iter k 11943442 ≠ iter k 107490977 ∧
    iter k 23885074 ≠ iter k 214965665 ∧
    iter k 47768338 ≠ iter k 429915041 ∧
    iter k 191086354 ≠ iter k 1719777185 ∧
    iter k 764358418 ≠ iter k 6879225761 ∧
    iter k 12230094610 ≠ iter k 110070851489 ∧
    iter k 782509567762 ≠ iter k 7042586109857 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2591
