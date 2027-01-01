set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3847.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3847, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3847 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3847.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3847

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










/-- Cell 0 at j = 3847: u = 0 + 3847*2 = 7694, B = 4431826, arrivals 165/81. -/
theorem cell0_arrivals :
    iter 165 4431826 = 1 ∧ iter 81 39886433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4431826 ↔ P 39886433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4431826 = iter 164 39886433 := by
  decide +kernel
/-- Cell 1 at j = 3847: u = 1 + 3847*4 = 15389, B = 8864146, arrivals 82/120. -/
theorem cell1_arrivals :
    iter 82 8864146 = 1 ∧ iter 120 79777313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8864146 ↔ P 79777313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8864146 = iter 119 79777313 := by
  decide +kernel
/-- Cell 2 at j = 3847: u = 7 + 3847*8 = 30783, B = 17731090, arrivals 129/197. -/
theorem cell2_arrivals :
    iter 129 17731090 = 1 ∧ iter 197 159579809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17731090 ↔ P 159579809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 17731090 = iter 196 159579809 := by
  decide +kernel
/-- Cell 3 at j = 3847: u = 11 + 3847*16 = 61563, B = 35460370, arrivals 122/84. -/
theorem cell3_arrivals :
    iter 122 35460370 = 1 ∧ iter 84 319143329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35460370 ↔ P 319143329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 35460370 = iter 121 319143329 := by
  decide +kernel
/-- Cell 4 at j = 3847: u = 19 + 3847*32 = 123123, B = 70918930, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 70918930 = 1 ∧ iter 150 638270369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70918930 ↔ P 638270369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 75, value 22823. -/
theorem cell4_meet : iter 75 70918930 = iter 75 638270369 := by
  decide +kernel
/-- Cell 5 at j = 3847: u = 3 + 3847*64 = 246211, B = 141817618, arrivals 170/100. -/
theorem cell5_arrivals :
    iter 170 141817618 = 1 ∧ iter 100 1276358561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141817618 ↔ P 1276358561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 141817618 = iter 169 1276358561 := by
  decide +kernel
/-- Cell 6 at j = 3847: u = 99 + 3847*128 = 492515, B = 283688722, arrivals 125/87. -/
theorem cell6_arrivals :
    iter 125 283688722 = 1 ∧ iter 87 2553198497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283688722 ↔ P 2553198497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 283688722 = iter 124 2553198497 := by
  decide +kernel
/-- Cell 7 at j = 3847: u = 35 + 3847*256 = 984867, B = 567283474, arrivals 313/313. -/
theorem cell7_arrivals :
    iter 313 567283474 = 1 ∧ iter 313 5105551265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567283474 ↔ P 5105551265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 460537913. -/
theorem cell7_meet : iter 32 567283474 = iter 32 5105551265 := by
  decide +kernel
/-- Cell 8 at j = 3847: u = 419 + 3847*512 = 1970083, B = 1134767890, arrivals 135/103. -/
theorem cell8_arrivals :
    iter 135 1134767890 = 1 ∧ iter 103 10212911009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134767890 ↔ P 10212911009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 1134767890 = iter 134 10212911009 := by
  decide +kernel
/-- Cell 9 at j = 3847: u = 675 + 3847*1024 = 3940003, B = 2269441810, arrivals 90/90. -/
theorem cell9_arrivals :
    iter 90 2269441810 = 1 ∧ iter 90 20424976289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2269441810 ↔ P 20424976289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 13478933. -/
theorem cell9_meet : iter 28 2269441810 = iter 28 20424976289 := by
  decide +kernel
/-- Cell 10 at j = 3847: u = 163 + 3847*2048 = 7878819, B = 4538199826, arrivals 167/137. -/
theorem cell10_arrivals :
    iter 167 4538199826 = 1 ∧ iter 137 40843798433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4538199826 ↔ P 40843798433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4538199826 = iter 166 40843798433 := by
  decide +kernel
/-- Cell 11 at j = 3847: u = 1187 + 3847*4096 = 15758499, B = 9076895506, arrivals 214/122. -/
theorem cell11_arrivals :
    iter 214 9076895506 = 1 ∧ iter 122 81692059553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9076895506 ↔ P 81692059553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 9076895506 = iter 213 81692059553 := by
  decide +kernel
/-- Cell 12 at j = 3847: u = 7331 + 3847*8192 = 31521955, B = 18156646162, arrivals 139/139. -/
theorem cell12_arrivals :
    iter 139 18156646162 = 1 ∧ iter 139 163409815457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18156646162 ↔ P 163409815457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 102, value 7715. -/
theorem cell12_meet : iter 102 18156646162 = iter 102 163409815457 := by
  decide +kernel
/-- Cell 13 at j = 3847: u = 3235 + 3847*16384 = 63032483, B = 36306710290, arrivals 178/178. -/
theorem cell13_arrivals :
    iter 178 36306710290 = 1 ∧ iter 178 326760392609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36306710290 ↔ P 326760392609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 379478. -/
theorem cell13_meet : iter 53 36306710290 = iter 53 326760392609 := by
  decide +kernel
/-- Cell 14 at j = 3847: u = 11427 + 3847*32768 = 126069923, B = 72616275730, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 72616275730 = 1 ∧ iter 141 653546481569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72616275730 ↔ P 653546481569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 54646904. -/
theorem cell14_meet : iter 50 72616275730 = iter 50 653546481569 := by
  decide +kernel
/-- Cell 16 at j = 3847: u = 27811 + 3847*131072 = 504261795, B = 290454794002, arrivals 181/127. -/
theorem cell16_arrivals :
    iter 181 290454794002 = 1 ∧ iter 127 2614093146017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290454794002 ↔ P 2614093146017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 290454794002 = iter 180 2614093146017 := by
  decide +kernel
/-- Cell 17 at j = 3847: u = 224419 + 3847*262144 = 1008692387, B = 581006814994, arrivals 112/182. -/
theorem cell17_arrivals :
    iter 112 581006814994 = 1 ∧ iter 182 5229061334945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581006814994 ↔ P 5229061334945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 581006814994 = iter 181 5229061334945 := by
  decide +kernel
/-- Cell 18 at j = 3847: u = 93347 + 3847*524288 = 2017029283, B = 1161808867090, arrivals 194/113. -/
theorem cell18_arrivals :
    iter 194 1161808867090 = 1 ∧ iter 113 10456279803809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1161808867090 ↔ P 10456279803809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1161808867090 ≠ iter k 10456279803809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3847: u = 409824419 + 3847*452984832 = 1743042473123, B = 1003992464518930, arrivals 234/218. -/
theorem cell28_arrivals :
    iter 234 1003992464518930 = 1 ∧ iter 218 9035932180670369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003992464518930 ↔ P 9035932180670369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 1003992464518930 = iter 233 9035932180670369 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 3847: [18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1161808867090 ≠ iter k 10456279803809 :=
  cell18_never_meet k

end GuardedOutstandingJ3847
