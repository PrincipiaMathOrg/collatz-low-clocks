set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 966.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 966, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 966 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 966.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ966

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










/-- Cell 0 at j = 966: u = 0 + 966*2 = 1932, B = 1112914, arrivals 63/79. -/
theorem cell0_arrivals :
    iter 63 1112914 = 1 ∧ iter 79 10016225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112914 ↔ P 10016225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 78, value 2. -/
theorem cell0_meet : iter 78 1112914 = iter 78 10016225 := by
  decide +kernel
/-- Cell 1 at j = 966: u = 1 + 966*4 = 3865, B = 2226322, arrivals 64/126. -/
theorem cell1_arrivals :
    iter 64 2226322 = 1 ∧ iter 126 20036897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2226322 ↔ P 20036897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 2226322 = iter 125 20036897 := by
  decide +kernel
/-- Cell 2 at j = 966: u = 7 + 966*8 = 7735, B = 4455442, arrivals 119/203. -/
theorem cell2_arrivals :
    iter 119 4455442 = 1 ∧ iter 203 40098977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4455442 ↔ P 40098977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 202, value 2. -/
theorem cell2_meet : iter 202 4455442 = iter 202 40098977 := by
  decide +kernel
/-- Cell 3 at j = 966: u = 11 + 966*16 = 15467, B = 8909074, arrivals 128/185. -/
theorem cell3_arrivals :
    iter 128 8909074 = 1 ∧ iter 185 80181665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8909074 ↔ P 80181665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8909074 ≠ iter k 80181665 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 966: u = 19 + 966*32 = 30931, B = 17816338, arrivals 67/97. -/
theorem cell4_arrivals :
    iter 67 17816338 = 1 ∧ iter 97 160347041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17816338 ↔ P 160347041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 2. -/
theorem cell4_meet : iter 96 17816338 = iter 96 160347041 := by
  decide +kernel
/-- Cell 5 at j = 966: u = 3 + 966*64 = 61827, B = 35612434, arrivals 168/84. -/
theorem cell5_arrivals :
    iter 168 35612434 = 1 ∧ iter 84 320511905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35612434 ↔ P 320511905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 35612434 = iter 167 320511905 := by
  decide +kernel
/-- Cell 6 at j = 966: u = 99 + 966*128 = 123747, B = 71278354, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 71278354 = 1 ∧ iter 131 641505185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71278354 ↔ P 641505185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 2712467. -/
theorem cell6_meet : iter 38 71278354 = iter 38 641505185 := by
  decide +kernel
/-- Cell 7 at j = 966: u = 35 + 966*256 = 247331, B = 142462738, arrivals 143/86. -/
theorem cell7_arrivals :
    iter 143 142462738 = 1 ∧ iter 86 1282164641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142462738 ↔ P 1282164641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 142462738 ≠ iter k 1282164641 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 966: u = 419 + 966*512 = 495011, B = 285126418, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 285126418 = 1 ∧ iter 87 2566137761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285126418 ↔ P 2566137761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 77, value 11. -/
theorem cell8_meet : iter 77 285126418 = iter 77 2566137761 := by
  decide +kernel
/-- Cell 9 at j = 966: u = 675 + 966*1024 = 989859, B = 570158866, arrivals 134/210. -/
theorem cell9_arrivals :
    iter 134 570158866 = 1 ∧ iter 210 5131429793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570158866 ↔ P 5131429793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 209, value 2. -/
theorem cell9_meet : iter 209 570158866 = iter 209 5131429793 := by
  decide +kernel
/-- Cell 10 at j = 966: u = 163 + 966*2048 = 1978531, B = 1139633938, arrivals 73/103. -/
theorem cell10_arrivals :
    iter 73 1139633938 = 1 ∧ iter 103 10256705441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139633938 ↔ P 10256705441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 102, value 2. -/
theorem cell10_meet : iter 102 1139633938 = iter 102 10256705441 := by
  decide +kernel
/-- Cell 11 at j = 966: u = 1187 + 966*4096 = 3957923, B = 2279763730, arrivals 136/277. -/
theorem cell11_arrivals :
    iter 136 2279763730 = 1 ∧ iter 277 20517873569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2279763730 ↔ P 20517873569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2279763730 ≠ iter k 20517873569 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 966: u = 7331 + 966*8192 = 7920803, B = 4562382610, arrivals 156/205. -/
theorem cell12_arrivals :
    iter 156 4562382610 = 1 ∧ iter 205 41061443489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4562382610 ↔ P 41061443489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4562382610 ≠ iter k 41061443489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 966: u = 3235 + 966*16384 = 15830179, B = 9118183186, arrivals 138/138. -/
theorem cell13_arrivals :
    iter 138 9118183186 = 1 ∧ iter 138 82063648673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9118183186 ↔ P 82063648673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 103, value 1937. -/
theorem cell13_meet : iter 103 9118183186 = iter 103 82063648673 := by
  decide +kernel
/-- Cell 14 at j = 966: u = 11427 + 966*32768 = 31665315, B = 18239221522, arrivals 177/123. -/
theorem cell14_arrivals :
    iter 177 18239221522 = 1 ∧ iter 123 164152993697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18239221522 ↔ P 164152993697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 18239221522 = iter 176 164152993697 := by
  decide +kernel
/-- Cell 16 at j = 966: u = 27811 + 966*131072 = 126643363, B = 72946577170, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 72946577170 = 1 ∧ iter 141 656519194529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72946577170 ↔ P 656519194529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 57832265. -/
theorem cell16_meet : iter 42 72946577170 = iter 42 656519194529 := by
  decide +kernel
/-- Cell 17 at j = 966: u = 224419 + 966*262144 = 253455523, B = 145990381330, arrivals 142/180. -/
theorem cell17_arrivals :
    iter 142 145990381330 = 1 ∧ iter 180 1313913431969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145990381330 ↔ P 1313913431969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 145990381330 = iter 179 1313913431969 := by
  decide +kernel
/-- Cell 18 at j = 966: u = 93347 + 966*524288 = 506555555, B = 291775999762, arrivals 111/143. -/
theorem cell18_arrivals :
    iter 111 291775999762 = 1 ∧ iter 143 2625983997857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291775999762 ↔ P 2625983997857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 142, value 2. -/
theorem cell18_meet : iter 142 291775999762 = iter 142 2625983997857 := by
  decide +kernel
/-- Cell 28 at j = 966: u = 409824419 + 966*452984832 = 437993172131, B = 252284067147538, arrivals 235/197. -/
theorem cell28_arrivals :
    iter 235 252284067147538 = 1 ∧ iter 197 2270556604327841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252284067147538 ↔ P 2270556604327841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 234, value 2. -/
theorem cell28_meet : iter 234 252284067147538 = iter 234 2270556604327841 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 966: [3, 7, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8909074 ≠ iter k 80181665 ∧
    iter k 142462738 ≠ iter k 1282164641 ∧
    iter k 2279763730 ≠ iter k 20517873569 ∧
    iter k 4562382610 ≠ iter k 41061443489 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ966
