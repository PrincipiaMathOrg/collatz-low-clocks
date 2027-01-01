set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1172.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1172, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1172 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1172.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1172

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










/-- Cell 0 at j = 1172: u = 0 + 1172*2 = 2344, B = 1350226, arrivals 76/168. -/
theorem cell0_arrivals :
    iter 76 1350226 = 1 ∧ iter 168 12152033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1350226 ↔ P 12152033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 1350226 = iter 167 12152033 := by
  decide +kernel
/-- Cell 1 at j = 1172: u = 1 + 1172*4 = 4689, B = 2700946, arrivals 61/61. -/
theorem cell1_arrivals :
    iter 61 2700946 = 1 ∧ iter 61 24308513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2700946 ↔ P 24308513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 128. -/
theorem cell1_meet : iter 54 2700946 = iter 54 24308513 := by
  decide +kernel
/-- Cell 2 at j = 1172: u = 7 + 1172*8 = 9383, B = 5404690, arrivals 132/235. -/
theorem cell2_arrivals :
    iter 132 5404690 = 1 ∧ iter 235 48642209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5404690 ↔ P 48642209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5404690 ≠ iter k 48642209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1172: u = 11 + 1172*16 = 18763, B = 10807570, arrivals 133/152. -/
theorem cell3_arrivals :
    iter 133 10807570 = 1 ∧ iter 152 97268129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10807570 ↔ P 97268129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10807570 ≠ iter k 97268129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1172: u = 19 + 1172*32 = 37523, B = 21613330, arrivals 64/96. -/
theorem cell4_arrivals :
    iter 64 21613330 = 1 ∧ iter 96 194519969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21613330 ↔ P 194519969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 95, value 2. -/
theorem cell4_meet : iter 95 21613330 = iter 95 194519969 := by
  decide +kernel
/-- Cell 5 at j = 1172: u = 3 + 1172*64 = 75011, B = 43206418, arrivals 100/116. -/
theorem cell5_arrivals :
    iter 100 43206418 = 1 ∧ iter 116 388857761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43206418 ↔ P 388857761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 115, value 2. -/
theorem cell5_meet : iter 115 43206418 = iter 115 388857761 := by
  decide +kernel
/-- Cell 6 at j = 1172: u = 99 + 1172*128 = 150115, B = 86466322, arrivals 66/166. -/
theorem cell6_arrivals :
    iter 66 86466322 = 1 ∧ iter 166 778196897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86466322 ↔ P 778196897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 86466322 = iter 165 778196897 := by
  decide +kernel
/-- Cell 7 at j = 1172: u = 35 + 1172*256 = 300067, B = 172838674, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 172838674 = 1 ∧ iter 99 1555548065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172838674 ↔ P 1555548065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17303384. -/
theorem cell7_meet : iter 16 172838674 = iter 16 1555548065 := by
  decide +kernel
/-- Cell 8 at j = 1172: u = 419 + 1172*512 = 600483, B = 345878290, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 345878290 = 1 ∧ iter 119 3112904609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345878290 ↔ P 3112904609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 51, value 43382. -/
theorem cell8_meet : iter 51 345878290 = iter 51 3112904609 := by
  decide +kernel
/-- Cell 9 at j = 1172: u = 675 + 1172*1024 = 1200803, B = 691662610, arrivals 139/85. -/
theorem cell9_arrivals :
    iter 139 691662610 = 1 ∧ iter 85 6224963489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691662610 ↔ P 6224963489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 691662610 = iter 138 6224963489 := by
  decide +kernel
/-- Cell 10 at j = 1172: u = 163 + 1172*2048 = 2400419, B = 1382641426, arrivals 121/281. -/
theorem cell10_arrivals :
    iter 121 1382641426 = 1 ∧ iter 281 12443772833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1382641426 ↔ P 12443772833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 280, value 2. -/
theorem cell10_meet : iter 280 1382641426 = iter 280 12443772833 := by
  decide +kernel
/-- Cell 11 at j = 1172: u = 1187 + 1172*4096 = 4801699, B = 2765778706, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 2765778706 = 1 ∧ iter 141 24892008353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2765778706 ↔ P 24892008353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 8930. -/
theorem cell11_meet : iter 107 2765778706 = iter 107 24892008353 := by
  decide +kernel
/-- Cell 12 at j = 1172: u = 7331 + 1172*8192 = 9608355, B = 5534412562, arrivals 161/156. -/
theorem cell12_arrivals :
    iter 161 5534412562 = 1 ∧ iter 156 49809713057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5534412562 ↔ P 49809713057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5534412562 ≠ iter k 49809713057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1172: u = 3235 + 1172*16384 = 19205283, B = 11062243090, arrivals 208/208. -/
theorem cell13_arrivals :
    iter 208 11062243090 = 1 ∧ iter 208 99560187809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11062243090 ↔ P 99560187809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 49948913. -/
theorem cell13_meet : iter 49 11062243090 = iter 49 99560187809 := by
  decide +kernel
/-- Cell 14 at j = 1172: u = 11427 + 1172*32768 = 38415523, B = 22127341330, arrivals 212/144. -/
theorem cell14_arrivals :
    iter 212 22127341330 = 1 ∧ iter 144 199146071969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22127341330 ↔ P 199146071969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 22127341330 = iter 211 199146071969 := by
  decide +kernel
/-- Cell 16 at j = 1172: u = 27811 + 1172*131072 = 153644195, B = 88499056402, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 88499056402 = 1 ∧ iter 184 796491507617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88499056402 ↔ P 796491507617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 841947797. -/
theorem cell16_meet : iter 40 88499056402 = iter 40 796491507617 := by
  decide +kernel
/-- Cell 17 at j = 1172: u = 224419 + 1172*262144 = 307457187, B = 177095339794, arrivals 109/177. -/
theorem cell17_arrivals :
    iter 109 177095339794 = 1 ∧ iter 177 1593858058145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177095339794 ↔ P 1593858058145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 177095339794 = iter 176 1593858058145 := by
  decide +kernel
/-- Cell 18 at j = 1172: u = 93347 + 1172*524288 = 614558883, B = 353985916690, arrivals 113/148. -/
theorem cell18_arrivals :
    iter 113 353985916690 = 1 ∧ iter 148 3185873250209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353985916690 ↔ P 3185873250209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 353985916690 ≠ iter k 3185873250209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1172: u = 409824419 + 1172*452984832 = 531308047523, B = 306033435373330, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 306033435373330 = 1 ∧ iter 167 2754300918359969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306033435373330 ↔ P 2754300918359969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 156, value 227. -/
theorem cell28_meet : iter 156 306033435373330 = iter 156 2754300918359969 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1172: [2, 3, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5404690 ≠ iter k 48642209 ∧
    iter k 10807570 ≠ iter k 97268129 ∧
    iter k 5534412562 ≠ iter k 49809713057 ∧
    iter k 353985916690 ≠ iter k 3185873250209 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1172
