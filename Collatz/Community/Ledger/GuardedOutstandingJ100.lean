set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 100.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 100, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 100 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 100.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ100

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










/-- Cell 0 at j = 100: u = 0 + 100*2 = 200, B = 115282, arrivals 109/90. -/
theorem cell0_arrivals :
    iter 109 115282 = 1 ∧ iter 90 1037537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115282 ↔ P 1037537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 115282 ≠ iter k 1037537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 100: u = 1 + 100*4 = 401, B = 231058, arrivals 37/156. -/
theorem cell1_arrivals :
    iter 37 231058 = 1 ∧ iter 156 2079521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231058 ↔ P 2079521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 231058 ≠ iter k 2079521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 100: u = 7 + 100*8 = 807, B = 464914, arrivals 111/122. -/
theorem cell2_arrivals :
    iter 111 464914 = 1 ∧ iter 122 4184225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464914 ↔ P 4184225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 464914 ≠ iter k 4184225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 100: u = 11 + 100*16 = 1611, B = 928018, arrivals 139/120. -/
theorem cell3_arrivals :
    iter 139 928018 = 1 ∧ iter 120 8352161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928018 ↔ P 8352161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 928018 ≠ iter k 8352161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 100: u = 19 + 100*32 = 3219, B = 1854226, arrivals 113/75. -/
theorem cell4_arrivals :
    iter 113 1854226 = 1 ∧ iter 75 16688033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1854226 ↔ P 16688033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 2. -/
theorem cell4_meet : iter 112 1854226 = iter 112 16688033 := by
  decide +kernel
/-- Cell 5 at j = 100: u = 3 + 100*64 = 6403, B = 3688210, arrivals 171/60. -/
theorem cell5_arrivals :
    iter 171 3688210 = 1 ∧ iter 60 33193889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3688210 ↔ P 33193889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3688210 ≠ iter k 33193889 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 100: u = 99 + 100*128 = 12899, B = 7429906, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 7429906 = 1 ∧ iter 96 66869153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7429906 ↔ P 66869153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 20945. -/
theorem cell6_meet : iter 37 7429906 = iter 37 66869153 := by
  decide +kernel
/-- Cell 7 at j = 100: u = 35 + 100*256 = 25635, B = 14765842, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 14765842 = 1 ∧ iter 154 132892577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14765842 ↔ P 132892577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1478252. -/
theorem cell7_meet : iter 16 14765842 = iter 16 132892577 := by
  decide +kernel
/-- Cell 8 at j = 100: u = 419 + 100*512 = 51619, B = 29732626, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 29732626 = 1 ∧ iter 128 267593633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29732626 ↔ P 267593633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 706367. -/
theorem cell8_meet : iter 26 29732626 = iter 26 267593633 := by
  decide +kernel
/-- Cell 9 at j = 100: u = 675 + 100*1024 = 103075, B = 59371282, arrivals 126/202. -/
theorem cell9_arrivals :
    iter 126 59371282 = 1 ∧ iter 202 534341537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59371282 ↔ P 534341537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 201, value 2. -/
theorem cell9_meet : iter 201 59371282 = iter 201 534341537 := by
  decide +kernel
/-- Cell 10 at j = 100: u = 163 + 100*2048 = 204963, B = 118058770, arrivals 65/119. -/
theorem cell10_arrivals :
    iter 65 118058770 = 1 ∧ iter 119 1062528929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118058770 ↔ P 1062528929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 118, value 2. -/
theorem cell10_meet : iter 118 118058770 = iter 118 1062528929 := by
  decide +kernel
/-- Cell 11 at j = 100: u = 1187 + 100*4096 = 410787, B = 236613394, arrivals 131/101. -/
theorem cell11_arrivals :
    iter 131 236613394 = 1 ∧ iter 101 2129520545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236613394 ↔ P 2129520545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 130, value 2. -/
theorem cell11_meet : iter 130 236613394 = iter 130 2129520545 := by
  decide +kernel
/-- Cell 12 at j = 100: u = 7331 + 100*8192 = 826531, B = 476081938, arrivals 102/102. -/
theorem cell12_arrivals :
    iter 102 476081938 = 1 ∧ iter 102 4284737441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476081938 ↔ P 4284737441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 80, value 533. -/
theorem cell12_meet : iter 80 476081938 = iter 80 4284737441 := by
  decide +kernel
/-- Cell 13 at j = 100: u = 3235 + 100*16384 = 1641635, B = 945581842, arrivals 149/206. -/
theorem cell13_arrivals :
    iter 149 945581842 = 1 ∧ iter 206 8510236577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945581842 ↔ P 8510236577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 945581842 ≠ iter k 8510236577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 100: u = 11427 + 100*32768 = 3288227, B = 1894018834, arrivals 118/150. -/
theorem cell14_arrivals :
    iter 118 1894018834 = 1 ∧ iter 150 17046169505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1894018834 ↔ P 17046169505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 1894018834 = iter 149 17046169505 := by
  decide +kernel
/-- Cell 16 at j = 100: u = 27811 + 100*131072 = 13135011, B = 7565766418, arrivals 163/136. -/
theorem cell16_arrivals :
    iter 163 7565766418 = 1 ∧ iter 136 68091897761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7565766418 ↔ P 68091897761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 7565766418 ≠ iter k 68091897761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 100: u = 224419 + 100*262144 = 26438819, B = 15228759826, arrivals 107/164. -/
theorem cell17_arrivals :
    iter 107 15228759826 = 1 ∧ iter 164 137058838433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15228759826 ↔ P 137058838433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 15228759826 ≠ iter k 137058838433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 100: u = 93347 + 100*524288 = 52522147, B = 30252756754, arrivals 165/211. -/
theorem cell18_arrivals :
    iter 165 30252756754 = 1 ∧ iter 211 272274810785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30252756754 ↔ P 272274810785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 30252756754 = iter 210 272274810785 := by
  decide +kernel
/-- Cell 28 at j = 100: u = 409824419 + 100*452984832 = 45708307619, B = 26327985188626, arrivals 159/189. -/
theorem cell28_arrivals :
    iter 159 26327985188626 = 1 ∧ iter 189 236951866697633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26327985188626 ↔ P 236951866697633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 188, value 2. -/
theorem cell28_meet : iter 188 26327985188626 = iter 188 236951866697633 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 100: [0, 1, 2, 3, 5, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 115282 ≠ iter k 1037537 ∧
    iter k 231058 ≠ iter k 2079521 ∧
    iter k 464914 ≠ iter k 4184225 ∧
    iter k 928018 ≠ iter k 8352161 ∧
    iter k 3688210 ≠ iter k 33193889 ∧
    iter k 945581842 ≠ iter k 8510236577 ∧
    iter k 7565766418 ≠ iter k 68091897761 ∧
    iter k 15228759826 ≠ iter k 137058838433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ100
