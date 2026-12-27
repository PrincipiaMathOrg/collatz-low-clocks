set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 746.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 746, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 746 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 746.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ746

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










/-- Cell 0 at j = 746: u = 0 + 746*2 = 1492, B = 859474, arrivals 77/88. -/
theorem cell0_arrivals :
    iter 77 859474 = 1 ∧ iter 88 7735265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859474 ↔ P 7735265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 859474 ≠ iter k 7735265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 746: u = 1 + 746*4 = 2985, B = 1719442, arrivals 124/135. -/
theorem cell1_arrivals :
    iter 124 1719442 = 1 ∧ iter 135 15474977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1719442 ↔ P 15474977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1719442 ≠ iter k 15474977 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 746: u = 7 + 746*8 = 5975, B = 3441682, arrivals 87/125. -/
theorem cell2_arrivals :
    iter 87 3441682 = 1 ∧ iter 125 30975137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3441682 ↔ P 30975137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 3441682 = iter 124 30975137 := by
  decide +kernel
/-- Cell 3 at j = 746: u = 11 + 746*16 = 11947, B = 6881554, arrivals 164/164. -/
theorem cell3_arrivals :
    iter 164 6881554 = 1 ∧ iter 164 61933985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6881554 ↔ P 61933985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 35, value 232778. -/
theorem cell3_meet : iter 35 6881554 = iter 35 61933985 := by
  decide +kernel
/-- Cell 4 at j = 746: u = 19 + 746*32 = 23891, B = 13761298, arrivals 73/57. -/
theorem cell4_arrivals :
    iter 73 13761298 = 1 ∧ iter 57 123851681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13761298 ↔ P 123851681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 72, value 2. -/
theorem cell4_meet : iter 72 13761298 = iter 72 123851681 := by
  decide +kernel
/-- Cell 5 at j = 746: u = 3 + 746*64 = 47747, B = 27502354, arrivals 139/139. -/
theorem cell5_arrivals :
    iter 139 27502354 = 1 ∧ iter 139 247521185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27502354 ↔ P 247521185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 14735. -/
theorem cell5_meet : iter 60 27502354 = iter 60 247521185 := by
  decide +kernel
/-- Cell 6 at j = 746: u = 99 + 746*128 = 95587, B = 55058194, arrivals 91/91. -/
theorem cell6_arrivals :
    iter 91 55058194 = 1 ∧ iter 91 495523745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55058194 ↔ P 495523745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 6976172. -/
theorem cell6_meet : iter 22 55058194 = iter 22 495523745 := by
  decide +kernel
/-- Cell 7 at j = 746: u = 35 + 746*256 = 191011, B = 110022418, arrivals 141/149. -/
theorem cell7_arrivals :
    iter 141 110022418 = 1 ∧ iter 149 990201761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110022418 ↔ P 990201761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 148, value 2. -/
theorem cell7_meet : iter 148 110022418 = iter 148 990201761 := by
  decide +kernel
/-- Cell 8 at j = 746: u = 419 + 746*512 = 382371, B = 220245778, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 220245778 = 1 ∧ iter 96 1982212001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220245778 ↔ P 1982212001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 55812665. -/
theorem cell8_meet : iter 21 220245778 = iter 21 1982212001 := by
  decide +kernel
/-- Cell 9 at j = 746: u = 675 + 746*1024 = 764579, B = 440397586, arrivals 132/151. -/
theorem cell9_arrivals :
    iter 132 440397586 = 1 ∧ iter 151 3963578273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440397586 ↔ P 3963578273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 440397586 ≠ iter k 3963578273 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 746: u = 163 + 746*2048 = 1527971, B = 880111378, arrivals 133/114. -/
theorem cell10_arrivals :
    iter 133 880111378 = 1 ∧ iter 114 7921002401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880111378 ↔ P 7921002401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 880111378 ≠ iter k 7921002401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 746: u = 1187 + 746*4096 = 3056803, B = 1760718610, arrivals 134/115. -/
theorem cell11_arrivals :
    iter 134 1760718610 = 1 ∧ iter 115 15846467489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1760718610 ↔ P 15846467489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1760718610 ≠ iter k 15846467489 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 746: u = 7331 + 746*8192 = 6118563, B = 3524292370, arrivals 81/135. -/
theorem cell12_arrivals :
    iter 81 3524292370 = 1 ∧ iter 135 31718631329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3524292370 ↔ P 31718631329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 2. -/
theorem cell12_meet : iter 134 3524292370 = iter 134 31718631329 := by
  decide +kernel
/-- Cell 13 at j = 746: u = 3235 + 746*16384 = 12225699, B = 7042002706, arrivals 101/136. -/
theorem cell13_arrivals :
    iter 101 7042002706 = 1 ∧ iter 136 63378024353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7042002706 ↔ P 63378024353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7042002706 ≠ iter k 63378024353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 746: u = 11427 + 746*32768 = 24456355, B = 14086860562, arrivals 156/118. -/
theorem cell14_arrivals :
    iter 156 14086860562 = 1 ∧ iter 118 126781745057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14086860562 ↔ P 126781745057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 14086860562 = iter 155 126781745057 := by
  decide +kernel
/-- Cell 16 at j = 746: u = 27811 + 746*131072 = 97807523, B = 56337133330, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 56337133330 = 1 ∧ iter 139 507034199969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56337133330 ↔ P 507034199969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 117, value 533. -/
theorem cell16_meet : iter 117 56337133330 = iter 117 507034199969 := by
  decide +kernel
/-- Cell 17 at j = 746: u = 224419 + 746*262144 = 195783843, B = 112771493650, arrivals 105/281. -/
theorem cell17_arrivals :
    iter 105 112771493650 = 1 ∧ iter 281 1014943442849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112771493650 ↔ P 1014943442849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 280, value 2. -/
theorem cell17_meet : iter 280 112771493650 = iter 280 1014943442849 := by
  decide +kernel
/-- Cell 18 at j = 746: u = 93347 + 746*524288 = 391212195, B = 225338224402, arrivals 141/141. -/
theorem cell18_arrivals :
    iter 141 225338224402 = 1 ∧ iter 141 2028044019617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225338224402 ↔ P 2028044019617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 38. -/
theorem cell18_meet : iter 126 225338224402 = iter 126 2028044019617 := by
  decide +kernel
/-- Cell 28 at j = 746: u = 409824419 + 746*452984832 = 338336509091, B = 194881829236498, arrivals 249/287. -/
theorem cell28_arrivals :
    iter 249 194881829236498 = 1 ∧ iter 287 1753936463128481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194881829236498 ↔ P 1753936463128481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 286, value 2. -/
theorem cell28_meet : iter 286 194881829236498 = iter 286 1753936463128481 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 746: [0, 1, 9, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 859474 ≠ iter k 7735265 ∧
    iter k 1719442 ≠ iter k 15474977 ∧
    iter k 440397586 ≠ iter k 3963578273 ∧
    iter k 880111378 ≠ iter k 7921002401 ∧
    iter k 1760718610 ≠ iter k 15846467489 ∧
    iter k 7042002706 ≠ iter k 63378024353 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ746
