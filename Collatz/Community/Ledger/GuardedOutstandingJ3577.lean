set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3577.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3577, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3577 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3577.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3577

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










/-- Cell 0 at j = 3577: u = 0 + 3577*2 = 7154, B = 4120786, arrivals 130/95. -/
theorem cell0_arrivals :
    iter 130 4120786 = 1 ∧ iter 95 37087073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4120786 ↔ P 37087073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4120786 ≠ iter k 37087073 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3577: u = 1 + 3577*4 = 14309, B = 8242066, arrivals 42/139. -/
theorem cell1_arrivals :
    iter 42 8242066 = 1 ∧ iter 139 74178593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8242066 ↔ P 74178593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8242066 ≠ iter k 74178593 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3577: u = 7 + 3577*8 = 28623, B = 16486930, arrivals 75/113. -/
theorem cell2_arrivals :
    iter 75 16486930 = 1 ∧ iter 113 148382369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16486930 ↔ P 148382369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 16486930 = iter 112 148382369 := by
  decide +kernel
/-- Cell 3 at j = 3577: u = 11 + 3577*16 = 57243, B = 32972050, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 32972050 = 1 ∧ iter 114 296748449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32972050 ↔ P 296748449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 4699955. -/
theorem cell3_meet : iter 25 32972050 = iter 25 296748449 := by
  decide +kernel
/-- Cell 4 at j = 3577: u = 19 + 3577*32 = 114483, B = 65942290, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 65942290 = 1 ∧ iter 134 593480609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65942290 ↔ P 593480609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 991370. -/
theorem cell4_meet : iter 33 65942290 = iter 33 593480609 := by
  decide +kernel
/-- Cell 5 at j = 3577: u = 3 + 3577*64 = 228931, B = 131864338, arrivals 143/81. -/
theorem cell5_arrivals :
    iter 143 131864338 = 1 ∧ iter 81 1186779041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131864338 ↔ P 1186779041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 131864338 = iter 142 1186779041 := by
  decide +kernel
/-- Cell 6 at j = 3577: u = 99 + 3577*128 = 457955, B = 263782162, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 263782162 = 1 ∧ iter 117 2374039457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263782162 ↔ P 2374039457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 29709002. -/
theorem cell6_meet : iter 19 263782162 = iter 19 2374039457 := by
  decide +kernel
/-- Cell 7 at j = 3577: u = 35 + 3577*256 = 915747, B = 527470354, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 527470354 = 1 ∧ iter 137 4747233185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527470354 ↔ P 4747233185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 79209893. -/
theorem cell7_meet : iter 17 527470354 = iter 17 4747233185 := by
  decide +kernel
/-- Cell 8 at j = 3577: u = 419 + 3577*512 = 1831843, B = 1055141650, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1055141650 = 1 ∧ iter 119 9496274849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055141650 ↔ P 9496274849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 104, value 38. -/
theorem cell8_meet : iter 104 1055141650 = iter 104 9496274849 := by
  decide +kernel
/-- Cell 9 at j = 3577: u = 675 + 3577*1024 = 3663523, B = 2110189330, arrivals 139/101. -/
theorem cell9_arrivals :
    iter 139 2110189330 = 1 ∧ iter 101 18991703969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2110189330 ↔ P 18991703969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 2110189330 = iter 138 18991703969 := by
  decide +kernel
/-- Cell 10 at j = 3577: u = 163 + 3577*2048 = 7325859, B = 4219694866, arrivals 86/151. -/
theorem cell10_arrivals :
    iter 86 4219694866 = 1 ∧ iter 151 37977253793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4219694866 ↔ P 37977253793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4219694866 ≠ iter k 37977253793 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3577: u = 1187 + 3577*4096 = 14652579, B = 8439885586, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8439885586 = 1 ∧ iter 122 75958970273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8439885586 ↔ P 75958970273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 133672394. -/
theorem cell11_meet : iter 25 8439885586 = iter 25 75958970273 := by
  decide +kernel
/-- Cell 12 at j = 3577: u = 7331 + 3577*8192 = 29310115, B = 16882626322, arrivals 107/180. -/
theorem cell12_arrivals :
    iter 107 16882626322 = 1 ∧ iter 180 151943636897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16882626322 ↔ P 151943636897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16882626322 ≠ iter k 151943636897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3577: u = 3235 + 3577*16384 = 58608803, B = 33758670610, arrivals 151/154. -/
theorem cell13_arrivals :
    iter 151 33758670610 = 1 ∧ iter 154 303828035489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33758670610 ↔ P 303828035489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33758670610 ≠ iter k 303828035489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3577: u = 11427 + 3577*32768 = 117222563, B = 67520196370, arrivals 152/285. -/
theorem cell14_arrivals :
    iter 152 67520196370 = 1 ∧ iter 285 607681767329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67520196370 ↔ P 607681767329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67520196370 ≠ iter k 607681767329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3577: u = 27811 + 3577*131072 = 468872355, B = 270070476562, arrivals 173/127. -/
theorem cell16_arrivals :
    iter 173 270070476562 = 1 ∧ iter 127 2430634289057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270070476562 ↔ P 2430634289057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 270070476562 = iter 172 2430634289057 := by
  decide +kernel
/-- Cell 17 at j = 3577: u = 224419 + 3577*262144 = 937913507, B = 540238180114, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 540238180114 = 1 ∧ iter 174 4862143621025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540238180114 ↔ P 4862143621025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 150, value 692. -/
theorem cell17_meet : iter 150 540238180114 = iter 150 4862143621025 := by
  decide +kernel
/-- Cell 18 at j = 3577: u = 93347 + 3577*524288 = 1875471523, B = 1080271597330, arrivals 175/270. -/
theorem cell18_arrivals :
    iter 175 1080271597330 = 1 ∧ iter 270 9722444375969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080271597330 ↔ P 9722444375969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1080271597330 ≠ iter k 9722444375969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3577: u = 409824419 + 3577*452984832 = 1620736568483, B = 933544263446290, arrivals 237/405. -/
theorem cell28_arrivals :
    iter 237 933544263446290 = 1 ∧ iter 405 8401898371016609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933544263446290 ↔ P 8401898371016609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 404, value 2. -/
theorem cell28_meet : iter 404 933544263446290 = iter 404 8401898371016609 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3577: [0, 1, 10, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4120786 ≠ iter k 37087073 ∧
    iter k 8242066 ≠ iter k 74178593 ∧
    iter k 4219694866 ≠ iter k 37977253793 ∧
    iter k 16882626322 ≠ iter k 151943636897 ∧
    iter k 33758670610 ≠ iter k 303828035489 ∧
    iter k 67520196370 ≠ iter k 607681767329 ∧
    iter k 1080271597330 ≠ iter k 9722444375969 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3577
