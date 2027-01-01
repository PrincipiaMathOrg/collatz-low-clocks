set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1021.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1021, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1021 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1021.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1021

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










/-- Cell 0 at j = 1021: u = 0 + 1021*2 = 2042, B = 1176274, arrivals 106/114. -/
theorem cell0_arrivals :
    iter 106 1176274 = 1 ∧ iter 114 10586465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176274 ↔ P 10586465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 1176274 = iter 113 10586465 := by
  decide +kernel
/-- Cell 1 at j = 1021: u = 1 + 1021*4 = 4085, B = 2353042, arrivals 88/88. -/
theorem cell1_arrivals :
    iter 88 2353042 = 1 ∧ iter 88 21177377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2353042 ↔ P 21177377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 66, value 533. -/
theorem cell1_meet : iter 66 2353042 = iter 66 21177377 := by
  decide +kernel
/-- Cell 2 at j = 1021: u = 7 + 1021*8 = 8175, B = 4708882, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 4708882 = 1 ∧ iter 92 42379937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4708882 ↔ P 42379937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 63, value 25544. -/
theorem cell2_meet : iter 63 4708882 = iter 63 42379937 := by
  decide +kernel
/-- Cell 3 at j = 1021: u = 11 + 1021*16 = 16347, B = 9415954, arrivals 71/71. -/
theorem cell3_arrivals :
    iter 71 9415954 = 1 ∧ iter 71 84743585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9415954 ↔ P 84743585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 530246. -/
theorem cell3_meet : iter 20 9415954 = iter 20 84743585 := by
  decide +kernel
/-- Cell 4 at j = 1021: u = 19 + 1021*32 = 32691, B = 18830098, arrivals 148/91. -/
theorem cell4_arrivals :
    iter 148 18830098 = 1 ∧ iter 91 169470881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18830098 ↔ P 169470881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18830098 ≠ iter k 169470881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1021: u = 3 + 1021*64 = 65347, B = 37639954, arrivals 122/130. -/
theorem cell5_arrivals :
    iter 122 37639954 = 1 ∧ iter 130 338759585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37639954 ↔ P 338759585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 37639954 = iter 129 338759585 := by
  decide +kernel
/-- Cell 6 at j = 1021: u = 99 + 1021*128 = 130787, B = 75333394, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 75333394 = 1 ∧ iter 93 678000545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75333394 ↔ P 678000545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 9060437. -/
theorem cell6_meet : iter 30 75333394 = iter 30 678000545 := by
  decide +kernel
/-- Cell 7 at j = 1021: u = 35 + 1021*256 = 261411, B = 150572818, arrivals 94/121. -/
theorem cell7_arrivals :
    iter 94 150572818 = 1 ∧ iter 121 1355155361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150572818 ↔ P 1355155361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 150572818 ≠ iter k 1355155361 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1021: u = 419 + 1021*512 = 523171, B = 301346578, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 301346578 = 1 ∧ iter 98 2712119201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301346578 ↔ P 2712119201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 10738757. -/
theorem cell8_meet : iter 27 301346578 = iter 27 2712119201 := by
  decide +kernel
/-- Cell 9 at j = 1021: u = 675 + 1021*1024 = 1046179, B = 602599186, arrivals 153/96. -/
theorem cell9_arrivals :
    iter 153 602599186 = 1 ∧ iter 96 5423392673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602599186 ↔ P 5423392673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 602599186 ≠ iter k 5423392673 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1021: u = 163 + 1021*2048 = 2091171, B = 1204514578, arrivals 127/127. -/
theorem cell10_arrivals :
    iter 127 1204514578 = 1 ∧ iter 127 10840631201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1204514578 ↔ P 10840631201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 104, value 1154. -/
theorem cell10_meet : iter 104 1204514578 = iter 104 10840631201 := by
  decide +kernel
/-- Cell 11 at j = 1021: u = 1187 + 1021*4096 = 4183203, B = 2409525010, arrivals 182/125. -/
theorem cell11_arrivals :
    iter 182 2409525010 = 1 ∧ iter 125 21685725089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2409525010 ↔ P 21685725089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2409525010 ≠ iter k 21685725089 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1021: u = 7331 + 1021*8192 = 8371363, B = 4821905170, arrivals 102/164. -/
theorem cell12_arrivals :
    iter 102 4821905170 = 1 ∧ iter 164 43397146529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4821905170 ↔ P 43397146529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 4821905170 = iter 163 43397146529 := by
  decide +kernel
/-- Cell 13 at j = 1021: u = 3235 + 1021*16384 = 16731299, B = 9637228306, arrivals 100/263. -/
theorem cell13_arrivals :
    iter 100 9637228306 = 1 ∧ iter 263 86735054753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9637228306 ↔ P 86735054753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9637228306 ≠ iter k 86735054753 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1021: u = 11427 + 1021*32768 = 33467555, B = 19277311762, arrivals 204/223. -/
theorem cell14_arrivals :
    iter 204 19277311762 = 1 ∧ iter 223 173495805857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19277311762 ↔ P 173495805857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19277311762 ≠ iter k 173495805857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1021: u = 27811 + 1021*131072 = 133852323, B = 77098938130, arrivals 133/152. -/
theorem cell16_arrivals :
    iter 133 77098938130 = 1 ∧ iter 152 693890443169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77098938130 ↔ P 693890443169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 77098938130 ≠ iter k 693890443169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1021: u = 224419 + 1021*262144 = 267873443, B = 154295103250, arrivals 188/118. -/
theorem cell17_arrivals :
    iter 188 154295103250 = 1 ∧ iter 118 1388655929249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154295103250 ↔ P 1388655929249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 154295103250 = iter 187 1388655929249 := by
  decide +kernel
/-- Cell 18 at j = 1021: u = 93347 + 1021*524288 = 535391395, B = 308385443602, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 308385443602 = 1 ∧ iter 189 2775468992417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308385443602 ↔ P 2775468992417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 79, value 229727. -/
theorem cell18_meet : iter 79 308385443602 = iter 79 2775468992417 := by
  decide +kernel
/-- Cell 28 at j = 1021: u = 409824419 + 1021*452984832 = 462907337891, B = 266634626625298, arrivals 251/148. -/
theorem cell28_arrivals :
    iter 251 266634626625298 = 1 ∧ iter 148 2399711639627681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266634626625298 ↔ P 2399711639627681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 266634626625298 ≠ iter k 2399711639627681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1021: [4, 7, 9, 11, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18830098 ≠ iter k 169470881 ∧
    iter k 150572818 ≠ iter k 1355155361 ∧
    iter k 602599186 ≠ iter k 5423392673 ∧
    iter k 2409525010 ≠ iter k 21685725089 ∧
    iter k 9637228306 ≠ iter k 86735054753 ∧
    iter k 19277311762 ≠ iter k 173495805857 ∧
    iter k 77098938130 ≠ iter k 693890443169 ∧
    iter k 266634626625298 ≠ iter k 2399711639627681 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1021
