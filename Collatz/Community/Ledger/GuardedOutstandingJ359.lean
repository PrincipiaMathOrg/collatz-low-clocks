set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 359.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 359, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 359 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 359.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ359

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










/-- Cell 0 at j = 359: u = 0 + 359*2 = 718, B = 413650, arrivals 122/114. -/
theorem cell0_arrivals :
    iter 122 413650 = 1 ∧ iter 114 3722849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413650 ↔ P 3722849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 413650 = iter 121 3722849 := by
  decide +kernel
/-- Cell 1 at j = 359: u = 1 + 359*4 = 1437, B = 827794, arrivals 96/61. -/
theorem cell1_arrivals :
    iter 96 827794 = 1 ∧ iter 61 7450145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827794 ↔ P 7450145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 827794 ≠ iter k 7450145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 359: u = 7 + 359*8 = 2879, B = 1658386, arrivals 108/108. -/
theorem cell2_arrivals :
    iter 108 1658386 = 1 ∧ iter 108 14925473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1658386 ↔ P 14925473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 33, value 224390. -/
theorem cell2_meet : iter 33 1658386 = iter 33 14925473 := by
  decide +kernel
/-- Cell 3 at j = 359: u = 11 + 359*16 = 5755, B = 3314962, arrivals 63/98. -/
theorem cell3_arrivals :
    iter 63 3314962 = 1 ∧ iter 98 29834657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3314962 ↔ P 29834657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3314962 ≠ iter k 29834657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 359: u = 19 + 359*32 = 11507, B = 6628114, arrivals 80/164. -/
theorem cell4_arrivals :
    iter 80 6628114 = 1 ∧ iter 164 59653025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6628114 ↔ P 59653025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 6628114 = iter 163 59653025 := by
  decide +kernel
/-- Cell 5 at j = 359: u = 3 + 359*64 = 22979, B = 13235986, arrivals 81/165. -/
theorem cell5_arrivals :
    iter 81 13235986 = 1 ∧ iter 165 119123873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13235986 ↔ P 119123873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 13235986 = iter 164 119123873 := by
  decide +kernel
/-- Cell 6 at j = 359: u = 99 + 359*128 = 46051, B = 26525458, arrivals 101/82. -/
theorem cell6_arrivals :
    iter 101 26525458 = 1 ∧ iter 82 238729121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26525458 ↔ P 238729121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 26525458 ≠ iter k 238729121 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 359: u = 35 + 359*256 = 91939, B = 52956946, arrivals 102/121. -/
theorem cell7_arrivals :
    iter 102 52956946 = 1 ∧ iter 121 476612513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52956946 ↔ P 476612513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 52956946 ≠ iter k 476612513 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 359: u = 419 + 359*512 = 184227, B = 106114834, arrivals 122/103. -/
theorem cell8_arrivals :
    iter 122 106114834 = 1 ∧ iter 103 955033505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106114834 ↔ P 955033505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 106114834 ≠ iter k 955033505 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 359: u = 675 + 359*1024 = 368291, B = 212135698, arrivals 104/131. -/
theorem cell9_arrivals :
    iter 104 212135698 = 1 ∧ iter 131 1909221281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212135698 ↔ P 1909221281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 212135698 ≠ iter k 1909221281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 359: u = 163 + 359*2048 = 735395, B = 423587602, arrivals 124/181. -/
theorem cell10_arrivals :
    iter 124 423587602 = 1 ∧ iter 181 3812288417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423587602 ↔ P 3812288417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 423587602 ≠ iter k 3812288417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 359: u = 1187 + 359*4096 = 1471651, B = 847671058, arrivals 71/190. -/
theorem cell11_arrivals :
    iter 71 847671058 = 1 ∧ iter 190 7629039521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847671058 ↔ P 7629039521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 847671058 ≠ iter k 7629039521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 359: u = 7331 + 359*8192 = 2948259, B = 1698197266, arrivals 191/164. -/
theorem cell12_arrivals :
    iter 191 1698197266 = 1 ∧ iter 164 15283775393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1698197266 ↔ P 15283775393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1698197266 ≠ iter k 15283775393 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 359: u = 3235 + 359*16384 = 5885091, B = 3389812498, arrivals 127/108. -/
theorem cell13_arrivals :
    iter 127 3389812498 = 1 ∧ iter 108 30508312481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3389812498 ↔ P 30508312481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3389812498 ≠ iter k 30508312481 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 359: u = 11427 + 359*32768 = 11775139, B = 6782480146, arrivals 166/136. -/
theorem cell14_arrivals :
    iter 166 6782480146 = 1 ∧ iter 136 61042321313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6782480146 ↔ P 61042321313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 6782480146 = iter 165 61042321313 := by
  decide +kernel
/-- Cell 16 at j = 359: u = 27811 + 359*131072 = 47082659, B = 27119611666, arrivals 111/149. -/
theorem cell16_arrivals :
    iter 111 27119611666 = 1 ∧ iter 149 244076504993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27119611666 ↔ P 244076504993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 2. -/
theorem cell16_meet : iter 148 27119611666 = iter 148 244076504993 := by
  decide +kernel
/-- Cell 17 at j = 359: u = 224419 + 359*262144 = 94334115, B = 54336450322, arrivals 77/215. -/
theorem cell17_arrivals :
    iter 77 54336450322 = 1 ∧ iter 215 489028052897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54336450322 ↔ P 489028052897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 54336450322 = iter 214 489028052897 := by
  decide +kernel
/-- Cell 18 at j = 359: u = 93347 + 359*524288 = 188312739, B = 108468137746, arrivals 140/140. -/
theorem cell18_arrivals :
    iter 140 108468137746 = 1 ∧ iter 140 976213239713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108468137746 ↔ P 976213239713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 117, value 344. -/
theorem cell18_meet : iter 117 108468137746 = iter 117 976213239713 := by
  decide +kernel
/-- Cell 28 at j = 359: u = 409824419 + 359*452984832 = 163031379107, B = 93906074365714, arrivals 118/221. -/
theorem cell28_arrivals :
    iter 118 93906074365714 = 1 ∧ iter 221 845154669291425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93906074365714 ↔ P 845154669291425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 93906074365714 ≠ iter k 845154669291425 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 359: [1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 827794 ≠ iter k 7450145 ∧
    iter k 3314962 ≠ iter k 29834657 ∧
    iter k 26525458 ≠ iter k 238729121 ∧
    iter k 52956946 ≠ iter k 476612513 ∧
    iter k 106114834 ≠ iter k 955033505 ∧
    iter k 212135698 ≠ iter k 1909221281 ∧
    iter k 423587602 ≠ iter k 3812288417 ∧
    iter k 847671058 ≠ iter k 7629039521 ∧
    iter k 1698197266 ≠ iter k 15283775393 ∧
    iter k 3389812498 ≠ iter k 30508312481 ∧
    iter k 93906074365714 ≠ iter k 845154669291425 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ359
