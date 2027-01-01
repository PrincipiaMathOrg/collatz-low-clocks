set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 950.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 950, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 950 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 950.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ950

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










/-- Cell 0 at j = 950: u = 0 + 950*2 = 1900, B = 1094482, arrivals 63/112. -/
theorem cell0_arrivals :
    iter 63 1094482 = 1 ∧ iter 112 9850337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094482 ↔ P 9850337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1094482 ≠ iter k 9850337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 950: u = 1 + 950*4 = 3801, B = 2189458, arrivals 110/118. -/
theorem cell1_arrivals :
    iter 110 2189458 = 1 ∧ iter 118 19705121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2189458 ↔ P 19705121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 2189458 = iter 117 19705121 := by
  decide +kernel
/-- Cell 2 at j = 950: u = 7 + 950*8 = 7607, B = 4381714, arrivals 111/130. -/
theorem cell2_arrivals :
    iter 111 4381714 = 1 ∧ iter 130 39435425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4381714 ↔ P 39435425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4381714 ≠ iter k 39435425 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 950: u = 11 + 950*16 = 15211, B = 8761618, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 8761618 = 1 ∧ iter 101 78854561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8761618 ↔ P 78854561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 148187. -/
theorem cell3_meet : iter 36 8761618 = iter 36 78854561 := by
  decide +kernel
/-- Cell 4 at j = 950: u = 19 + 950*32 = 30419, B = 17521426, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 17521426 = 1 ∧ iter 121 157692833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17521426 ↔ P 157692833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 20. -/
theorem cell4_meet : iter 115 17521426 = iter 115 157692833 := by
  decide +kernel
/-- Cell 5 at j = 950: u = 3 + 950*64 = 60803, B = 35022610, arrivals 114/133. -/
theorem cell5_arrivals :
    iter 114 35022610 = 1 ∧ iter 133 315203489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35022610 ↔ P 315203489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 35022610 ≠ iter k 315203489 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 950: u = 99 + 950*128 = 121699, B = 70098706, arrivals 134/104. -/
theorem cell6_arrivals :
    iter 134 70098706 = 1 ∧ iter 104 630888353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70098706 ↔ P 630888353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 70098706 = iter 133 630888353 := by
  decide +kernel
/-- Cell 7 at j = 950: u = 35 + 950*256 = 243235, B = 140103442, arrivals 135/162. -/
theorem cell7_arrivals :
    iter 135 140103442 = 1 ∧ iter 162 1260930977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140103442 ↔ P 1260930977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 140103442 ≠ iter k 1260930977 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 950: u = 419 + 950*512 = 486819, B = 280407826, arrivals 136/247. -/
theorem cell8_arrivals :
    iter 136 280407826 = 1 ∧ iter 247 2523670433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280407826 ↔ P 2523670433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 280407826 ≠ iter k 2523670433 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 950: u = 675 + 950*1024 = 973475, B = 560721682, arrivals 126/210. -/
theorem cell9_arrivals :
    iter 126 560721682 = 1 ∧ iter 210 5046495137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560721682 ↔ P 5046495137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 209, value 2. -/
theorem cell9_meet : iter 209 560721682 = iter 209 5046495137 := by
  decide +kernel
/-- Cell 10 at j = 950: u = 163 + 950*2048 = 1945763, B = 1120759570, arrivals 165/122. -/
theorem cell10_arrivals :
    iter 165 1120759570 = 1 ∧ iter 122 10086836129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120759570 ↔ P 10086836129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1120759570 ≠ iter k 10086836129 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 950: u = 1187 + 950*4096 = 3892387, B = 2242014994, arrivals 166/123. -/
theorem cell11_arrivals :
    iter 166 2242014994 = 1 ∧ iter 123 20178134945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2242014994 ↔ P 20178134945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2242014994 ≠ iter k 20178134945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 950: u = 7331 + 950*8192 = 7789731, B = 4486885138, arrivals 140/148. -/
theorem cell12_arrivals :
    iter 140 4486885138 = 1 ∧ iter 148 40381966241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4486885138 ↔ P 40381966241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 4486885138 = iter 147 40381966241 := by
  decide +kernel
/-- Cell 13 at j = 950: u = 3235 + 950*16384 = 15568035, B = 8967188242, arrivals 122/195. -/
theorem cell13_arrivals :
    iter 122 8967188242 = 1 ∧ iter 195 80704694177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8967188242 ↔ P 80704694177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8967188242 ≠ iter k 80704694177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 950: u = 11427 + 950*32768 = 31141027, B = 17937231634, arrivals 318/215. -/
theorem cell14_arrivals :
    iter 318 17937231634 = 1 ∧ iter 215 161435084705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17937231634 ↔ P 161435084705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17937231634 ≠ iter k 161435084705 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 950: u = 27811 + 950*131072 = 124546211, B = 71738617618, arrivals 217/217. -/
theorem cell16_arrivals :
    iter 217 71738617618 = 1 ∧ iter 217 645647558561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71738617618 ↔ P 645647558561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 9479099. -/
theorem cell16_meet : iter 43 71738617618 = iter 43 645647558561 := by
  decide +kernel
/-- Cell 17 at j = 950: u = 224419 + 950*262144 = 249261219, B = 143574462226, arrivals 153/115. -/
theorem cell17_arrivals :
    iter 153 143574462226 = 1 ∧ iter 115 1292170160033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143574462226 ↔ P 1292170160033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 152, value 2. -/
theorem cell17_meet : iter 152 143574462226 = iter 152 1292170160033 := by
  decide +kernel
/-- Cell 18 at j = 950: u = 93347 + 950*524288 = 498166947, B = 286944161554, arrivals 181/130. -/
theorem cell18_arrivals :
    iter 181 286944161554 = 1 ∧ iter 130 2582497453985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286944161554 ↔ P 2582497453985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 286944161554 ≠ iter k 2582497453985 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 950: u = 409824419 + 950*452984832 = 430745414819, B = 248109358935826, arrivals 159/151. -/
theorem cell28_arrivals :
    iter 159 248109358935826 = 1 ∧ iter 151 2232984230422433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248109358935826 ↔ P 2232984230422433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 158, value 2. -/
theorem cell28_meet : iter 158 248109358935826 = iter 158 2232984230422433 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 950: [0, 2, 5, 7, 8, 10, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1094482 ≠ iter k 9850337 ∧
    iter k 4381714 ≠ iter k 39435425 ∧
    iter k 35022610 ≠ iter k 315203489 ∧
    iter k 140103442 ≠ iter k 1260930977 ∧
    iter k 280407826 ≠ iter k 2523670433 ∧
    iter k 1120759570 ≠ iter k 10086836129 ∧
    iter k 2242014994 ≠ iter k 20178134945 ∧
    iter k 8967188242 ≠ iter k 80704694177 ∧
    iter k 17937231634 ≠ iter k 161435084705 ∧
    iter k 286944161554 ≠ iter k 2582497453985 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ950
