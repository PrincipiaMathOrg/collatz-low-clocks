set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2058.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2058, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2058 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2058.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2058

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










/-- Cell 0 at j = 2058: u = 0 + 2058*2 = 4116, B = 2370898, arrivals 99/164. -/
theorem cell0_arrivals :
    iter 99 2370898 = 1 ∧ iter 164 21338081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2370898 ↔ P 21338081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2370898 ≠ iter k 21338081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2058: u = 1 + 2058*4 = 8233, B = 4742290, arrivals 211/70. -/
theorem cell1_arrivals :
    iter 211 4742290 = 1 ∧ iter 70 42680609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4742290 ↔ P 42680609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4742290 ≠ iter k 42680609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2058: u = 7 + 2058*8 = 16471, B = 9487378, arrivals 71/212. -/
theorem cell2_arrivals :
    iter 71 9487378 = 1 ∧ iter 212 85386401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9487378 ↔ P 85386401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9487378 ≠ iter k 85386401 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2058: u = 11 + 2058*16 = 32939, B = 18972946, arrivals 72/156. -/
theorem cell3_arrivals :
    iter 72 18972946 = 1 ∧ iter 156 170756513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18972946 ↔ P 170756513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 18972946 = iter 155 170756513 := by
  decide +kernel
/-- Cell 4 at j = 2058: u = 19 + 2058*32 = 65875, B = 37944082, arrivals 103/103. -/
theorem cell4_arrivals :
    iter 103 37944082 = 1 ∧ iter 103 341496737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37944082 ↔ P 341496737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 74, value 911. -/
theorem cell4_meet : iter 74 37944082 = iter 74 341496737 := by
  decide +kernel
/-- Cell 5 at j = 2058: u = 3 + 2058*64 = 131715, B = 75867922, arrivals 104/93. -/
theorem cell5_arrivals :
    iter 104 75867922 = 1 ∧ iter 93 682811297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75867922 ↔ P 682811297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 75867922 ≠ iter k 682811297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2058: u = 99 + 2058*128 = 263523, B = 151789330, arrivals 216/205. -/
theorem cell6_arrivals :
    iter 216 151789330 = 1 ∧ iter 205 1366103969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151789330 ↔ P 1366103969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 151789330 ≠ iter k 1366103969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2058: u = 35 + 2058*256 = 526883, B = 303484690, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 303484690 = 1 ∧ iter 125 2731362209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303484690 ↔ P 2731362209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 9613289. -/
theorem cell7_meet : iter 24 303484690 = iter 24 2731362209 := by
  decide +kernel
/-- Cell 8 at j = 2058: u = 419 + 2058*512 = 1054115, B = 607170322, arrivals 142/80. -/
theorem cell8_arrivals :
    iter 142 607170322 = 1 ∧ iter 80 5464532897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607170322 ↔ P 5464532897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 607170322 = iter 141 5464532897 := by
  decide +kernel
/-- Cell 9 at j = 2058: u = 675 + 2058*1024 = 2108067, B = 1214246674, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 1214246674 = 1 ∧ iter 116 10928220065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214246674 ↔ P 10928220065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 43270769. -/
theorem cell9_meet : iter 27 1214246674 = iter 27 10928220065 := by
  decide +kernel
/-- Cell 10 at j = 2058: u = 163 + 2058*2048 = 4214947, B = 2427809554, arrivals 144/193. -/
theorem cell10_arrivals :
    iter 144 2427809554 = 1 ∧ iter 193 21850285985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2427809554 ↔ P 21850285985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2427809554 ≠ iter k 21850285985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2058: u = 1187 + 2058*4096 = 8430755, B = 4856114962, arrivals 99/99. -/
theorem cell11_arrivals :
    iter 99 4856114962 = 1 ∧ iter 99 43705034657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4856114962 ↔ P 43705034657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 164264213. -/
theorem cell11_meet : iter 35 4856114962 = iter 35 43705034657 := by
  decide +kernel
/-- Cell 12 at j = 2058: u = 7331 + 2058*8192 = 16866467, B = 9715085074, arrivals 127/127. -/
theorem cell12_arrivals :
    iter 127 9715085074 = 1 ∧ iter 127 87435765665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9715085074 ↔ P 87435765665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 108, value 65. -/
theorem cell12_meet : iter 108 9715085074 = iter 108 87435765665 := by
  decide +kernel
/-- Cell 13 at j = 2058: u = 3235 + 2058*16384 = 33721507, B = 19423588114, arrivals 112/180. -/
theorem cell13_arrivals :
    iter 112 19423588114 = 1 ∧ iter 180 174812293025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19423588114 ↔ P 174812293025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 19423588114 = iter 179 174812293025 := by
  decide +kernel
/-- Cell 14 at j = 2058: u = 11427 + 2058*32768 = 67447971, B = 38850031378, arrivals 132/159. -/
theorem cell14_arrivals :
    iter 132 38850031378 = 1 ∧ iter 159 349650282401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38850031378 ↔ P 349650282401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38850031378 ≠ iter k 349650282401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2058: u = 27811 + 2058*131072 = 269773987, B = 155389816594, arrivals 104/150. -/
theorem cell16_arrivals :
    iter 104 155389816594 = 1 ∧ iter 150 1398508349345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155389816594 ↔ P 1398508349345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 149, value 2. -/
theorem cell16_meet : iter 149 155389816594 = iter 149 1398508349345 := by
  decide +kernel
/-- Cell 17 at j = 2058: u = 224419 + 2058*262144 = 539716771, B = 310876860178, arrivals 132/184. -/
theorem cell17_arrivals :
    iter 132 310876860178 = 1 ∧ iter 184 2797891741601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310876860178 ↔ P 2797891741601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 310876860178 = iter 183 2797891741601 := by
  decide +kernel
/-- Cell 18 at j = 2058: u = 93347 + 2058*524288 = 1079078051, B = 621548957458, arrivals 152/152. -/
theorem cell18_arrivals :
    iter 152 621548957458 = 1 ∧ iter 152 5593940617121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621548957458 ↔ P 5593940617121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 69, value 5853386. -/
theorem cell18_meet : iter 69 621548957458 = iter 69 5593940617121 := by
  decide +kernel
/-- Cell 28 at j = 2058: u = 409824419 + 2058*452984832 = 932652608675, B = 537207902596882, arrivals 176/260. -/
theorem cell28_arrivals :
    iter 176 537207902596882 = 1 ∧ iter 260 4834871123371937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537207902596882 ↔ P 4834871123371937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 259, value 2. -/
theorem cell28_meet : iter 259 537207902596882 = iter 259 4834871123371937 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2058: [0, 1, 2, 5, 6, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2370898 ≠ iter k 21338081 ∧
    iter k 4742290 ≠ iter k 42680609 ∧
    iter k 9487378 ≠ iter k 85386401 ∧
    iter k 75867922 ≠ iter k 682811297 ∧
    iter k 151789330 ≠ iter k 1366103969 ∧
    iter k 2427809554 ≠ iter k 21850285985 ∧
    iter k 38850031378 ≠ iter k 349650282401 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2058
