set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 474.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 474, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 474 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 474.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ474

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










/-- Cell 0 at j = 474: u = 0 + 474*2 = 948, B = 546130, arrivals 97/89. -/
theorem cell0_arrivals :
    iter 97 546130 = 1 ∧ iter 89 4915169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546130 ↔ P 4915169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 546130 = iter 96 4915169 := by
  decide +kernel
/-- Cell 1 at j = 474: u = 1 + 474*4 = 1897, B = 1092754, arrivals 136/174. -/
theorem cell1_arrivals :
    iter 136 1092754 = 1 ∧ iter 174 9834785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092754 ↔ P 9834785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 1092754 = iter 173 9834785 := by
  decide +kernel
/-- Cell 2 at j = 474: u = 7 + 474*8 = 3799, B = 2188306, arrivals 91/156. -/
theorem cell2_arrivals :
    iter 91 2188306 = 1 ∧ iter 156 19694753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2188306 ↔ P 19694753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2188306 ≠ iter k 19694753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 474: u = 11 + 474*16 = 7595, B = 4374802, arrivals 114/157. -/
theorem cell3_arrivals :
    iter 114 4374802 = 1 ∧ iter 157 39373217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4374802 ↔ P 39373217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4374802 ≠ iter k 39373217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 474: u = 19 + 474*32 = 15187, B = 8747794, arrivals 158/115. -/
theorem cell4_arrivals :
    iter 158 8747794 = 1 ∧ iter 115 78730145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8747794 ↔ P 78730145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8747794 ≠ iter k 78730145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 474: u = 3 + 474*64 = 30339, B = 17475346, arrivals 67/132. -/
theorem cell5_arrivals :
    iter 67 17475346 = 1 ∧ iter 132 157278113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17475346 ↔ P 157278113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17475346 ≠ iter k 157278113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 474: u = 99 + 474*128 = 60771, B = 35004178, arrivals 117/141. -/
theorem cell6_arrivals :
    iter 117 35004178 = 1 ∧ iter 141 315037601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35004178 ↔ P 315037601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 35004178 = iter 140 315037601 := by
  decide +kernel
/-- Cell 7 at j = 474: u = 35 + 474*256 = 121379, B = 69914386, arrivals 69/69. -/
theorem cell7_arrivals :
    iter 69 69914386 = 1 ∧ iter 69 629229473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69914386 ↔ P 629229473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 1107317. -/
theorem cell7_meet : iter 25 69914386 = iter 25 629229473 := by
  decide +kernel
/-- Cell 8 at j = 474: u = 419 + 474*512 = 243107, B = 140029714, arrivals 162/70. -/
theorem cell8_arrivals :
    iter 162 140029714 = 1 ∧ iter 70 1260267425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140029714 ↔ P 1260267425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 161, value 2. -/
theorem cell8_meet : iter 161 140029714 = iter 161 1260267425 := by
  decide +kernel
/-- Cell 9 at j = 474: u = 675 + 474*1024 = 486051, B = 279965458, arrivals 204/204. -/
theorem cell9_arrivals :
    iter 204 279965458 = 1 ∧ iter 204 2519689121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279965458 ↔ P 2519689121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 14205278. -/
theorem cell9_meet : iter 36 279965458 = iter 36 2519689121 := by
  decide +kernel
/-- Cell 10 at j = 474: u = 163 + 474*2048 = 970915, B = 559247122, arrivals 72/121. -/
theorem cell10_arrivals :
    iter 72 559247122 = 1 ∧ iter 121 5033224097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559247122 ↔ P 5033224097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 559247122 ≠ iter k 5033224097 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 474: u = 1187 + 474*4096 = 1942691, B = 1118990098, arrivals 192/138. -/
theorem cell11_arrivals :
    iter 192 1118990098 = 1 ∧ iter 138 10070910881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118990098 ↔ P 10070910881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 191, value 2. -/
theorem cell11_meet : iter 191 1118990098 = iter 191 10070910881 := by
  decide +kernel
/-- Cell 12 at j = 474: u = 7331 + 474*8192 = 3890339, B = 2240835346, arrivals 123/123. -/
theorem cell12_arrivals :
    iter 123 2240835346 = 1 ∧ iter 123 20167518113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2240835346 ↔ P 20167518113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 60, value 1200521. -/
theorem cell12_meet : iter 60 2240835346 = iter 60 20167518113 := by
  decide +kernel
/-- Cell 13 at j = 474: u = 3235 + 474*16384 = 7769251, B = 4475088658, arrivals 110/110. -/
theorem cell13_arrivals :
    iter 110 4475088658 = 1 ∧ iter 110 40275797921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4475088658 ↔ P 40275797921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 224768. -/
theorem cell13_meet : iter 65 4475088658 = iter 65 40275797921 := by
  decide +kernel
/-- Cell 14 at j = 474: u = 11427 + 474*32768 = 15543459, B = 8953032466, arrivals 149/111. -/
theorem cell14_arrivals :
    iter 149 8953032466 = 1 ∧ iter 111 80577292193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8953032466 ↔ P 80577292193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 148, value 2. -/
theorem cell14_meet : iter 148 8953032466 = iter 148 80577292193 := by
  decide +kernel
/-- Cell 16 at j = 474: u = 27811 + 474*131072 = 62155939, B = 35801820946, arrivals 78/151. -/
theorem cell16_arrivals :
    iter 78 35801820946 = 1 ∧ iter 151 322216388513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35801820946 ↔ P 322216388513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 35801820946 ≠ iter k 322216388513 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 474: u = 224419 + 474*262144 = 124480675, B = 71700868882, arrivals 171/128. -/
theorem cell17_arrivals :
    iter 171 71700868882 = 1 ∧ iter 128 645307819937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71700868882 ↔ P 645307819937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 71700868882 ≠ iter k 645307819937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 474: u = 93347 + 474*524288 = 248605859, B = 143196974866, arrivals 191/129. -/
theorem cell18_arrivals :
    iter 191 143196974866 = 1 ∧ iter 129 1288772773793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143196974866 ↔ P 1288772773793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 143196974866 = iter 190 1288772773793 := by
  decide +kernel
/-- Cell 28 at j = 474: u = 409824419 + 474*452984832 = 215124634787, B = 123911789637394, arrivals 134/218. -/
theorem cell28_arrivals :
    iter 134 123911789637394 = 1 ∧ iter 218 1115206106736545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123911789637394 ↔ P 1115206106736545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 123911789637394 = iter 217 1115206106736545 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 474: [2, 3, 4, 5, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2188306 ≠ iter k 19694753 ∧
    iter k 4374802 ≠ iter k 39373217 ∧
    iter k 8747794 ≠ iter k 78730145 ∧
    iter k 17475346 ≠ iter k 157278113 ∧
    iter k 559247122 ≠ iter k 5033224097 ∧
    iter k 35801820946 ≠ iter k 322216388513 ∧
    iter k 71700868882 ≠ iter k 645307819937 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ474
