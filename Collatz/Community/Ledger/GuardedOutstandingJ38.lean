set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 38.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 38, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 38 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 38.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ38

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










/-- Cell 0 at j = 38: u = 0 + 38*2 = 76, B = 43858, arrivals 125/106. -/
theorem cell0_arrivals :
    iter 125 43858 = 1 ∧ iter 106 394721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43858 ↔ P 394721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 43858 ≠ iter k 394721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 38: u = 1 + 38*4 = 153, B = 88210, arrivals 96/126. -/
theorem cell1_arrivals :
    iter 96 88210 = 1 ∧ iter 126 793889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88210 ↔ P 793889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 88210 = iter 125 793889 := by
  decide +kernel
/-- Cell 2 at j = 38: u = 7 + 38*8 = 311, B = 179218, arrivals 51/154. -/
theorem cell2_arrivals :
    iter 51 179218 = 1 ∧ iter 154 1612961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179218 ↔ P 1612961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 179218 ≠ iter k 1612961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 38: u = 11 + 38*16 = 619, B = 356626, arrivals 66/66. -/
theorem cell3_arrivals :
    iter 66 356626 = 1 ∧ iter 66 3209633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356626 ↔ P 3209633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 3575. -/
theorem cell3_meet : iter 32 356626 = iter 32 3209633 := by
  decide +kernel
/-- Cell 4 at j = 38: u = 19 + 38*32 = 1235, B = 711442, arrivals 67/83. -/
theorem cell4_arrivals :
    iter 67 711442 = 1 ∧ iter 83 6402977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711442 ↔ P 6402977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 2. -/
theorem cell4_meet : iter 82 711442 = iter 82 6402977 := by
  decide +kernel
/-- Cell 5 at j = 38: u = 3 + 38*64 = 2435, B = 1402642, arrivals 73/111. -/
theorem cell5_arrivals :
    iter 73 1402642 = 1 ∧ iter 111 12623777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1402642 ↔ P 12623777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 2. -/
theorem cell5_meet : iter 110 1402642 = iter 110 12623777 := by
  decide +kernel
/-- Cell 6 at j = 38: u = 99 + 38*128 = 4963, B = 2858770, arrivals 101/120. -/
theorem cell6_arrivals :
    iter 101 2858770 = 1 ∧ iter 120 25728929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2858770 ↔ P 25728929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 2858770 ≠ iter k 25728929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 38: u = 35 + 38*256 = 9763, B = 5623570, arrivals 75/48. -/
theorem cell7_arrivals :
    iter 75 5623570 = 1 ∧ iter 48 50612129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5623570 ↔ P 50612129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 5623570 ≠ iter k 50612129 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 38: u = 419 + 38*512 = 19875, B = 11448082, arrivals 198/114. -/
theorem cell8_arrivals :
    iter 198 11448082 = 1 ∧ iter 114 103032737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11448082 ↔ P 103032737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 197, value 2. -/
theorem cell8_meet : iter 197 11448082 = iter 197 103032737 := by
  decide +kernel
/-- Cell 9 at j = 38: u = 675 + 38*1024 = 39587, B = 22802194, arrivals 61/199. -/
theorem cell9_arrivals :
    iter 61 22802194 = 1 ∧ iter 199 205219745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22802194 ↔ P 205219745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 22802194 = iter 198 205219745 := by
  decide +kernel
/-- Cell 10 at j = 38: u = 163 + 38*2048 = 77987, B = 44920594, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 44920594 = 1 ∧ iter 97 404285345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44920594 ↔ P 404285345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 64, value 13538. -/
theorem cell10_meet : iter 64 44920594 = iter 64 404285345 := by
  decide +kernel
/-- Cell 11 at j = 38: u = 1187 + 38*4096 = 156835, B = 90337042, arrivals 136/106. -/
theorem cell11_arrivals :
    iter 136 90337042 = 1 ∧ iter 106 813033377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90337042 ↔ P 813033377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 135, value 2. -/
theorem cell11_meet : iter 135 90337042 = iter 135 813033377 := by
  decide +kernel
/-- Cell 12 at j = 38: u = 7331 + 38*8192 = 318627, B = 183529234, arrivals 137/88. -/
theorem cell12_arrivals :
    iter 137 183529234 = 1 ∧ iter 88 1651763105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183529234 ↔ P 1651763105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 183529234 ≠ iter k 1651763105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 38: u = 3235 + 38*16384 = 625827, B = 360476434, arrivals 157/192. -/
theorem cell13_arrivals :
    iter 157 360476434 = 1 ∧ iter 192 3244287905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360476434 ↔ P 3244287905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 360476434 ≠ iter k 3244287905 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 38: u = 11427 + 38*32768 = 1256611, B = 723808018, arrivals 82/223. -/
theorem cell14_arrivals :
    iter 82 723808018 = 1 ∧ iter 223 6514272161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723808018 ↔ P 6514272161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 723808018 ≠ iter k 6514272161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 38: u = 27811 + 38*131072 = 5008547, B = 2884923154, arrivals 84/130. -/
theorem cell16_arrivals :
    iter 84 2884923154 = 1 ∧ iter 130 25964308385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2884923154 ↔ P 25964308385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 129, value 2. -/
theorem cell16_meet : iter 129 2884923154 = iter 129 25964308385 := by
  decide +kernel
/-- Cell 17 at j = 38: u = 224419 + 38*262144 = 10185891, B = 5867073298, arrivals 93/104. -/
theorem cell17_arrivals :
    iter 93 5867073298 = 1 ∧ iter 104 52803659681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5867073298 ↔ P 52803659681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 5867073298 ≠ iter k 52803659681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 38: u = 93347 + 38*524288 = 20016291, B = 11529383698, arrivals 100/100. -/
theorem cell18_arrivals :
    iter 100 11529383698 = 1 ∧ iter 100 103764453281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11529383698 ↔ P 103764453281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 89, value 227. -/
theorem cell18_meet : iter 89 11529383698 = iter 89 103764453281 := by
  decide +kernel
/-- Cell 28 at j = 38: u = 409824419 + 38*452984832 = 17623248035, B = 10150990868242, arrivals 156/186. -/
theorem cell28_arrivals :
    iter 156 10150990868242 = 1 ∧ iter 186 91358917814177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10150990868242 ↔ P 91358917814177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 185, value 2. -/
theorem cell28_meet : iter 185 10150990868242 = iter 185 91358917814177 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 38: [0, 2, 6, 7, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 43858 ≠ iter k 394721 ∧
    iter k 179218 ≠ iter k 1612961 ∧
    iter k 2858770 ≠ iter k 25728929 ∧
    iter k 5623570 ≠ iter k 50612129 ∧
    iter k 183529234 ≠ iter k 1651763105 ∧
    iter k 360476434 ≠ iter k 3244287905 ∧
    iter k 723808018 ≠ iter k 6514272161 ∧
    iter k 5867073298 ≠ iter k 52803659681 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ38
