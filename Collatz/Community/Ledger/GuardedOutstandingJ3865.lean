set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3865.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3865, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3865 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3865.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3865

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










/-- Cell 0 at j = 3865: u = 0 + 3865*2 = 7730, B = 4452562, arrivals 46/119. -/
theorem cell0_arrivals :
    iter 46 4452562 = 1 ∧ iter 119 40073057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4452562 ↔ P 40073057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4452562 ≠ iter k 40073057 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3865: u = 1 + 3865*4 = 15461, B = 8905618, arrivals 66/128. -/
theorem cell1_arrivals :
    iter 66 8905618 = 1 ∧ iter 128 80150561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8905618 ↔ P 80150561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 8905618 = iter 127 80150561 := by
  decide +kernel
/-- Cell 2 at j = 3865: u = 7 + 3865*8 = 30927, B = 17814034, arrivals 83/113. -/
theorem cell2_arrivals :
    iter 83 17814034 = 1 ∧ iter 113 160326305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17814034 ↔ P 160326305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 17814034 = iter 112 160326305 := by
  decide +kernel
/-- Cell 3 at j = 3865: u = 11 + 3865*16 = 61851, B = 35626258, arrivals 98/168. -/
theorem cell3_arrivals :
    iter 98 35626258 = 1 ∧ iter 168 320636321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35626258 ↔ P 320636321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 35626258 = iter 167 320636321 := by
  decide +kernel
/-- Cell 4 at j = 3865: u = 19 + 3865*32 = 123699, B = 71250706, arrivals 85/272. -/
theorem cell4_arrivals :
    iter 85 71250706 = 1 ∧ iter 272 641256353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71250706 ↔ P 641256353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71250706 ≠ iter k 641256353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3865: u = 3 + 3865*64 = 247363, B = 142481170, arrivals 132/70. -/
theorem cell5_arrivals :
    iter 132 142481170 = 1 ∧ iter 70 1282330529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142481170 ↔ P 1282330529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 142481170 = iter 131 1282330529 := by
  decide +kernel
/-- Cell 6 at j = 3865: u = 99 + 3865*128 = 494819, B = 285015826, arrivals 125/133. -/
theorem cell6_arrivals :
    iter 125 285015826 = 1 ∧ iter 133 2565142433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285015826 ↔ P 2565142433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 285015826 = iter 132 2565142433 := by
  decide +kernel
/-- Cell 7 at j = 3865: u = 35 + 3865*256 = 989475, B = 569937682, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 569937682 = 1 ∧ iter 88 5129439137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569937682 ↔ P 5129439137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 85587185. -/
theorem cell7_meet : iter 17 569937682 = iter 17 5129439137 := by
  decide +kernel
/-- Cell 8 at j = 3865: u = 419 + 3865*512 = 1979299, B = 1140076306, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1140076306 = 1 ∧ iter 119 10260686753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140076306 ↔ P 10260686753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 90, value 911. -/
theorem cell8_meet : iter 90 1140076306 = iter 90 10260686753 := by
  decide +kernel
/-- Cell 9 at j = 3865: u = 675 + 3865*1024 = 3958435, B = 2280058642, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 2280058642 = 1 ∧ iter 104 20520527777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2280058642 ↔ P 20520527777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 180974. -/
theorem cell9_meet : iter 58 2280058642 = iter 58 20520527777 := by
  decide +kernel
/-- Cell 10 at j = 3865: u = 163 + 3865*2048 = 7915683, B = 4559433490, arrivals 129/91. -/
theorem cell10_arrivals :
    iter 129 4559433490 = 1 ∧ iter 91 41034901409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4559433490 ↔ P 41034901409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 4559433490 = iter 128 41034901409 := by
  decide +kernel
/-- Cell 11 at j = 3865: u = 1187 + 3865*4096 = 15832227, B = 9119362834, arrivals 122/138. -/
theorem cell11_arrivals :
    iter 122 9119362834 = 1 ∧ iter 138 82074265505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9119362834 ↔ P 82074265505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 137, value 2. -/
theorem cell11_meet : iter 137 9119362834 = iter 137 82074265505 := by
  decide +kernel
/-- Cell 12 at j = 3865: u = 7331 + 3865*8192 = 31669411, B = 18241580818, arrivals 123/207. -/
theorem cell12_arrivals :
    iter 123 18241580818 = 1 ∧ iter 207 164174227361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18241580818 ↔ P 164174227361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 18241580818 = iter 206 164174227361 := by
  decide +kernel
/-- Cell 13 at j = 3865: u = 3235 + 3865*16384 = 63327395, B = 36476579602, arrivals 151/132. -/
theorem cell13_arrivals :
    iter 151 36476579602 = 1 ∧ iter 132 328289216417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36476579602 ↔ P 328289216417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36476579602 ≠ iter k 328289216417 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3865: u = 11427 + 3865*32768 = 126659747, B = 72956014354, arrivals 141/109. -/
theorem cell14_arrivals :
    iter 141 72956014354 = 1 ∧ iter 109 656604129185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72956014354 ↔ P 656604129185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 140, value 2. -/
theorem cell14_meet : iter 140 72956014354 = iter 140 656604129185 := by
  decide +kernel
/-- Cell 16 at j = 3865: u = 27811 + 3865*131072 = 506621091, B = 291813748498, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 291813748498 = 1 ∧ iter 135 2626323736481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291813748498 ↔ P 2626323736481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 90, value 25796. -/
theorem cell16_meet : iter 90 291813748498 = iter 90 2626323736481 := by
  decide +kernel
/-- Cell 17 at j = 3865: u = 224419 + 3865*262144 = 1013410979, B = 583724723986, arrivals 128/285. -/
theorem cell17_arrivals :
    iter 128 583724723986 = 1 ∧ iter 285 5253522515873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583724723986 ↔ P 5253522515873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 583724723986 ≠ iter k 5253522515873 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3865: u = 93347 + 3865*524288 = 2026466467, B = 1167244685074, arrivals 137/213. -/
theorem cell18_arrivals :
    iter 137 1167244685074 = 1 ∧ iter 213 10505202165665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167244685074 ↔ P 10505202165665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1167244685074 = iter 212 10505202165665 := by
  decide +kernel
/-- Cell 28 at j = 3865: u = 409824419 + 3865*452984832 = 1751196200099, B = 1008689011257106, arrivals 142/142. -/
theorem cell28_arrivals :
    iter 142 1008689011257106 = 1 ∧ iter 142 9078201101313953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008689011257106 ↔ P 9078201101313953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 210618379271. -/
theorem cell28_meet : iter 36 1008689011257106 = iter 36 9078201101313953 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3865: [0, 4, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4452562 ≠ iter k 40073057 ∧
    iter k 71250706 ≠ iter k 641256353 ∧
    iter k 36476579602 ≠ iter k 328289216417 ∧
    iter k 583724723986 ≠ iter k 5253522515873 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3865
