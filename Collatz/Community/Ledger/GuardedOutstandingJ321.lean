set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 321.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 321, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 321 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 321.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ321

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










/-- Cell 0 at j = 321: u = 0 + 321*2 = 642, B = 369874, arrivals 90/109. -/
theorem cell0_arrivals :
    iter 90 369874 = 1 ∧ iter 109 3328865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369874 ↔ P 3328865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 369874 ≠ iter k 3328865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 321: u = 1 + 321*4 = 1285, B = 740242, arrivals 99/94. -/
theorem cell1_arrivals :
    iter 99 740242 = 1 ∧ iter 94 6662177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740242 ↔ P 6662177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 740242 ≠ iter k 6662177 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 321: u = 7 + 321*8 = 2575, B = 1483282, arrivals 62/127. -/
theorem cell2_arrivals :
    iter 62 1483282 = 1 ∧ iter 127 13349537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1483282 ↔ P 13349537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1483282 ≠ iter k 13349537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 321: u = 11 + 321*16 = 5147, B = 2964754, arrivals 185/96. -/
theorem cell3_arrivals :
    iter 185 2964754 = 1 ∧ iter 96 26682785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2964754 ↔ P 26682785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2964754 ≠ iter k 26682785 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 321: u = 19 + 321*32 = 10291, B = 5927698, arrivals 129/151. -/
theorem cell4_arrivals :
    iter 129 5927698 = 1 ∧ iter 151 53349281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5927698 ↔ P 53349281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 5927698 = iter 150 53349281 := by
  decide +kernel
/-- Cell 5 at j = 321: u = 3 + 321*64 = 20547, B = 11835154, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 11835154 = 1 ∧ iter 98 106516385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11835154 ↔ P 106516385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 3386. -/
theorem cell5_meet : iter 72 11835154 = iter 72 106516385 := by
  decide +kernel
/-- Cell 6 at j = 321: u = 99 + 321*128 = 41187, B = 23723794, arrivals 131/104. -/
theorem cell6_arrivals :
    iter 131 23723794 = 1 ∧ iter 104 213514145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23723794 ↔ P 213514145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 23723794 ≠ iter k 213514145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 321: u = 35 + 321*256 = 82211, B = 47353618, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 47353618 = 1 ∧ iter 100 426182561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47353618 ↔ P 426182561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 7111064. -/
theorem cell7_meet : iter 17 47353618 = iter 17 426182561 := by
  decide +kernel
/-- Cell 8 at j = 321: u = 419 + 321*512 = 164771, B = 94908178, arrivals 190/190. -/
theorem cell8_arrivals :
    iter 190 94908178 = 1 ∧ iter 190 854173601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94908178 ↔ P 854173601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 18038072. -/
theorem cell8_meet : iter 23 94908178 = iter 23 854173601 := by
  decide +kernel
/-- Cell 9 at j = 321: u = 675 + 321*1024 = 329379, B = 189722386, arrivals 88/88. -/
theorem cell9_arrivals :
    iter 88 189722386 = 1 ∧ iter 88 1707501473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189722386 ↔ P 1707501473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 60848354. -/
theorem cell9_meet : iter 27 189722386 = iter 27 1707501473 := by
  decide +kernel
/-- Cell 10 at j = 321: u = 163 + 321*2048 = 657571, B = 378760978, arrivals 103/192. -/
theorem cell10_arrivals :
    iter 103 378760978 = 1 ∧ iter 192 3408848801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378760978 ↔ P 3408848801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 378760978 ≠ iter k 3408848801 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 321: u = 1187 + 321*4096 = 1316003, B = 758017810, arrivals 90/158. -/
theorem cell11_arrivals :
    iter 90 758017810 = 1 ∧ iter 158 6822160289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758017810 ↔ P 6822160289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 157, value 2. -/
theorem cell11_meet : iter 157 758017810 = iter 157 6822160289 := by
  decide +kernel
/-- Cell 12 at j = 321: u = 7331 + 321*8192 = 2636963, B = 1518890770, arrivals 72/137. -/
theorem cell12_arrivals :
    iter 72 1518890770 = 1 ∧ iter 137 13670016929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1518890770 ↔ P 13670016929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1518890770 ≠ iter k 13670016929 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 321: u = 3235 + 321*16384 = 5262499, B = 3031199506, arrivals 106/111. -/
theorem cell13_arrivals :
    iter 106 3031199506 = 1 ∧ iter 111 27280795553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3031199506 ↔ P 27280795553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3031199506 ≠ iter k 27280795553 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 321: u = 11427 + 321*32768 = 10529955, B = 6065254162, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 6065254162 = 1 ∧ iter 139 54587287457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6065254162 ↔ P 54587287457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 90, value 4826. -/
theorem cell14_meet : iter 90 6065254162 = iter 90 54587287457 := by
  decide +kernel
/-- Cell 16 at j = 321: u = 27811 + 321*131072 = 42101923, B = 24250707730, arrivals 125/209. -/
theorem cell16_arrivals :
    iter 125 24250707730 = 1 ∧ iter 209 218256369569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24250707730 ↔ P 218256369569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 24250707730 = iter 208 218256369569 := by
  decide +kernel
/-- Cell 17 at j = 321: u = 224419 + 321*262144 = 84372643, B = 48598642450, arrivals 142/142. -/
theorem cell17_arrivals :
    iter 142 48598642450 = 1 ∧ iter 142 437387782049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48598642450 ↔ P 437387782049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 120, value 173. -/
theorem cell17_meet : iter 120 48598642450 = iter 120 437387782049 := by
  decide +kernel
/-- Cell 18 at j = 321: u = 93347 + 321*524288 = 168389795, B = 96992522002, arrivals 111/146. -/
theorem cell18_arrivals :
    iter 111 96992522002 = 1 ∧ iter 146 872932698017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96992522002 ↔ P 872932698017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 96992522002 ≠ iter k 872932698017 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 321: u = 409824419 + 321*452984832 = 145817955491, B = 83991142362898, arrivals 116/186. -/
theorem cell28_arrivals :
    iter 116 83991142362898 = 1 ∧ iter 186 755920281266081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83991142362898 ↔ P 755920281266081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 185, value 2. -/
theorem cell28_meet : iter 185 83991142362898 = iter 185 755920281266081 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 321: [0, 1, 2, 3, 6, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 369874 ≠ iter k 3328865 ∧
    iter k 740242 ≠ iter k 6662177 ∧
    iter k 1483282 ≠ iter k 13349537 ∧
    iter k 2964754 ≠ iter k 26682785 ∧
    iter k 23723794 ≠ iter k 213514145 ∧
    iter k 378760978 ≠ iter k 3408848801 ∧
    iter k 1518890770 ≠ iter k 13670016929 ∧
    iter k 3031199506 ≠ iter k 27280795553 ∧
    iter k 96992522002 ≠ iter k 872932698017 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ321
