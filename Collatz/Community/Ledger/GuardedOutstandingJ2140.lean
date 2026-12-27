set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2140.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2140, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2140 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2140.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2140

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










/-- Cell 0 at j = 2140: u = 0 + 2140*2 = 4280, B = 2465362, arrivals 142/126. -/
theorem cell0_arrivals :
    iter 142 2465362 = 1 ∧ iter 126 22188257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2465362 ↔ P 22188257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 2465362 = iter 141 22188257 := by
  decide +kernel
/-- Cell 1 at j = 2140: u = 1 + 2140*4 = 8561, B = 4931218, arrivals 59/62. -/
theorem cell1_arrivals :
    iter 59 4931218 = 1 ∧ iter 62 44380961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4931218 ↔ P 44380961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4931218 ≠ iter k 44380961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2140: u = 7 + 2140*8 = 17127, B = 9865234, arrivals 109/128. -/
theorem cell2_arrivals :
    iter 109 9865234 = 1 ∧ iter 128 88787105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9865234 ↔ P 88787105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9865234 ≠ iter k 88787105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2140: u = 11 + 2140*16 = 34251, B = 19728658, arrivals 102/240. -/
theorem cell3_arrivals :
    iter 102 19728658 = 1 ∧ iter 240 177557921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19728658 ↔ P 177557921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 239, value 2. -/
theorem cell3_meet : iter 239 19728658 = iter 239 177557921 := by
  decide +kernel
/-- Cell 4 at j = 2140: u = 19 + 2140*32 = 68499, B = 39455506, arrivals 130/130. -/
theorem cell4_arrivals :
    iter 130 39455506 = 1 ∧ iter 130 355099553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39455506 ↔ P 355099553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 1581788. -/
theorem cell4_meet : iter 30 39455506 = iter 30 355099553 := by
  decide +kernel
/-- Cell 5 at j = 2140: u = 3 + 2140*64 = 136963, B = 78890770, arrivals 104/101. -/
theorem cell5_arrivals :
    iter 104 78890770 = 1 ∧ iter 101 710016929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78890770 ↔ P 710016929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 78890770 ≠ iter k 710016929 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2140: u = 99 + 2140*128 = 274019, B = 157835026, arrivals 148/205. -/
theorem cell6_arrivals :
    iter 148 157835026 = 1 ∧ iter 205 1420515233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157835026 ↔ P 1420515233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 157835026 ≠ iter k 1420515233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2140: u = 35 + 2140*256 = 547875, B = 315576082, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 315576082 = 1 ∧ iter 114 2840184737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315576082 ↔ P 2840184737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31593242. -/
theorem cell7_meet : iter 16 315576082 = iter 16 2840184737 := by
  decide +kernel
/-- Cell 8 at j = 2140: u = 419 + 2140*512 = 1096099, B = 631353106, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 631353106 = 1 ∧ iter 150 5682177953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631353106 ↔ P 5682177953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 66, value 428105. -/
theorem cell8_meet : iter 66 631353106 = iter 66 5682177953 := by
  decide +kernel
/-- Cell 9 at j = 2140: u = 675 + 2140*1024 = 2192035, B = 1262612242, arrivals 200/119. -/
theorem cell9_arrivals :
    iter 200 1262612242 = 1 ∧ iter 119 11363510177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1262612242 ↔ P 11363510177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1262612242 ≠ iter k 11363510177 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2140: u = 163 + 2140*2048 = 4382883, B = 2524540690, arrivals 152/109. -/
theorem cell10_arrivals :
    iter 152 2524540690 = 1 ∧ iter 109 22720866209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2524540690 ↔ P 22720866209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2524540690 ≠ iter k 22720866209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2140: u = 1187 + 2140*4096 = 8766627, B = 5049577234, arrivals 72/237. -/
theorem cell11_arrivals :
    iter 72 5049577234 = 1 ∧ iter 237 45446195105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5049577234 ↔ P 45446195105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5049577234 ≠ iter k 45446195105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2140: u = 7331 + 2140*8192 = 17538211, B = 10102009618, arrivals 127/211. -/
theorem cell12_arrivals :
    iter 127 10102009618 = 1 ∧ iter 211 90918086561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10102009618 ↔ P 90918086561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 210, value 2. -/
theorem cell12_meet : iter 210 10102009618 = iter 210 90918086561 := by
  decide +kernel
/-- Cell 13 at j = 2140: u = 3235 + 2140*16384 = 35064995, B = 20197437202, arrivals 139/177. -/
theorem cell13_arrivals :
    iter 139 20197437202 = 1 ∧ iter 177 181776934817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20197437202 ↔ P 181776934817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 20197437202 = iter 176 181776934817 := by
  decide +kernel
/-- Cell 14 at j = 2140: u = 11427 + 2140*32768 = 70134947, B = 40397729554, arrivals 156/140. -/
theorem cell14_arrivals :
    iter 156 40397729554 = 1 ∧ iter 140 363579565985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40397729554 ↔ P 363579565985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 40397729554 = iter 155 363579565985 := by
  decide +kernel
/-- Cell 16 at j = 2140: u = 27811 + 2140*131072 = 280521891, B = 161580609298, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 161580609298 = 1 ∧ iter 150 1454225483681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161580609298 ↔ P 1454225483681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 96, value 488036. -/
theorem cell16_meet : iter 96 161580609298 = iter 96 1454225483681 := by
  decide +kernel
/-- Cell 17 at j = 2140: u = 224419 + 2140*262144 = 561212579, B = 323258445586, arrivals 178/178. -/
theorem cell17_arrivals :
    iter 178 323258445586 = 1 ∧ iter 178 2909326010273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323258445586 ↔ P 2909326010273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 113, value 16292. -/
theorem cell17_meet : iter 113 323258445586 = iter 113 2909326010273 := by
  decide +kernel
/-- Cell 18 at j = 2140: u = 93347 + 2140*524288 = 1122069667, B = 646312128274, arrivals 144/244. -/
theorem cell18_arrivals :
    iter 144 646312128274 = 1 ∧ iter 244 5816809154465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646312128274 ↔ P 5816809154465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 646312128274 = iter 243 5816809154465 := by
  decide +kernel
/-- Cell 28 at j = 2140: u = 409824419 + 2140*452984832 = 969797364899, B = 558603282181906, arrivals 184/233. -/
theorem cell28_arrivals :
    iter 184 558603282181906 = 1 ∧ iter 233 5027429539637153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558603282181906 ↔ P 5027429539637153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 558603282181906 ≠ iter k 5027429539637153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2140: [1, 2, 5, 6, 9, 10, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4931218 ≠ iter k 44380961 ∧
    iter k 9865234 ≠ iter k 88787105 ∧
    iter k 78890770 ≠ iter k 710016929 ∧
    iter k 157835026 ≠ iter k 1420515233 ∧
    iter k 1262612242 ≠ iter k 11363510177 ∧
    iter k 2524540690 ≠ iter k 22720866209 ∧
    iter k 5049577234 ≠ iter k 45446195105 ∧
    iter k 558603282181906 ≠ iter k 5027429539637153 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2140
