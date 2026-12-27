set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2359.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2359, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2359 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2359.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2359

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










/-- Cell 0 at j = 2359: u = 0 + 2359*2 = 4718, B = 2717650, arrivals 93/104. -/
theorem cell0_arrivals :
    iter 93 2717650 = 1 ∧ iter 104 24458849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2717650 ↔ P 24458849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2717650 ≠ iter k 24458849 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2359: u = 1 + 2359*4 = 9437, B = 5435794, arrivals 78/97. -/
theorem cell1_arrivals :
    iter 78 5435794 = 1 ∧ iter 97 48922145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5435794 ↔ P 48922145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5435794 ≠ iter k 48922145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2359: u = 7 + 2359*8 = 18879, B = 10874386, arrivals 171/95. -/
theorem cell2_arrivals :
    iter 171 10874386 = 1 ∧ iter 95 97869473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10874386 ↔ P 97869473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 170, value 2. -/
theorem cell2_meet : iter 170 10874386 = iter 170 97869473 := by
  decide +kernel
/-- Cell 3 at j = 2359: u = 11 + 2359*16 = 37755, B = 21746962, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 21746962 = 1 ∧ iter 134 195722657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21746962 ↔ P 195722657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 87284. -/
theorem cell3_meet : iter 46 21746962 = iter 46 195722657 := by
  decide +kernel
/-- Cell 4 at j = 2359: u = 19 + 2359*32 = 75507, B = 43492114, arrivals 100/100. -/
theorem cell4_arrivals :
    iter 100 43492114 = 1 ∧ iter 100 391429025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43492114 ↔ P 391429025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 88, value 416. -/
theorem cell4_meet : iter 88 43492114 = iter 88 391429025 := by
  decide +kernel
/-- Cell 5 at j = 2359: u = 3 + 2359*64 = 150979, B = 86963986, arrivals 174/101. -/
theorem cell5_arrivals :
    iter 174 86963986 = 1 ∧ iter 101 782675873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86963986 ↔ P 782675873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86963986 ≠ iter k 782675873 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2359: u = 99 + 2359*128 = 302051, B = 173981458, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 173981458 = 1 ∧ iter 137 1565833121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173981458 ↔ P 1565833121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 119, value 101. -/
theorem cell6_meet : iter 119 173981458 = iter 119 1565833121 := by
  decide +kernel
/-- Cell 7 at j = 2359: u = 35 + 2359*256 = 603939, B = 347868946, arrivals 157/165. -/
theorem cell7_arrivals :
    iter 157 347868946 = 1 ∧ iter 165 3130820513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347868946 ↔ P 3130820513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 347868946 = iter 164 3130820513 := by
  decide +kernel
/-- Cell 8 at j = 2359: u = 419 + 2359*512 = 1208227, B = 695938834, arrivals 158/104. -/
theorem cell8_arrivals :
    iter 158 695938834 = 1 ∧ iter 104 6263449505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695938834 ↔ P 6263449505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 157, value 2. -/
theorem cell8_meet : iter 157 695938834 = iter 157 6263449505 := by
  decide +kernel
/-- Cell 9 at j = 2359: u = 675 + 2359*1024 = 2416291, B = 1391783698, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1391783698 = 1 ∧ iter 140 12526053281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1391783698 ↔ P 12526053281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 14695544. -/
theorem cell9_meet : iter 24 1391783698 = iter 24 12526053281 := by
  decide +kernel
/-- Cell 10 at j = 2359: u = 163 + 2359*2048 = 4831395, B = 2782883602, arrivals 103/103. -/
theorem cell10_arrivals :
    iter 103 2782883602 = 1 ∧ iter 103 25045952417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2782883602 ↔ P 25045952417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 174521. -/
theorem cell10_meet : iter 52 2782883602 = iter 52 25045952417 := by
  decide +kernel
/-- Cell 11 at j = 2359: u = 1187 + 2359*4096 = 9663651, B = 5566263058, arrivals 142/107. -/
theorem cell11_arrivals :
    iter 142 5566263058 = 1 ∧ iter 107 50096367521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5566263058 ↔ P 50096367521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5566263058 ≠ iter k 50096367521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2359: u = 7331 + 2359*8192 = 19332259, B = 11135381266, arrivals 181/181. -/
theorem cell12_arrivals :
    iter 181 11135381266 = 1 ∧ iter 181 100218431393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11135381266 ↔ P 100218431393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 95, value 2492. -/
theorem cell12_meet : iter 95 11135381266 = iter 95 100218431393 := by
  decide +kernel
/-- Cell 13 at j = 2359: u = 3235 + 2359*16384 = 38653091, B = 22264180498, arrivals 109/163. -/
theorem cell13_arrivals :
    iter 109 22264180498 = 1 ∧ iter 163 200377624481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22264180498 ↔ P 200377624481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 162, value 2. -/
theorem cell13_meet : iter 162 22264180498 = iter 162 200377624481 := by
  decide +kernel
/-- Cell 14 at j = 2359: u = 11427 + 2359*32768 = 77311139, B = 44531216146, arrivals 164/172. -/
theorem cell14_arrivals :
    iter 164 44531216146 = 1 ∧ iter 172 400780945313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44531216146 ↔ P 400780945313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 2. -/
theorem cell14_meet : iter 171 44531216146 = iter 171 400780945313 := by
  decide +kernel
/-- Cell 16 at j = 2359: u = 27811 + 2359*131072 = 309226659, B = 178114555666, arrivals 112/112. -/
theorem cell16_arrivals :
    iter 112 178114555666 = 1 ∧ iter 112 1603031000993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178114555666 ↔ P 1603031000993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 198352244. -/
theorem cell16_meet : iter 32 178114555666 = iter 32 1603031000993 := by
  decide +kernel
/-- Cell 17 at j = 2359: u = 224419 + 2359*262144 = 618622115, B = 356326338322, arrivals 148/316. -/
theorem cell17_arrivals :
    iter 148 356326338322 = 1 ∧ iter 316 3206937044897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356326338322 ↔ P 3206937044897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 315, value 2. -/
theorem cell17_meet : iter 315 356326338322 = iter 315 3206937044897 := by
  decide +kernel
/-- Cell 18 at j = 2359: u = 93347 + 2359*524288 = 1236888739, B = 712447913746, arrivals 290/149. -/
theorem cell18_arrivals :
    iter 290 712447913746 = 1 ∧ iter 149 6412031223713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712447913746 ↔ P 6412031223713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 712447913746 ≠ iter k 6412031223713 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2359: u = 409824419 + 2359*452984832 = 1069001043107, B = 615744600829714, arrivals 257/192. -/
theorem cell28_arrivals :
    iter 257 615744600829714 = 1 ∧ iter 192 5541701407467425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615744600829714 ↔ P 5541701407467425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 615744600829714 ≠ iter k 5541701407467425 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2359: [0, 1, 5, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2717650 ≠ iter k 24458849 ∧
    iter k 5435794 ≠ iter k 48922145 ∧
    iter k 86963986 ≠ iter k 782675873 ∧
    iter k 5566263058 ≠ iter k 50096367521 ∧
    iter k 712447913746 ≠ iter k 6412031223713 ∧
    iter k 615744600829714 ≠ iter k 5541701407467425 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2359
