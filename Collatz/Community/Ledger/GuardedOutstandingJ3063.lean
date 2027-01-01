set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3063.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3063, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3063 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3063.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3063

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










/-- Cell 0 at j = 3063: u = 0 + 3063*2 = 6126, B = 3528658, arrivals 125/171. -/
theorem cell0_arrivals :
    iter 125 3528658 = 1 ∧ iter 171 31757921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3528658 ↔ P 31757921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3528658 = iter 170 31757921 := by
  decide +kernel
/-- Cell 1 at j = 3063: u = 1 + 3063*4 = 12253, B = 7057810, arrivals 126/115. -/
theorem cell1_arrivals :
    iter 126 7057810 = 1 ∧ iter 115 63520289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7057810 ↔ P 63520289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7057810 ≠ iter k 63520289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3063: u = 7 + 3063*8 = 24511, B = 14118418, arrivals 89/89. -/
theorem cell2_arrivals :
    iter 89 14118418 = 1 ∧ iter 89 127065761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14118418 ↔ P 127065761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 70, value 200. -/
theorem cell2_meet : iter 70 14118418 = iter 70 127065761 := by
  decide +kernel
/-- Cell 3 at j = 3063: u = 11 + 3063*16 = 49019, B = 28235026, arrivals 90/117. -/
theorem cell3_arrivals :
    iter 90 28235026 = 1 ∧ iter 117 254115233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28235026 ↔ P 254115233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28235026 ≠ iter k 254115233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3063: u = 19 + 3063*32 = 98035, B = 56468242, arrivals 91/121. -/
theorem cell4_arrivals :
    iter 91 56468242 = 1 ∧ iter 121 508214177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56468242 ↔ P 508214177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 56468242 = iter 120 508214177 := by
  decide +kernel
/-- Cell 5 at j = 3063: u = 3 + 3063*64 = 196035, B = 112916242, arrivals 141/122. -/
theorem cell5_arrivals :
    iter 141 112916242 = 1 ∧ iter 122 1016246177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112916242 ↔ P 1016246177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112916242 ≠ iter k 1016246177 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3063: u = 99 + 3063*128 = 392163, B = 225885970, arrivals 177/196. -/
theorem cell6_arrivals :
    iter 177 225885970 = 1 ∧ iter 196 2032973729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225885970 ↔ P 2032973729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 225885970 ≠ iter k 2032973729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3063: u = 35 + 3063*256 = 784163, B = 451677970, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 451677970 = 1 ∧ iter 124 4065101729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451677970 ↔ P 4065101729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 12071963. -/
theorem cell7_meet : iter 29 451677970 = iter 29 4065101729 := by
  decide +kernel
/-- Cell 8 at j = 3063: u = 419 + 3063*512 = 1568675, B = 903556882, arrivals 179/198. -/
theorem cell8_arrivals :
    iter 179 903556882 = 1 ∧ iter 198 8132011937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903556882 ↔ P 8132011937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 903556882 ≠ iter k 8132011937 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3063: u = 675 + 3063*1024 = 3137187, B = 1807019794, arrivals 153/199. -/
theorem cell9_arrivals :
    iter 153 1807019794 = 1 ∧ iter 199 16263178145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1807019794 ↔ P 16263178145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 198, value 2. -/
theorem cell9_meet : iter 198 1807019794 = iter 198 16263178145 := by
  decide +kernel
/-- Cell 10 at j = 3063: u = 163 + 3063*2048 = 6273187, B = 3613355794, arrivals 124/124. -/
theorem cell10_arrivals :
    iter 124 3613355794 = 1 ∧ iter 124 32520202145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3613355794 ↔ P 32520202145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 82, value 1010. -/
theorem cell10_meet : iter 82 3613355794 = iter 82 32520202145 := by
  decide +kernel
/-- Cell 11 at j = 3063: u = 1187 + 3063*4096 = 12547235, B = 7227207442, arrivals 128/144. -/
theorem cell11_arrivals :
    iter 128 7227207442 = 1 ∧ iter 144 65044866977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7227207442 ↔ P 65044866977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 7227207442 = iter 143 65044866977 := by
  decide +kernel
/-- Cell 12 at j = 3063: u = 7331 + 3063*8192 = 25099427, B = 14457270034, arrivals 202/202. -/
theorem cell12_arrivals :
    iter 202 14457270034 = 1 ∧ iter 202 130115430305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14457270034 ↔ P 130115430305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 5690. -/
theorem cell12_meet : iter 156 14457270034 = iter 156 130115430305 := by
  decide +kernel
/-- Cell 13 at j = 3063: u = 3235 + 3063*16384 = 50187427, B = 28907958034, arrivals 100/203. -/
theorem cell13_arrivals :
    iter 100 28907958034 = 1 ∧ iter 203 260171622305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28907958034 ↔ P 260171622305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28907958034 ≠ iter k 260171622305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3063: u = 11427 + 3063*32768 = 100379811, B = 57818771218, arrivals 128/147. -/
theorem cell14_arrivals :
    iter 128 57818771218 = 1 ∧ iter 147 520368940961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57818771218 ↔ P 520368940961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57818771218 ≠ iter k 520368940961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3063: u = 27811 + 3063*131072 = 401501347, B = 231264775954, arrivals 149/103. -/
theorem cell16_arrivals :
    iter 149 231264775954 = 1 ∧ iter 103 2081382983585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231264775954 ↔ P 2081382983585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 2. -/
theorem cell16_meet : iter 148 231264775954 = iter 148 2081382983585 := by
  decide +kernel
/-- Cell 17 at j = 3063: u = 224419 + 3063*262144 = 803171491, B = 462626778898, arrivals 207/134. -/
theorem cell17_arrivals :
    iter 207 462626778898 = 1 ∧ iter 134 4163641010081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462626778898 ↔ P 4163641010081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 462626778898 ≠ iter k 4163641010081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3063: u = 93347 + 3063*524288 = 1605987491, B = 925048794898, arrivals 135/135. -/
theorem cell18_arrivals :
    iter 135 925048794898 = 1 ∧ iter 135 8325439154081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925048794898 ↔ P 8325439154081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 32631536. -/
theorem cell18_meet : iter 56 925048794898 = iter 56 8325439154081 := by
  decide +kernel
/-- Cell 28 at j = 3063: u = 409824419 + 3063*452984832 = 1387902364835, B = 799431762145042, arrivals 278/278. -/
theorem cell28_arrivals :
    iter 278 799431762145042 = 1 ∧ iter 278 7194885859305377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799431762145042 ↔ P 7194885859305377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 2088913691. -/
theorem cell28_meet : iter 55 799431762145042 = iter 55 7194885859305377 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3063: [1, 3, 5, 6, 8, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7057810 ≠ iter k 63520289 ∧
    iter k 28235026 ≠ iter k 254115233 ∧
    iter k 112916242 ≠ iter k 1016246177 ∧
    iter k 225885970 ≠ iter k 2032973729 ∧
    iter k 903556882 ≠ iter k 8132011937 ∧
    iter k 28907958034 ≠ iter k 260171622305 ∧
    iter k 57818771218 ≠ iter k 520368940961 ∧
    iter k 462626778898 ≠ iter k 4163641010081 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3063
