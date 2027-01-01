set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3785.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3785, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3785 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3785.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3785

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










/-- Cell 0 at j = 3785: u = 0 + 3785*2 = 7570, B = 4360402, arrivals 73/84. -/
theorem cell0_arrivals :
    iter 73 4360402 = 1 ∧ iter 84 39243617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4360402 ↔ P 39243617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4360402 ≠ iter k 39243617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3785: u = 1 + 3785*4 = 15141, B = 8721298, arrivals 85/158. -/
theorem cell1_arrivals :
    iter 85 8721298 = 1 ∧ iter 158 78491681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8721298 ↔ P 78491681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8721298 ≠ iter k 78491681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3785: u = 7 + 3785*8 = 30287, B = 17445394, arrivals 140/140. -/
theorem cell2_arrivals :
    iter 140 17445394 = 1 ∧ iter 140 157008545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17445394 ↔ P 157008545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 20. -/
theorem cell2_meet : iter 134 17445394 = iter 134 157008545 := by
  decide +kernel
/-- Cell 3 at j = 3785: u = 11 + 3785*16 = 60571, B = 34888978, arrivals 103/68. -/
theorem cell3_arrivals :
    iter 103 34888978 = 1 ∧ iter 68 314000801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34888978 ↔ P 314000801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34888978 ≠ iter k 314000801 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3785: u = 19 + 3785*32 = 121139, B = 69776146, arrivals 104/88. -/
theorem cell4_arrivals :
    iter 104 69776146 = 1 ∧ iter 88 627985313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69776146 ↔ P 627985313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 103, value 2. -/
theorem cell4_meet : iter 103 69776146 = iter 103 627985313 := by
  decide +kernel
/-- Cell 5 at j = 3785: u = 3 + 3785*64 = 242243, B = 139532050, arrivals 78/78. -/
theorem cell5_arrivals :
    iter 78 139532050 = 1 ∧ iter 78 1255788449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139532050 ↔ P 1255788449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 35358932. -/
theorem cell5_meet : iter 21 139532050 = iter 21 1255788449 := by
  decide +kernel
/-- Cell 6 at j = 3785: u = 99 + 3785*128 = 484579, B = 279117586, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 279117586 = 1 ∧ iter 90 2512058273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279117586 ↔ P 2512058273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 47154278. -/
theorem cell6_meet : iter 20 279117586 = iter 20 2512058273 := by
  decide +kernel
/-- Cell 7 at j = 3785: u = 35 + 3785*256 = 968995, B = 558141202, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 558141202 = 1 ∧ iter 80 5023270817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558141202 ↔ P 5023270817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 83815715. -/
theorem cell7_meet : iter 17 558141202 = iter 17 5023270817 := by
  decide +kernel
/-- Cell 8 at j = 3785: u = 419 + 3785*512 = 1938339, B = 1116483346, arrivals 81/81. -/
theorem cell8_arrivals :
    iter 81 1116483346 = 1 ∧ iter 81 10048350113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116483346 ↔ P 10048350113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 62873102. -/
theorem cell8_meet : iter 20 1116483346 = iter 20 10048350113 := by
  decide +kernel
/-- Cell 9 at j = 3785: u = 675 + 3785*1024 = 3876515, B = 2232872722, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2232872722 = 1 ∧ iter 109 20095854497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2232872722 ↔ P 20095854497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 62870456. -/
theorem cell9_meet : iter 21 2232872722 = iter 21 20095854497 := by
  decide +kernel
/-- Cell 10 at j = 3785: u = 163 + 3785*2048 = 7751843, B = 4465061650, arrivals 129/167. -/
theorem cell10_arrivals :
    iter 129 4465061650 = 1 ∧ iter 167 40185554849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4465061650 ↔ P 40185554849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4465061650 = iter 166 40185554849 := by
  decide +kernel
/-- Cell 11 at j = 3785: u = 1187 + 3785*4096 = 15504547, B = 8930619154, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8930619154 = 1 ∧ iter 187 80375572385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8930619154 ↔ P 80375572385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 28320887. -/
theorem cell11_meet : iter 40 8930619154 = iter 40 80375572385 := by
  decide +kernel
/-- Cell 12 at j = 3785: u = 7331 + 3785*8192 = 31014051, B = 17864093458, arrivals 150/131. -/
theorem cell12_arrivals :
    iter 150 17864093458 = 1 ∧ iter 131 160776841121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17864093458 ↔ P 160776841121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17864093458 ≠ iter k 160776841121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3785: u = 3235 + 3785*16384 = 62016675, B = 35721604882, arrivals 97/132. -/
theorem cell13_arrivals :
    iter 97 35721604882 = 1 ∧ iter 132 321494443937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35721604882 ↔ P 321494443937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35721604882 ≠ iter k 321494443937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3785: u = 11427 + 3785*32768 = 124038307, B = 71446064914, arrivals 98/190. -/
theorem cell14_arrivals :
    iter 98 71446064914 = 1 ∧ iter 190 643014584225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71446064914 ↔ P 643014584225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 71446064914 = iter 189 643014584225 := by
  decide +kernel
/-- Cell 16 at j = 3785: u = 27811 + 3785*131072 = 496135331, B = 285773950738, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 285773950738 = 1 ∧ iter 135 2571965556641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285773950738 ↔ P 2571965556641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 59670767. -/
theorem cell16_meet : iter 36 285773950738 = iter 36 2571965556641 := by
  decide +kernel
/-- Cell 17 at j = 3785: u = 224419 + 3785*262144 = 992439459, B = 571645128466, arrivals 101/239. -/
theorem cell17_arrivals :
    iter 101 571645128466 = 1 ∧ iter 239 5144806156193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571645128466 ↔ P 5144806156193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 571645128466 = iter 238 5144806156193 := by
  decide +kernel
/-- Cell 18 at j = 3785: u = 93347 + 3785*524288 = 1984523427, B = 1143085494034, arrivals 137/167. -/
theorem cell18_arrivals :
    iter 137 1143085494034 = 1 ∧ iter 167 10287769446305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143085494034 ↔ P 10287769446305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1143085494034 = iter 166 10287769446305 := by
  decide +kernel
/-- Cell 28 at j = 3785: u = 409824419 + 3785*452984832 = 1714957413539, B = 987815470198546, arrivals 305/207. -/
theorem cell28_arrivals :
    iter 305 987815470198546 = 1 ∧ iter 207 8890339231786913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987815470198546 ↔ P 8890339231786913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 304, value 2. -/
theorem cell28_meet : iter 304 987815470198546 = iter 304 8890339231786913 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3785: [0, 1, 3, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4360402 ≠ iter k 39243617 ∧
    iter k 8721298 ≠ iter k 78491681 ∧
    iter k 34888978 ≠ iter k 314000801 ∧
    iter k 17864093458 ≠ iter k 160776841121 ∧
    iter k 35721604882 ≠ iter k 321494443937 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3785
