set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2844.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2844, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2844 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2844.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2844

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










/-- Cell 0 at j = 2844: u = 0 + 2844*2 = 5688, B = 3276370, arrivals 60/117. -/
theorem cell0_arrivals :
    iter 60 3276370 = 1 ∧ iter 117 29487329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3276370 ↔ P 29487329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3276370 ≠ iter k 29487329 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2844: u = 1 + 2844*4 = 11377, B = 6553234, arrivals 61/129. -/
theorem cell1_arrivals :
    iter 61 6553234 = 1 ∧ iter 129 58979105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6553234 ↔ P 58979105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6553234 = iter 128 58979105 := by
  decide +kernel
/-- Cell 2 at j = 2844: u = 7 + 2844*8 = 22759, B = 13109266, arrivals 138/114. -/
theorem cell2_arrivals :
    iter 138 13109266 = 1 ∧ iter 114 117983393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13109266 ↔ P 117983393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 13109266 = iter 137 117983393 := by
  decide +kernel
/-- Cell 3 at j = 2844: u = 11 + 2844*16 = 45515, B = 26216722, arrivals 196/101. -/
theorem cell3_arrivals :
    iter 196 26216722 = 1 ∧ iter 101 235950497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26216722 ↔ P 235950497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26216722 ≠ iter k 235950497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2844: u = 19 + 2844*32 = 91027, B = 52431634, arrivals 205/197. -/
theorem cell4_arrivals :
    iter 205 52431634 = 1 ∧ iter 197 471884705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52431634 ↔ P 471884705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 204, value 2. -/
theorem cell4_meet : iter 204 52431634 = iter 204 471884705 := by
  decide +kernel
/-- Cell 5 at j = 2844: u = 3 + 2844*64 = 182019, B = 104843026, arrivals 117/133. -/
theorem cell5_arrivals :
    iter 117 104843026 = 1 ∧ iter 133 943587233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104843026 ↔ P 943587233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 2. -/
theorem cell5_meet : iter 132 104843026 = iter 132 943587233 := by
  decide +kernel
/-- Cell 6 at j = 2844: u = 99 + 2844*128 = 364131, B = 209739538, arrivals 118/96. -/
theorem cell6_arrivals :
    iter 118 209739538 = 1 ∧ iter 96 1887655841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209739538 ↔ P 1887655841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 209739538 = iter 117 1887655841 := by
  decide +kernel
/-- Cell 7 at j = 2844: u = 35 + 2844*256 = 728099, B = 419385106, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 419385106 = 1 ∧ iter 135 3774465953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419385106 ↔ P 3774465953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41985866. -/
theorem cell7_meet : iter 16 419385106 = iter 16 3774465953 := by
  decide +kernel
/-- Cell 8 at j = 2844: u = 419 + 2844*512 = 1456547, B = 838971154, arrivals 293/120. -/
theorem cell8_arrivals :
    iter 293 838971154 = 1 ∧ iter 120 7550740385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838971154 ↔ P 7550740385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 838971154 ≠ iter k 7550740385 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2844: u = 675 + 2844*1024 = 2912931, B = 1677848338, arrivals 121/137. -/
theorem cell9_arrivals :
    iter 121 1677848338 = 1 ∧ iter 137 15100635041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1677848338 ↔ P 15100635041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 1677848338 = iter 136 15100635041 := by
  decide +kernel
/-- Cell 10 at j = 2844: u = 163 + 2844*2048 = 5824675, B = 3355012882, arrivals 249/184. -/
theorem cell10_arrivals :
    iter 249 3355012882 = 1 ∧ iter 184 30195115937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3355012882 ↔ P 30195115937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3355012882 ≠ iter k 30195115937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2844: u = 1187 + 2844*4096 = 11650211, B = 6710521618, arrivals 139/123. -/
theorem cell11_arrivals :
    iter 139 6710521618 = 1 ∧ iter 123 60394694561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6710521618 ↔ P 60394694561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 6710521618 = iter 138 60394694561 := by
  decide +kernel
/-- Cell 12 at j = 2844: u = 7331 + 2844*8192 = 23305379, B = 13423898386, arrivals 148/205. -/
theorem cell12_arrivals :
    iter 148 13423898386 = 1 ∧ iter 205 120815085473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13423898386 ↔ P 120815085473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13423898386 ≠ iter k 120815085473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2844: u = 3235 + 2844*16384 = 46599331, B = 26841214738, arrivals 206/225. -/
theorem cell13_arrivals :
    iter 206 26841214738 = 1 ∧ iter 225 241570932641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26841214738 ↔ P 241570932641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26841214738 ≠ iter k 241570932641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2844: u = 11427 + 2844*32768 = 93203619, B = 53685284626, arrivals 104/104. -/
theorem cell14_arrivals :
    iter 104 53685284626 = 1 ∧ iter 104 483167561633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53685284626 ↔ P 483167561633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 302662073. -/
theorem cell14_meet : iter 36 53685284626 = iter 36 483167561633 := by
  decide +kernel
/-- Cell 16 at j = 2844: u = 27811 + 2844*131072 = 372796579, B = 214730829586, arrivals 209/114. -/
theorem cell16_arrivals :
    iter 209 214730829586 = 1 ∧ iter 114 1932577466273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214730829586 ↔ P 1932577466273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 214730829586 ≠ iter k 1932577466273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2844: u = 224419 + 2844*262144 = 745761955, B = 429558886162, arrivals 302/161. -/
theorem cell17_arrivals :
    iter 302 429558886162 = 1 ∧ iter 161 3866029975457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429558886162 ↔ P 3866029975457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 429558886162 ≠ iter k 3866029975457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2844: u = 93347 + 2844*524288 = 1491168419, B = 858913009426, arrivals 146/211. -/
theorem cell18_arrivals :
    iter 146 858913009426 = 1 ∧ iter 211 7730217084833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858913009426 ↔ P 7730217084833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 858913009426 ≠ iter k 7730217084833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2844: u = 409824419 + 2844*452984832 = 1288698686627, B = 742290443497234, arrivals 319/216. -/
theorem cell28_arrivals :
    iter 319 742290443497234 = 1 ∧ iter 216 6680613991475105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742290443497234 ↔ P 6680613991475105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 742290443497234 ≠ iter k 6680613991475105 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2844: [0, 3, 8, 10, 12, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3276370 ≠ iter k 29487329 ∧
    iter k 26216722 ≠ iter k 235950497 ∧
    iter k 838971154 ≠ iter k 7550740385 ∧
    iter k 3355012882 ≠ iter k 30195115937 ∧
    iter k 13423898386 ≠ iter k 120815085473 ∧
    iter k 26841214738 ≠ iter k 241570932641 ∧
    iter k 214730829586 ≠ iter k 1932577466273 ∧
    iter k 429558886162 ≠ iter k 3866029975457 ∧
    iter k 858913009426 ≠ iter k 7730217084833 ∧
    iter k 742290443497234 ≠ iter k 6680613991475105 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2844
