set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3261.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3261, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3261 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3261.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3261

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










/-- Cell 0 at j = 3261: u = 0 + 3261*2 = 6522, B = 3756754, arrivals 60/122. -/
theorem cell0_arrivals :
    iter 60 3756754 = 1 ∧ iter 122 33810785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3756754 ↔ P 33810785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3756754 = iter 121 33810785 := by
  decide +kernel
/-- Cell 1 at j = 3261: u = 1 + 3261*4 = 13045, B = 7514002, arrivals 107/123. -/
theorem cell1_arrivals :
    iter 107 7514002 = 1 ∧ iter 123 67626017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7514002 ↔ P 67626017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7514002 = iter 122 67626017 := by
  decide +kernel
/-- Cell 2 at j = 3261: u = 7 + 3261*8 = 26095, B = 15030802, arrivals 124/192. -/
theorem cell2_arrivals :
    iter 124 15030802 = 1 ∧ iter 192 135277217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15030802 ↔ P 135277217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 191, value 2. -/
theorem cell2_meet : iter 191 15030802 = iter 191 135277217 := by
  decide +kernel
/-- Cell 3 at j = 3261: u = 11 + 3261*16 = 52187, B = 30059794, arrivals 109/79. -/
theorem cell3_arrivals :
    iter 109 30059794 = 1 ∧ iter 79 270538145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30059794 ↔ P 270538145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 108, value 2. -/
theorem cell3_meet : iter 108 30059794 = iter 108 270538145 := by
  decide +kernel
/-- Cell 4 at j = 3261: u = 19 + 3261*32 = 104371, B = 60117778, arrivals 126/118. -/
theorem cell4_arrivals :
    iter 126 60117778 = 1 ∧ iter 118 541060001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60117778 ↔ P 541060001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 60117778 = iter 125 541060001 := by
  decide +kernel
/-- Cell 5 at j = 3261: u = 3 + 3261*64 = 208707, B = 120215314, arrivals 119/138. -/
theorem cell5_arrivals :
    iter 119 120215314 = 1 ∧ iter 138 1081937825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120215314 ↔ P 1081937825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 120215314 ≠ iter k 1081937825 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3261: u = 99 + 3261*128 = 417507, B = 240484114, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 240484114 = 1 ∧ iter 112 2164357025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240484114 ↔ P 2164357025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 83, value 911. -/
theorem cell6_meet : iter 83 240484114 = iter 83 2164357025 := by
  decide +kernel
/-- Cell 7 at j = 3261: u = 35 + 3261*256 = 834851, B = 480874258, arrivals 67/113. -/
theorem cell7_arrivals :
    iter 67 480874258 = 1 ∧ iter 113 4327868321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480874258 ↔ P 4327868321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 112, value 2. -/
theorem cell7_meet : iter 112 480874258 = iter 112 4327868321 := by
  decide +kernel
/-- Cell 8 at j = 3261: u = 419 + 3261*512 = 1670051, B = 961949458, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 961949458 = 1 ∧ iter 114 8657545121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961949458 ↔ P 8657545121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 4284992. -/
theorem cell8_meet : iter 30 961949458 = iter 30 8657545121 := by
  decide +kernel
/-- Cell 9 at j = 3261: u = 675 + 3261*1024 = 3339939, B = 1923804946, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 1923804946 = 1 ∧ iter 123 17314244513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1923804946 ↔ P 17314244513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 22852172. -/
theorem cell9_meet : iter 27 1923804946 = iter 27 17314244513 := by
  decide +kernel
/-- Cell 10 at j = 3261: u = 163 + 3261*2048 = 6678691, B = 3846926098, arrivals 124/124. -/
theorem cell10_arrivals :
    iter 124 3846926098 = 1 ∧ iter 124 34622334881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3846926098 ↔ P 34622334881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 51, value 13027412. -/
theorem cell10_meet : iter 51 3846926098 = iter 51 34622334881 := by
  decide +kernel
/-- Cell 11 at j = 3261: u = 1187 + 3261*4096 = 13358243, B = 7694348050, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 7694348050 = 1 ∧ iter 125 69249132449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7694348050 ↔ P 69249132449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 59, value 8244443. -/
theorem cell11_meet : iter 59 7694348050 = iter 59 69249132449 := by
  decide +kernel
/-- Cell 12 at j = 3261: u = 7331 + 3261*8192 = 26721443, B = 15391551250, arrivals 199/202. -/
theorem cell12_arrivals :
    iter 199 15391551250 = 1 ∧ iter 202 138523961249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15391551250 ↔ P 138523961249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15391551250 ≠ iter k 138523961249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3261: u = 3235 + 3261*16384 = 53431459, B = 30776520466, arrivals 135/89. -/
theorem cell13_arrivals :
    iter 135 30776520466 = 1 ∧ iter 89 276988684193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30776520466 ↔ P 276988684193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 2. -/
theorem cell13_meet : iter 134 30776520466 = iter 134 276988684193 := by
  decide +kernel
/-- Cell 14 at j = 3261: u = 11427 + 3261*32768 = 106867875, B = 61555896082, arrivals 212/174. -/
theorem cell14_arrivals :
    iter 212 61555896082 = 1 ∧ iter 174 554003064737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61555896082 ↔ P 554003064737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 61555896082 = iter 211 554003064737 := by
  decide +kernel
/-- Cell 16 at j = 3261: u = 27811 + 3261*131072 = 427453603, B = 246213275410, arrivals 138/203. -/
theorem cell16_arrivals :
    iter 138 246213275410 = 1 ∧ iter 203 2215919478689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246213275410 ↔ P 2215919478689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 246213275410 ≠ iter k 2215919478689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3261: u = 224419 + 3261*262144 = 855076003, B = 492523777810, arrivals 177/207. -/
theorem cell17_arrivals :
    iter 177 492523777810 = 1 ∧ iter 207 4432714000289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492523777810 ↔ P 4432714000289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 492523777810 = iter 206 4432714000289 := by
  decide +kernel
/-- Cell 18 at j = 3261: u = 93347 + 3261*524288 = 1709796515, B = 984842792722, arrivals 132/281. -/
theorem cell18_arrivals :
    iter 132 984842792722 = 1 ∧ iter 281 8863585134497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984842792722 ↔ P 8863585134497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 984842792722 ≠ iter k 8863585134497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3261: u = 409824419 + 3261*452984832 = 1477593361571, B = 851093776264978, arrivals 183/213. -/
theorem cell28_arrivals :
    iter 183 851093776264978 = 1 ∧ iter 213 7659843986384801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851093776264978 ↔ P 7659843986384801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 212, value 2. -/
theorem cell28_meet : iter 212 851093776264978 = iter 212 7659843986384801 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3261: [5, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 120215314 ≠ iter k 1081937825 ∧
    iter k 15391551250 ≠ iter k 138523961249 ∧
    iter k 246213275410 ≠ iter k 2215919478689 ∧
    iter k 984842792722 ≠ iter k 8863585134497 :=
  ⟨cell5_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3261
