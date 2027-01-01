set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 741.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 741, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 741 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 741.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ741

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










/-- Cell 0 at j = 741: u = 0 + 741*2 = 1482, B = 853714, arrivals 85/142. -/
theorem cell0_arrivals :
    iter 85 853714 = 1 ∧ iter 142 7683425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853714 ↔ P 7683425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 853714 ≠ iter k 7683425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 741: u = 1 + 741*4 = 2965, B = 1707922, arrivals 54/135. -/
theorem cell1_arrivals :
    iter 54 1707922 = 1 ∧ iter 135 15371297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1707922 ↔ P 15371297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1707922 ≠ iter k 15371297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 741: u = 7 + 741*8 = 5935, B = 3418642, arrivals 125/228. -/
theorem cell2_arrivals :
    iter 125 3418642 = 1 ∧ iter 228 30767777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3418642 ↔ P 30767777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3418642 ≠ iter k 30767777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 741: u = 11 + 741*16 = 11867, B = 6835474, arrivals 164/164. -/
theorem cell3_arrivals :
    iter 164 6835474 = 1 ∧ iter 164 61519265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6835474 ↔ P 61519265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 3897416. -/
theorem cell3_meet : iter 23 6835474 = iter 23 61519265 := by
  decide +kernel
/-- Cell 4 at j = 741: u = 19 + 741*32 = 23731, B = 13669138, arrivals 100/230. -/
theorem cell4_arrivals :
    iter 100 13669138 = 1 ∧ iter 230 123022241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13669138 ↔ P 123022241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 229, value 2. -/
theorem cell4_meet : iter 229 13669138 = iter 229 123022241 := by
  decide +kernel
/-- Cell 5 at j = 741: u = 3 + 741*64 = 47427, B = 27318034, arrivals 142/158. -/
theorem cell5_arrivals :
    iter 142 27318034 = 1 ∧ iter 158 245862305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27318034 ↔ P 245862305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 27318034 = iter 157 245862305 := by
  decide +kernel
/-- Cell 6 at j = 741: u = 99 + 741*128 = 94947, B = 54689554, arrivals 94/167. -/
theorem cell6_arrivals :
    iter 94 54689554 = 1 ∧ iter 167 492205985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54689554 ↔ P 492205985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 54689554 ≠ iter k 492205985 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 741: u = 35 + 741*256 = 189731, B = 109285138, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 109285138 = 1 ∧ iter 160 983566241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109285138 ↔ P 983566241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 5192633. -/
theorem cell7_meet : iter 25 109285138 = iter 25 983566241 := by
  decide +kernel
/-- Cell 8 at j = 741: u = 419 + 741*512 = 379811, B = 218771218, arrivals 77/77. -/
theorem cell8_arrivals :
    iter 77 218771218 = 1 ∧ iter 77 1968940961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218771218 ↔ P 1968940961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 3898055. -/
theorem cell8_meet : iter 28 218771218 = iter 28 1968940961 := by
  decide +kernel
/-- Cell 9 at j = 741: u = 675 + 741*1024 = 759459, B = 437448466, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 437448466 = 1 ∧ iter 151 3937036193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437448466 ↔ P 3937036193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 693623. -/
theorem cell9_meet : iter 41 437448466 = iter 41 3937036193 := by
  decide +kernel
/-- Cell 10 at j = 741: u = 163 + 741*2048 = 1517731, B = 874213138, arrivals 147/133. -/
theorem cell10_arrivals :
    iter 147 874213138 = 1 ∧ iter 133 7867918241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874213138 ↔ P 7867918241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 874213138 = iter 146 7867918241 := by
  decide +kernel
/-- Cell 11 at j = 741: u = 1187 + 741*4096 = 3036323, B = 1748922130, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 1748922130 = 1 ∧ iter 145 15740299169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1748922130 ↔ P 15740299169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 11685827. -/
theorem cell11_meet : iter 31 1748922130 = iter 31 15740299169 := by
  decide +kernel
/-- Cell 12 at j = 741: u = 7331 + 741*8192 = 6077603, B = 3500699410, arrivals 135/100. -/
theorem cell12_arrivals :
    iter 135 3500699410 = 1 ∧ iter 100 31506294689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3500699410 ↔ P 31506294689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3500699410 ≠ iter k 31506294689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 741: u = 3235 + 741*16384 = 12143779, B = 6994816786, arrivals 147/166. -/
theorem cell13_arrivals :
    iter 147 6994816786 = 1 ∧ iter 166 62953351073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6994816786 ↔ P 62953351073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6994816786 ≠ iter k 62953351073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 741: u = 11427 + 741*32768 = 24292515, B = 13992488722, arrivals 167/167. -/
theorem cell14_arrivals :
    iter 167 13992488722 = 1 ∧ iter 167 125932398497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13992488722 ↔ P 125932398497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 101, value 320933. -/
theorem cell14_meet : iter 101 13992488722 = iter 101 125932398497 := by
  decide +kernel
/-- Cell 16 at j = 741: u = 27811 + 741*131072 = 97152163, B = 55959645970, arrivals 101/139. -/
theorem cell16_arrivals :
    iter 101 55959645970 = 1 ∧ iter 139 503636813729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55959645970 ↔ P 503636813729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 138, value 2. -/
theorem cell16_meet : iter 138 55959645970 = iter 138 503636813729 := by
  decide +kernel
/-- Cell 17 at j = 741: u = 224419 + 741*262144 = 194473123, B = 112016518930, arrivals 102/262. -/
theorem cell17_arrivals :
    iter 102 112016518930 = 1 ∧ iter 262 1008148670369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112016518930 ↔ P 1008148670369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 261, value 2. -/
theorem cell17_meet : iter 261 112016518930 = iter 261 1008148670369 := by
  decide +kernel
/-- Cell 18 at j = 741: u = 93347 + 741*524288 = 388590755, B = 223828274962, arrivals 179/141. -/
theorem cell18_arrivals :
    iter 179 223828274962 = 1 ∧ iter 141 2014454474657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223828274962 ↔ P 2014454474657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 178, value 2. -/
theorem cell18_meet : iter 178 223828274962 = iter 178 2014454474657 := by
  decide +kernel
/-- Cell 28 at j = 741: u = 409824419 + 741*452984832 = 336071584931, B = 193577232920338, arrivals 160/160. -/
theorem cell28_arrivals :
    iter 160 193577232920338 = 1 ∧ iter 160 1742195096283041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193577232920338 ↔ P 1742195096283041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 149, value 227. -/
theorem cell28_meet : iter 149 193577232920338 = iter 149 1742195096283041 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 741: [0, 1, 2, 6, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 853714 ≠ iter k 7683425 ∧
    iter k 1707922 ≠ iter k 15371297 ∧
    iter k 3418642 ≠ iter k 30767777 ∧
    iter k 54689554 ≠ iter k 492205985 ∧
    iter k 3500699410 ≠ iter k 31506294689 ∧
    iter k 6994816786 ≠ iter k 62953351073 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ741
