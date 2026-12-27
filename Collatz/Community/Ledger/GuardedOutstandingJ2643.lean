set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2643.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2643, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2643 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2643.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2643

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










/-- Cell 0 at j = 2643: u = 0 + 2643*2 = 5286, B = 3044818, arrivals 147/90. -/
theorem cell0_arrivals :
    iter 147 3044818 = 1 ∧ iter 90 27403361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3044818 ↔ P 27403361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3044818 ≠ iter k 27403361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2643: u = 1 + 2643*4 = 10573, B = 6090130, arrivals 148/148. -/
theorem cell1_arrivals :
    iter 148 6090130 = 1 ∧ iter 148 54811169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6090130 ↔ P 54811169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 6113. -/
theorem cell1_meet : iter 48 6090130 = iter 48 54811169 := by
  decide +kernel
/-- Cell 2 at j = 2643: u = 7 + 2643*8 = 21151, B = 12183058, arrivals 114/76. -/
theorem cell2_arrivals :
    iter 114 12183058 = 1 ∧ iter 76 109647521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12183058 ↔ P 109647521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 12183058 = iter 113 109647521 := by
  decide +kernel
/-- Cell 3 at j = 2643: u = 11 + 2643*16 = 42299, B = 24364306, arrivals 150/177. -/
theorem cell3_arrivals :
    iter 150 24364306 = 1 ∧ iter 177 219278753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24364306 ↔ P 219278753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24364306 ≠ iter k 219278753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2643: u = 19 + 2643*32 = 84595, B = 48726802, arrivals 189/189. -/
theorem cell4_arrivals :
    iter 189 48726802 = 1 ∧ iter 189 438541217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48726802 ↔ P 438541217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 3129092. -/
theorem cell4_meet : iter 42 48726802 = iter 42 438541217 := by
  decide +kernel
/-- Cell 5 at j = 2643: u = 3 + 2643*64 = 169155, B = 97433362, arrivals 117/163. -/
theorem cell5_arrivals :
    iter 117 97433362 = 1 ∧ iter 163 876900257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97433362 ↔ P 876900257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 97433362 = iter 162 876900257 := by
  decide +kernel
/-- Cell 6 at j = 2643: u = 99 + 2643*128 = 338403, B = 194920210, arrivals 118/161. -/
theorem cell6_arrivals :
    iter 118 194920210 = 1 ∧ iter 161 1754281889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194920210 ↔ P 1754281889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 194920210 ≠ iter k 1754281889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2643: u = 35 + 2643*256 = 676643, B = 389746450, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 389746450 = 1 ∧ iter 116 3507718049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389746450 ↔ P 3507718049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 131687957. -/
theorem cell7_meet : iter 19 389746450 = iter 19 3507718049 := by
  decide +kernel
/-- Cell 8 at j = 2643: u = 419 + 2643*512 = 1353635, B = 779693842, arrivals 120/163. -/
theorem cell8_arrivals :
    iter 120 779693842 = 1 ∧ iter 163 7017244577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779693842 ↔ P 7017244577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 779693842 ≠ iter k 7017244577 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2643: u = 675 + 2643*1024 = 2707107, B = 1559293714, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1559293714 = 1 ∧ iter 118 14033643425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1559293714 ↔ P 14033643425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 96, value 524. -/
theorem cell9_meet : iter 96 1559293714 = iter 96 14033643425 := by
  decide +kernel
/-- Cell 10 at j = 2643: u = 163 + 2643*2048 = 5413027, B = 3117903634, arrivals 119/119. -/
theorem cell10_arrivals :
    iter 119 3117903634 = 1 ∧ iter 119 28061132705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3117903634 ↔ P 28061132705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 26102. -/
theorem cell10_meet : iter 66 3117903634 = iter 66 28061132705 := by
  decide +kernel
/-- Cell 11 at j = 2643: u = 1187 + 2643*4096 = 10826915, B = 6236303122, arrivals 101/261. -/
theorem cell11_arrivals :
    iter 101 6236303122 = 1 ∧ iter 261 56126728097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6236303122 ↔ P 56126728097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 260, value 2. -/
theorem cell11_meet : iter 260 6236303122 = iter 260 56126728097 := by
  decide +kernel
/-- Cell 12 at j = 2643: u = 7331 + 2643*8192 = 21658787, B = 12475461394, arrivals 121/121. -/
theorem cell12_arrivals :
    iter 121 12475461394 = 1 ∧ iter 121 112279152545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12475461394 ↔ P 112279152545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 95, value 2792. -/
theorem cell12_meet : iter 95 12475461394 = iter 95 112279152545 := by
  decide +kernel
/-- Cell 13 at j = 2643: u = 3235 + 2643*16384 = 43306147, B = 24944340754, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 24944340754 = 1 ∧ iter 187 224499066785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24944340754 ↔ P 224499066785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 117, value 6365. -/
theorem cell13_meet : iter 117 24944340754 = iter 117 224499066785 := by
  decide +kernel
/-- Cell 14 at j = 2643: u = 11427 + 2643*32768 = 86617251, B = 49891536658, arrivals 123/123. -/
theorem cell14_arrivals :
    iter 123 49891536658 = 1 ∧ iter 123 449023829921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49891536658 ↔ P 449023829921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 44, value 29665622. -/
theorem cell14_meet : iter 44 49891536658 = iter 44 449023829921 := by
  decide +kernel
/-- Cell 16 at j = 2643: u = 27811 + 2643*131072 = 346451107, B = 199555837714, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 199555837714 = 1 ∧ iter 182 1796002539425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199555837714 ↔ P 1796002539425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 888918887. -/
theorem cell16_meet : iter 30 199555837714 = iter 30 1796002539425 := by
  decide +kernel
/-- Cell 17 at j = 2643: u = 224419 + 2643*262144 = 693071011, B = 399208902418, arrivals 202/126. -/
theorem cell17_arrivals :
    iter 202 399208902418 = 1 ∧ iter 126 3592880121761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399208902418 ↔ P 3592880121761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 399208902418 = iter 201 3592880121761 := by
  decide +kernel
/-- Cell 18 at j = 2643: u = 93347 + 2643*524288 = 1385786531, B = 798213041938, arrivals 184/130. -/
theorem cell18_arrivals :
    iter 184 798213041938 = 1 ∧ iter 130 7183917377441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798213041938 ↔ P 7183917377441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 798213041938 = iter 183 7183917377441 := by
  decide +kernel
/-- Cell 28 at j = 2643: u = 409824419 + 2643*452984832 = 1197648735395, B = 689845671587602, arrivals 430/197. -/
theorem cell28_arrivals :
    iter 430 689845671587602 = 1 ∧ iter 197 6208611044288417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689845671587602 ↔ P 6208611044288417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 689845671587602 ≠ iter k 6208611044288417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2643: [0, 3, 6, 8, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3044818 ≠ iter k 27403361 ∧
    iter k 24364306 ≠ iter k 219278753 ∧
    iter k 194920210 ≠ iter k 1754281889 ∧
    iter k 779693842 ≠ iter k 7017244577 ∧
    iter k 689845671587602 ≠ iter k 6208611044288417 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2643
