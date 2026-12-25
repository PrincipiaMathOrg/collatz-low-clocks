set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1781.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1781, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1781 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1781.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1781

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










/-- Cell 0 at j = 1781: u = 0 + 1781*2 = 3562, B = 2051794, arrivals 91/121. -/
theorem cell0_arrivals :
    iter 91 2051794 = 1 ∧ iter 121 18466145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2051794 ↔ P 18466145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 120, value 2. -/
theorem cell0_meet : iter 120 2051794 = iter 120 18466145 := by
  decide +kernel
/-- Cell 1 at j = 1781: u = 1 + 1781*4 = 7125, B = 4104082, arrivals 141/179. -/
theorem cell1_arrivals :
    iter 141 4104082 = 1 ∧ iter 179 36936737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4104082 ↔ P 36936737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 178, value 2. -/
theorem cell1_meet : iter 178 4104082 = iter 178 36936737 := by
  decide +kernel
/-- Cell 2 at j = 1781: u = 7 + 1781*8 = 14255, B = 8210962, arrivals 112/215. -/
theorem cell2_arrivals :
    iter 112 8210962 = 1 ∧ iter 215 73898657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8210962 ↔ P 73898657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8210962 ≠ iter k 73898657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1781: u = 11 + 1781*16 = 28507, B = 16420114, arrivals 216/143. -/
theorem cell3_arrivals :
    iter 216 16420114 = 1 ∧ iter 143 147781025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16420114 ↔ P 147781025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16420114 ≠ iter k 147781025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1781: u = 19 + 1781*32 = 57011, B = 32838418, arrivals 217/133. -/
theorem cell4_arrivals :
    iter 217 32838418 = 1 ∧ iter 133 295545761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32838418 ↔ P 295545761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 216, value 2. -/
theorem cell4_meet : iter 216 32838418 = iter 216 295545761 := by
  decide +kernel
/-- Cell 5 at j = 1781: u = 3 + 1781*64 = 113987, B = 65656594, arrivals 283/145. -/
theorem cell5_arrivals :
    iter 283 65656594 = 1 ∧ iter 145 590909345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65656594 ↔ P 590909345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 282, value 2. -/
theorem cell5_meet : iter 282 65656594 = iter 282 590909345 := by
  decide +kernel
/-- Cell 6 at j = 1781: u = 99 + 1781*128 = 228067, B = 131366674, arrivals 119/219. -/
theorem cell6_arrivals :
    iter 119 131366674 = 1 ∧ iter 219 1182300065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131366674 ↔ P 1182300065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 218, value 2. -/
theorem cell6_meet : iter 218 131366674 = iter 218 1182300065 := by
  decide +kernel
/-- Cell 7 at j = 1781: u = 35 + 1781*256 = 455971, B = 262639378, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 262639378 = 1 ∧ iter 147 2363754401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262639378 ↔ P 2363754401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 42, value 624665. -/
theorem cell7_meet : iter 42 262639378 = iter 42 2363754401 := by
  decide +kernel
/-- Cell 8 at j = 1781: u = 419 + 1781*512 = 912291, B = 525479698, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 525479698 = 1 ∧ iter 132 4729317281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525479698 ↔ P 4729317281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 33290561. -/
theorem cell8_meet : iter 23 525479698 = iter 23 4729317281 := by
  decide +kernel
/-- Cell 9 at j = 1781: u = 675 + 1781*1024 = 1824419, B = 1050865426, arrivals 149/100. -/
theorem cell9_arrivals :
    iter 149 1050865426 = 1 ∧ iter 100 9457788833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050865426 ↔ P 9457788833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1050865426 ≠ iter k 9457788833 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1781: u = 163 + 1781*2048 = 3647651, B = 2101047058, arrivals 123/120. -/
theorem cell10_arrivals :
    iter 123 2101047058 = 1 ∧ iter 120 18909423521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2101047058 ↔ P 18909423521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2101047058 ≠ iter k 18909423521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1781: u = 1187 + 1781*4096 = 7296163, B = 4202589970, arrivals 189/159. -/
theorem cell11_arrivals :
    iter 189 4202589970 = 1 ∧ iter 159 37823309729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4202589970 ↔ P 37823309729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 188, value 2. -/
theorem cell11_meet : iter 188 4202589970 = iter 188 37823309729 := by
  decide +kernel
/-- Cell 12 at j = 1781: u = 7331 + 1781*8192 = 14597283, B = 8408035090, arrivals 152/252. -/
theorem cell12_arrivals :
    iter 152 8408035090 = 1 ∧ iter 252 75672315809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8408035090 ↔ P 75672315809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 251, value 2. -/
theorem cell12_meet : iter 251 8408035090 = iter 251 75672315809 := by
  decide +kernel
/-- Cell 13 at j = 1781: u = 3235 + 1781*16384 = 29183139, B = 16809488146, arrivals 88/88. -/
theorem cell13_arrivals :
    iter 88 16809488146 = 1 ∧ iter 88 151285393313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16809488146 ↔ P 151285393313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 30, value 24959216. -/
theorem cell13_meet : iter 30 16809488146 = iter 30 151285393313 := by
  decide +kernel
/-- Cell 14 at j = 1781: u = 11427 + 1781*32768 = 58371235, B = 33621831442, arrivals 154/170. -/
theorem cell14_arrivals :
    iter 154 33621831442 = 1 ∧ iter 170 302596482977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33621831442 ↔ P 302596482977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 33621831442 = iter 169 302596482977 := by
  decide +kernel
/-- Cell 16 at j = 1781: u = 27811 + 1781*131072 = 233467043, B = 134477016850, arrivals 126/164. -/
theorem cell16_arrivals :
    iter 126 134477016850 = 1 ∧ iter 164 1210293151649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134477016850 ↔ P 1210293151649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 2. -/
theorem cell16_meet : iter 163 134477016850 = iter 163 1210293151649 := by
  decide +kernel
/-- Cell 17 at j = 1781: u = 224419 + 1781*262144 = 467102883, B = 269051260690, arrivals 173/173. -/
theorem cell17_arrivals :
    iter 173 269051260690 = 1 ∧ iter 173 2421461346209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269051260690 ↔ P 2421461346209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 103, value 1542746. -/
theorem cell17_meet : iter 103 269051260690 = iter 103 2421461346209 := by
  decide +kernel
/-- Cell 18 at j = 1781: u = 93347 + 1781*524288 = 933850275, B = 537897758482, arrivals 128/158. -/
theorem cell18_arrivals :
    iter 128 537897758482 = 1 ∧ iter 158 4841079826337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537897758482 ↔ P 4841079826337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 157, value 2. -/
theorem cell18_meet : iter 157 537897758482 = iter 157 4841079826337 := by
  decide +kernel
/-- Cell 28 at j = 1781: u = 409824419 + 1781*452984832 = 807175810211, B = 464933266681618, arrivals 274/274. -/
theorem cell28_arrivals :
    iter 274 464933266681618 = 1 ∧ iter 274 4184399400134561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464933266681618 ↔ P 4184399400134561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 27303739373. -/
theorem cell28_meet : iter 41 464933266681618 = iter 41 4184399400134561 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1781: [2, 3, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8210962 ≠ iter k 73898657 ∧
    iter k 16420114 ≠ iter k 147781025 ∧
    iter k 1050865426 ≠ iter k 9457788833 ∧
    iter k 2101047058 ≠ iter k 18909423521 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1781
