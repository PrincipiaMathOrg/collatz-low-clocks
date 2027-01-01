set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 380.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 380, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 380 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 380.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ380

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










/-- Cell 0 at j = 380: u = 0 + 380*2 = 760, B = 437842, arrivals 122/98. -/
theorem cell0_arrivals :
    iter 122 437842 = 1 ∧ iter 98 3940577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437842 ↔ P 3940577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 437842 = iter 121 3940577 := by
  decide +kernel
/-- Cell 1 at j = 380: u = 1 + 380*4 = 1521, B = 876178, arrivals 142/142. -/
theorem cell1_arrivals :
    iter 142 876178 = 1 ∧ iter 142 7885601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876178 ↔ P 7885601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 60, value 470. -/
theorem cell1_meet : iter 60 876178 = iter 60 7885601 := by
  decide +kernel
/-- Cell 2 at j = 380: u = 7 + 380*8 = 3047, B = 1755154, arrivals 116/132. -/
theorem cell2_arrivals :
    iter 116 1755154 = 1 ∧ iter 132 15796385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1755154 ↔ P 15796385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 1755154 = iter 131 15796385 := by
  decide +kernel
/-- Cell 3 at j = 380: u = 11 + 380*16 = 6091, B = 3508498, arrivals 117/106. -/
theorem cell3_arrivals :
    iter 117 3508498 = 1 ∧ iter 106 31576481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3508498 ↔ P 31576481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3508498 ≠ iter k 31576481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 380: u = 19 + 380*32 = 12179, B = 7015186, arrivals 102/191. -/
theorem cell4_arrivals :
    iter 102 7015186 = 1 ∧ iter 191 63136673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7015186 ↔ P 63136673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7015186 ≠ iter k 63136673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 380: u = 3 + 380*64 = 24323, B = 14010130, arrivals 103/127. -/
theorem cell5_arrivals :
    iter 103 14010130 = 1 ∧ iter 127 126091169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14010130 ↔ P 126091169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 14010130 = iter 126 126091169 := by
  decide +kernel
/-- Cell 6 at j = 380: u = 99 + 380*128 = 48739, B = 28073746, arrivals 90/128. -/
theorem cell6_arrivals :
    iter 90 28073746 = 1 ∧ iter 128 252663713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28073746 ↔ P 252663713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 28073746 = iter 127 252663713 := by
  decide +kernel
/-- Cell 7 at j = 380: u = 35 + 380*256 = 97315, B = 56053522, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 56053522 = 1 ∧ iter 148 504481697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56053522 ↔ P 504481697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5611682. -/
theorem cell7_meet : iter 16 56053522 = iter 16 504481697 := by
  decide +kernel
/-- Cell 8 at j = 380: u = 419 + 380*512 = 194979, B = 112307986, arrivals 65/95. -/
theorem cell8_arrivals :
    iter 65 112307986 = 1 ∧ iter 95 1010771873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112307986 ↔ P 1010771873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 94, value 2. -/
theorem cell8_meet : iter 94 112307986 = iter 94 1010771873 := by
  decide +kernel
/-- Cell 9 at j = 380: u = 675 + 380*1024 = 389795, B = 224522002, arrivals 123/107. -/
theorem cell9_arrivals :
    iter 123 224522002 = 1 ∧ iter 107 2020698017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224522002 ↔ P 2020698017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 122, value 2. -/
theorem cell9_meet : iter 122 224522002 = iter 122 2020698017 := by
  decide +kernel
/-- Cell 10 at j = 380: u = 163 + 380*2048 = 778403, B = 448360210, arrivals 151/189. -/
theorem cell10_arrivals :
    iter 151 448360210 = 1 ∧ iter 189 4035241889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448360210 ↔ P 4035241889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 448360210 = iter 188 4035241889 := by
  decide +kernel
/-- Cell 11 at j = 380: u = 1187 + 380*4096 = 1557667, B = 897216274, arrivals 217/217. -/
theorem cell11_arrivals :
    iter 217 897216274 = 1 ∧ iter 217 8074946465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897216274 ↔ P 8074946465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 10657703. -/
theorem cell11_meet : iter 27 897216274 = iter 27 8074946465 := by
  decide +kernel
/-- Cell 12 at j = 380: u = 7331 + 380*8192 = 3120291, B = 1797287698, arrivals 126/142. -/
theorem cell12_arrivals :
    iter 126 1797287698 = 1 ∧ iter 142 16175589281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1797287698 ↔ P 16175589281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 1797287698 = iter 141 16175589281 := by
  decide +kernel
/-- Cell 13 at j = 380: u = 3235 + 380*16384 = 6229155, B = 3587993362, arrivals 135/181. -/
theorem cell13_arrivals :
    iter 135 3587993362 = 1 ∧ iter 181 32291940257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3587993362 ↔ P 32291940257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 3587993362 = iter 180 32291940257 := by
  decide +kernel
/-- Cell 14 at j = 380: u = 11427 + 380*32768 = 12463267, B = 7178841874, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 7178841874 = 1 ∧ iter 128 64609576865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7178841874 ↔ P 64609576865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 23983544. -/
theorem cell14_meet : iter 32 7178841874 = iter 32 64609576865 := by
  decide +kernel
/-- Cell 16 at j = 380: u = 27811 + 380*131072 = 49835171, B = 28705058578, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 28705058578 = 1 ∧ iter 214 258345527201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28705058578 ↔ P 258345527201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 323661602. -/
theorem cell16_meet : iter 35 28705058578 = iter 35 258345527201 := by
  decide +kernel
/-- Cell 17 at j = 380: u = 224419 + 380*262144 = 99839139, B = 57507344146, arrivals 131/215. -/
theorem cell17_arrivals :
    iter 131 57507344146 = 1 ∧ iter 215 517566097313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57507344146 ↔ P 517566097313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 57507344146 = iter 214 517566097313 := by
  decide +kernel
/-- Cell 18 at j = 380: u = 93347 + 380*524288 = 199322787, B = 114809925394, arrivals 205/205. -/
theorem cell18_arrivals :
    iter 205 114809925394 = 1 ∧ iter 205 1033289328545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114809925394 ↔ P 1033289328545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 4266641. -/
theorem cell18_meet : iter 48 114809925394 = iter 48 1033289328545 := by
  decide +kernel
/-- Cell 28 at j = 380: u = 409824419 + 380*452984832 = 172544060579, B = 99385378893586, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 99385378893586 = 1 ∧ iter 237 894468410042273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99385378893586 ↔ P 894468410042273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 26264341676. -/
theorem cell28_meet : iter 42 99385378893586 = iter 42 894468410042273 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 380: [3, 4]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3508498 ≠ iter k 31576481 ∧
    iter k 7015186 ≠ iter k 63136673 :=
  ⟨cell3_never_meet k, cell4_never_meet k⟩

end GuardedOutstandingJ380
