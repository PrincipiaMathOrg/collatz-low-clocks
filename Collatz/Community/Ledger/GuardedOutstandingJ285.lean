set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 285.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 285, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 285 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 285.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ285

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










/-- Cell 0 at j = 285: u = 0 + 285*2 = 570, B = 328402, arrivals 139/139. -/
theorem cell0_arrivals :
    iter 139 328402 = 1 ∧ iter 139 2955617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328402 ↔ P 2955617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 2225. -/
theorem cell0_meet : iter 50 328402 = iter 50 2955617 := by
  decide +kernel
/-- Cell 1 at j = 285: u = 1 + 285*4 = 1141, B = 657298, arrivals 121/186. -/
theorem cell1_arrivals :
    iter 121 657298 = 1 ∧ iter 186 5915681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657298 ↔ P 5915681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 657298 ≠ iter k 5915681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 285: u = 7 + 285*8 = 2287, B = 1317394, arrivals 122/130. -/
theorem cell2_arrivals :
    iter 122 1317394 = 1 ∧ iter 130 11856545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1317394 ↔ P 11856545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 1317394 = iter 129 11856545 := by
  decide +kernel
/-- Cell 3 at j = 285: u = 11 + 285*16 = 4571, B = 2632978, arrivals 188/188. -/
theorem cell3_arrivals :
    iter 188 2632978 = 1 ∧ iter 188 23696801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2632978 ↔ P 23696801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 140744. -/
theorem cell3_meet : iter 28 2632978 = iter 28 23696801 := by
  decide +kernel
/-- Cell 4 at j = 285: u = 19 + 285*32 = 9139, B = 5264146, arrivals 86/116. -/
theorem cell4_arrivals :
    iter 86 5264146 = 1 ∧ iter 116 47377313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5264146 ↔ P 47377313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 5264146 = iter 115 47377313 := by
  decide +kernel
/-- Cell 5 at j = 285: u = 3 + 285*64 = 18243, B = 10508050, arrivals 201/133. -/
theorem cell5_arrivals :
    iter 201 10508050 = 1 ∧ iter 133 94572449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10508050 ↔ P 94572449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 200, value 2. -/
theorem cell5_meet : iter 200 10508050 = iter 200 94572449 := by
  decide +kernel
/-- Cell 6 at j = 285: u = 99 + 285*128 = 36579, B = 21069586, arrivals 256/191. -/
theorem cell6_arrivals :
    iter 256 21069586 = 1 ∧ iter 191 189626273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21069586 ↔ P 189626273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 21069586 ≠ iter k 189626273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 285: u = 35 + 285*256 = 72995, B = 42045202, arrivals 165/127. -/
theorem cell7_arrivals :
    iter 165 42045202 = 1 ∧ iter 127 378406817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42045202 ↔ P 378406817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 42045202 = iter 164 378406817 := by
  decide +kernel
/-- Cell 8 at j = 285: u = 419 + 285*512 = 146339, B = 84291346, arrivals 104/128. -/
theorem cell8_arrivals :
    iter 104 84291346 = 1 ∧ iter 128 758622113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84291346 ↔ P 758622113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 127, value 2. -/
theorem cell8_meet : iter 127 84291346 = iter 127 758622113 := by
  decide +kernel
/-- Cell 9 at j = 285: u = 675 + 285*1024 = 292515, B = 168488722, arrivals 121/194. -/
theorem cell9_arrivals :
    iter 121 168488722 = 1 ∧ iter 194 1516398497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168488722 ↔ P 1516398497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 168488722 ≠ iter k 1516398497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 285: u = 163 + 285*2048 = 583843, B = 336293650, arrivals 130/84. -/
theorem cell10_arrivals :
    iter 130 336293650 = 1 ∧ iter 84 3026642849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336293650 ↔ P 3026642849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 336293650 = iter 129 3026642849 := by
  decide +kernel
/-- Cell 11 at j = 285: u = 1187 + 285*4096 = 1168547, B = 673083154, arrivals 123/93. -/
theorem cell11_arrivals :
    iter 123 673083154 = 1 ∧ iter 93 6057748385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673083154 ↔ P 6057748385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 2. -/
theorem cell11_meet : iter 122 673083154 = iter 122 6057748385 := by
  decide +kernel
/-- Cell 12 at j = 285: u = 7331 + 285*8192 = 2342051, B = 1349021458, arrivals 300/197. -/
theorem cell12_arrivals :
    iter 300 1349021458 = 1 ∧ iter 197 12141193121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1349021458 ↔ P 12141193121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1349021458 ≠ iter k 12141193121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 285: u = 3235 + 285*16384 = 4672675, B = 2691460882, arrivals 109/109. -/
theorem cell13_arrivals :
    iter 109 2691460882 = 1 ∧ iter 109 24223147937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2691460882 ↔ P 24223147937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 6401396. -/
theorem cell13_meet : iter 42 2691460882 = iter 42 24223147937 := by
  decide +kernel
/-- Cell 14 at j = 285: u = 11427 + 285*32768 = 9350307, B = 5385776914, arrivals 126/110. -/
theorem cell14_arrivals :
    iter 126 5385776914 = 1 ∧ iter 110 48471992225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5385776914 ↔ P 48471992225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 2. -/
theorem cell14_meet : iter 125 5385776914 = iter 125 48471992225 := by
  decide +kernel
/-- Cell 16 at j = 285: u = 27811 + 285*131072 = 37383331, B = 21532798738, arrivals 155/147. -/
theorem cell16_arrivals :
    iter 155 21532798738 = 1 ∧ iter 147 193795188641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21532798738 ↔ P 193795188641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 21532798738 = iter 154 193795188641 := by
  decide +kernel
/-- Cell 17 at j = 285: u = 224419 + 285*262144 = 74935459, B = 43162824466, arrivals 137/202. -/
theorem cell17_arrivals :
    iter 137 43162824466 = 1 ∧ iter 202 388465420193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43162824466 ↔ P 388465420193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 43162824466 ≠ iter k 388465420193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 285: u = 93347 + 285*524288 = 149515427, B = 86120886034, arrivals 157/287. -/
theorem cell18_arrivals :
    iter 157 86120886034 = 1 ∧ iter 287 775087974305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86120886034 ↔ P 775087974305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 286, value 2. -/
theorem cell18_meet : iter 286 86120886034 = iter 286 775087974305 := by
  decide +kernel
/-- Cell 28 at j = 285: u = 409824419 + 285*452984832 = 129510501539, B = 74598048886546, arrivals 216/151. -/
theorem cell28_arrivals :
    iter 216 74598048886546 = 1 ∧ iter 151 671382439978913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74598048886546 ↔ P 671382439978913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 74598048886546 ≠ iter k 671382439978913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 285: [1, 6, 9, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 657298 ≠ iter k 5915681 ∧
    iter k 21069586 ≠ iter k 189626273 ∧
    iter k 168488722 ≠ iter k 1516398497 ∧
    iter k 1349021458 ≠ iter k 12141193121 ∧
    iter k 43162824466 ≠ iter k 388465420193 ∧
    iter k 74598048886546 ≠ iter k 671382439978913 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ285
