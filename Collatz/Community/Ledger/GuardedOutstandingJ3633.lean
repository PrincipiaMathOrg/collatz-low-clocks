set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3633.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3633, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3633 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3633.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3633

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










/-- Cell 0 at j = 3633: u = 0 + 3633*2 = 7266, B = 4185298, arrivals 103/195. -/
theorem cell0_arrivals :
    iter 103 4185298 = 1 ∧ iter 195 37667681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4185298 ↔ P 37667681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 4185298 = iter 194 37667681 := by
  decide +kernel
/-- Cell 1 at j = 3633: u = 1 + 3633*4 = 14533, B = 8371090, arrivals 96/131. -/
theorem cell1_arrivals :
    iter 96 8371090 = 1 ∧ iter 131 75339809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8371090 ↔ P 75339809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8371090 ≠ iter k 75339809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3633: u = 7 + 3633*8 = 29071, B = 16744978, arrivals 94/151. -/
theorem cell2_arrivals :
    iter 94 16744978 = 1 ∧ iter 151 150704801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16744978 ↔ P 150704801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16744978 ≠ iter k 150704801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3633: u = 11 + 3633*16 = 58139, B = 33488146, arrivals 152/171. -/
theorem cell3_arrivals :
    iter 152 33488146 = 1 ∧ iter 171 301393313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33488146 ↔ P 301393313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33488146 ≠ iter k 301393313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3633: u = 19 + 3633*32 = 116275, B = 66974482, arrivals 172/77. -/
theorem cell4_arrivals :
    iter 172 66974482 = 1 ∧ iter 77 602770337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66974482 ↔ P 602770337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66974482 ≠ iter k 602770337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3633: u = 3 + 3633*64 = 232515, B = 133928722, arrivals 78/200. -/
theorem cell5_arrivals :
    iter 78 133928722 = 1 ∧ iter 200 1205358497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133928722 ↔ P 1205358497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 133928722 = iter 199 1205358497 := by
  decide +kernel
/-- Cell 6 at j = 3633: u = 99 + 3633*128 = 465123, B = 267910930, arrivals 239/155. -/
theorem cell6_arrivals :
    iter 239 267910930 = 1 ∧ iter 155 2411198369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267910930 ↔ P 2411198369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 238, value 2. -/
theorem cell6_meet : iter 238 267910930 = iter 238 2411198369 := by
  decide +kernel
/-- Cell 7 at j = 3633: u = 35 + 3633*256 = 930083, B = 535727890, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 535727890 = 1 ∧ iter 80 4821551009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535727890 ↔ P 4821551009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 80449922. -/
theorem cell7_meet : iter 17 535727890 = iter 17 4821551009 := by
  decide +kernel
/-- Cell 8 at j = 3633: u = 419 + 3633*512 = 1860515, B = 1071656722, arrivals 81/81. -/
theorem cell8_arrivals :
    iter 81 1071656722 = 1 ∧ iter 81 9644910497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071656722 ↔ P 9644910497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 90523136. -/
theorem cell8_meet : iter 21 1071656722 = iter 21 9644910497 := by
  decide +kernel
/-- Cell 9 at j = 3633: u = 675 + 3633*1024 = 3720867, B = 2143219474, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 2143219474 = 1 ∧ iter 104 19288975265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2143219474 ↔ P 19288975265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 90519167. -/
theorem cell9_meet : iter 22 2143219474 = iter 22 19288975265 := by
  decide +kernel
/-- Cell 10 at j = 3633: u = 163 + 3633*2048 = 7440547, B = 4285755154, arrivals 102/140. -/
theorem cell10_arrivals :
    iter 102 4285755154 = 1 ∧ iter 140 38571796385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4285755154 ↔ P 38571796385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4285755154 = iter 139 38571796385 := by
  decide +kernel
/-- Cell 11 at j = 3633: u = 1187 + 3633*4096 = 14881955, B = 8572006162, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 8572006162 = 1 ∧ iter 160 77148055457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8572006162 ↔ P 77148055457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 96652973. -/
theorem cell11_meet : iter 35 8572006162 = iter 35 77148055457 := by
  decide +kernel
/-- Cell 12 at j = 3633: u = 7331 + 3633*8192 = 29768867, B = 17146867474, arrivals 104/142. -/
theorem cell12_arrivals :
    iter 104 17146867474 = 1 ∧ iter 142 154321807265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17146867474 ↔ P 154321807265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 17146867474 = iter 141 154321807265 := by
  decide +kernel
/-- Cell 13 at j = 3633: u = 3235 + 3633*16384 = 59526307, B = 34287152914, arrivals 105/119. -/
theorem cell13_arrivals :
    iter 105 34287152914 = 1 ∧ iter 119 308584376225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34287152914 ↔ P 308584376225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 118, value 2. -/
theorem cell13_meet : iter 118 34287152914 = iter 118 308584376225 := by
  decide +kernel
/-- Cell 14 at j = 3633: u = 11427 + 3633*32768 = 119057571, B = 68577160978, arrivals 109/285. -/
theorem cell14_arrivals :
    iter 109 68577160978 = 1 ∧ iter 285 617194448801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68577160978 ↔ P 617194448801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 284, value 2. -/
theorem cell14_meet : iter 284 68577160978 = iter 284 617194448801 := by
  decide +kernel
/-- Cell 16 at j = 3633: u = 27811 + 3633*131072 = 476212387, B = 274298334994, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 274298334994 = 1 ∧ iter 184 2468685014945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274298334994 ↔ P 2468685014945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 110, value 4097. -/
theorem cell16_meet : iter 110 274298334994 = iter 110 2468685014945 := by
  decide +kernel
/-- Cell 17 at j = 3633: u = 224419 + 3633*262144 = 952593571, B = 548693896978, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 548693896978 = 1 ∧ iter 139 4938245072801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548693896978 ↔ P 4938245072801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 116, value 1154. -/
theorem cell17_meet : iter 116 548693896978 = iter 116 4938245072801 := by
  decide +kernel
/-- Cell 18 at j = 3633: u = 93347 + 3633*524288 = 1904831651, B = 1097183031058, arrivals 113/259. -/
theorem cell18_arrivals :
    iter 113 1097183031058 = 1 ∧ iter 259 9874647279521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097183031058 ↔ P 9874647279521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 1097183031058 = iter 258 9874647279521 := by
  decide +kernel
/-- Cell 28 at j = 3633: u = 409824419 + 3633*452984832 = 1646103719075, B = 948155742187282, arrivals 359/359. -/
theorem cell28_arrivals :
    iter 359 948155742187282 = 1 ∧ iter 359 8533401679685537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948155742187282 ↔ P 8533401679685537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 222726134045. -/
theorem cell28_meet : iter 39 948155742187282 = iter 39 8533401679685537 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3633: [1, 2, 3, 4]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8371090 ≠ iter k 75339809 ∧
    iter k 16744978 ≠ iter k 150704801 ∧
    iter k 33488146 ≠ iter k 301393313 ∧
    iter k 66974482 ≠ iter k 602770337 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k⟩

end GuardedOutstandingJ3633
