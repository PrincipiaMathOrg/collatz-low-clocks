set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2136.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2136, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2136 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2136.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2136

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










/-- Cell 0 at j = 2136: u = 0 + 2136*2 = 4272, B = 2460754, arrivals 88/134. -/
theorem cell0_arrivals :
    iter 88 2460754 = 1 ∧ iter 134 22146785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2460754 ↔ P 22146785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 133, value 2. -/
theorem cell0_meet : iter 133 2460754 = iter 133 22146785 := by
  decide +kernel
/-- Cell 1 at j = 2136: u = 1 + 2136*4 = 8545, B = 4922002, arrivals 246/62. -/
theorem cell1_arrivals :
    iter 246 4922002 = 1 ∧ iter 62 44298017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4922002 ↔ P 44298017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 245, value 2. -/
theorem cell1_meet : iter 245 4922002 = iter 245 44298017 := by
  decide +kernel
/-- Cell 2 at j = 2136: u = 7 + 2136*8 = 17095, B = 9846802, arrivals 109/147. -/
theorem cell2_arrivals :
    iter 109 9846802 = 1 ∧ iter 147 88621217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9846802 ↔ P 88621217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 9846802 = iter 146 88621217 := by
  decide +kernel
/-- Cell 3 at j = 2136: u = 11 + 2136*16 = 34187, B = 19691794, arrivals 156/183. -/
theorem cell3_arrivals :
    iter 156 19691794 = 1 ∧ iter 183 177226145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19691794 ↔ P 177226145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19691794 ≠ iter k 177226145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2136: u = 19 + 2136*32 = 68371, B = 39381778, arrivals 176/165. -/
theorem cell4_arrivals :
    iter 176 39381778 = 1 ∧ iter 165 354436001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39381778 ↔ P 354436001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39381778 ≠ iter k 354436001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2136: u = 3 + 2136*64 = 136707, B = 78743314, arrivals 158/158. -/
theorem cell5_arrivals :
    iter 158 78743314 = 1 ∧ iter 158 708689825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78743314 ↔ P 708689825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 126560. -/
theorem cell5_meet : iter 60 78743314 = iter 60 708689825 := by
  decide +kernel
/-- Cell 6 at j = 2136: u = 99 + 2136*128 = 273507, B = 157540114, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 157540114 = 1 ∧ iter 132 1417861025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157540114 ↔ P 1417861025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 87, value 730883. -/
theorem cell6_meet : iter 87 157540114 = iter 87 1417861025 := by
  decide +kernel
/-- Cell 7 at j = 2136: u = 35 + 2136*256 = 546851, B = 314986258, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 314986258 = 1 ∧ iter 160 2834876321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314986258 ↔ P 2834876321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31534193. -/
theorem cell7_meet : iter 16 314986258 = iter 16 2834876321 := by
  decide +kernel
/-- Cell 8 at j = 2136: u = 419 + 2136*512 = 1094051, B = 630173458, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 630173458 = 1 ∧ iter 169 5671561121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630173458 ↔ P 5671561121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 47316377. -/
theorem cell8_meet : iter 18 630173458 = iter 18 5671561121 := by
  decide +kernel
/-- Cell 9 at j = 2136: u = 675 + 2136*1024 = 2187939, B = 1260252946, arrivals 162/119. -/
theorem cell9_arrivals :
    iter 162 1260252946 = 1 ∧ iter 119 11342276513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1260252946 ↔ P 11342276513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1260252946 ≠ iter k 11342276513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2136: u = 163 + 2136*2048 = 4374691, B = 2519822098, arrivals 144/293. -/
theorem cell10_arrivals :
    iter 144 2519822098 = 1 ∧ iter 293 22678398881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2519822098 ↔ P 22678398881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2519822098 ≠ iter k 22678398881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2136: u = 1187 + 2136*4096 = 8750243, B = 5040140050, arrivals 256/256. -/
theorem cell11_arrivals :
    iter 256 5040140050 = 1 ∧ iter 256 45361260449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5040140050 ↔ P 45361260449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 2400212. -/
theorem cell11_meet : iter 57 5040140050 = iter 57 45361260449 := by
  decide +kernel
/-- Cell 12 at j = 2136: u = 7331 + 2136*8192 = 17505443, B = 10083135250, arrivals 108/122. -/
theorem cell12_arrivals :
    iter 108 10083135250 = 1 ∧ iter 122 90748217249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10083135250 ↔ P 90748217249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 121, value 2. -/
theorem cell12_meet : iter 121 10083135250 = iter 121 90748217249 := by
  decide +kernel
/-- Cell 13 at j = 2136: u = 3235 + 2136*16384 = 34999459, B = 20159688466, arrivals 185/207. -/
theorem cell13_arrivals :
    iter 185 20159688466 = 1 ∧ iter 207 181437196193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20159688466 ↔ P 181437196193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 206, value 2. -/
theorem cell13_meet : iter 206 20159688466 = iter 206 181437196193 := by
  decide +kernel
/-- Cell 14 at j = 2136: u = 11427 + 2136*32768 = 70003875, B = 40322232082, arrivals 140/167. -/
theorem cell14_arrivals :
    iter 140 40322232082 = 1 ∧ iter 167 362900088737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40322232082 ↔ P 362900088737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40322232082 ≠ iter k 362900088737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2136: u = 27811 + 2136*131072 = 279997603, B = 161278619410, arrivals 215/169. -/
theorem cell16_arrivals :
    iter 215 161278619410 = 1 ∧ iter 169 1451507574689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161278619410 ↔ P 1451507574689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 214, value 2. -/
theorem cell16_meet : iter 214 161278619410 = iter 214 1451507574689 := by
  decide +kernel
/-- Cell 17 at j = 2136: u = 224419 + 2136*262144 = 560164003, B = 322654465810, arrivals 127/127. -/
theorem cell17_arrivals :
    iter 127 322654465810 = 1 ∧ iter 127 2903890192289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322654465810 ↔ P 2903890192289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 4496510. -/
theorem cell17_meet : iter 51 322654465810 = iter 51 2903890192289 := by
  decide +kernel
/-- Cell 18 at j = 2136: u = 93347 + 2136*524288 = 1119972515, B = 645104168722, arrivals 106/190. -/
theorem cell18_arrivals :
    iter 106 645104168722 = 1 ∧ iter 190 5805937518497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645104168722 ↔ P 5805937518497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 645104168722 = iter 189 5805937518497 := by
  decide +kernel
/-- Cell 28 at j = 2136: u = 409824419 + 2136*452984832 = 967985425571, B = 557559605128978, arrivals 203/203. -/
theorem cell28_arrivals :
    iter 203 557559605128978 = 1 ∧ iter 203 5018036446160801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557559605128978 ↔ P 5018036446160801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 11. -/
theorem cell28_meet : iter 193 557559605128978 = iter 193 5018036446160801 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2136: [3, 4, 9, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19691794 ≠ iter k 177226145 ∧
    iter k 39381778 ≠ iter k 354436001 ∧
    iter k 1260252946 ≠ iter k 11342276513 ∧
    iter k 2519822098 ≠ iter k 22678398881 ∧
    iter k 40322232082 ≠ iter k 362900088737 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2136
