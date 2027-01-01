set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1101.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1101, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1101 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1101.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1101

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










/-- Cell 0 at j = 1101: u = 0 + 1101*2 = 2202, B = 1268434, arrivals 87/141. -/
theorem cell0_arrivals :
    iter 87 1268434 = 1 ∧ iter 141 11415905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1268434 ↔ P 11415905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 1268434 = iter 140 11415905 := by
  decide +kernel
/-- Cell 1 at j = 1101: u = 1 + 1101*4 = 4405, B = 2537362, arrivals 88/134. -/
theorem cell1_arrivals :
    iter 88 2537362 = 1 ∧ iter 134 22836257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2537362 ↔ P 22836257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 2537362 = iter 133 22836257 := by
  decide +kernel
/-- Cell 2 at j = 1101: u = 7 + 1101*8 = 8815, B = 5077522, arrivals 59/105. -/
theorem cell2_arrivals :
    iter 59 5077522 = 1 ∧ iter 105 45697697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5077522 ↔ P 45697697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 5077522 = iter 104 45697697 := by
  decide +kernel
/-- Cell 3 at j = 1101: u = 11 + 1101*16 = 17627, B = 10153234, arrivals 128/74. -/
theorem cell3_arrivals :
    iter 128 10153234 = 1 ∧ iter 74 91379105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10153234 ↔ P 91379105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 10153234 = iter 127 91379105 := by
  decide +kernel
/-- Cell 4 at j = 1101: u = 19 + 1101*32 = 35251, B = 20304658, arrivals 118/145. -/
theorem cell4_arrivals :
    iter 118 20304658 = 1 ∧ iter 145 182741921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20304658 ↔ P 182741921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20304658 ≠ iter k 182741921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1101: u = 3 + 1101*64 = 70467, B = 40589074, arrivals 173/108. -/
theorem cell5_arrivals :
    iter 173 40589074 = 1 ∧ iter 108 365301665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40589074 ↔ P 365301665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 40589074 ≠ iter k 365301665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1101: u = 99 + 1101*128 = 141027, B = 81231634, arrivals 204/166. -/
theorem cell6_arrivals :
    iter 204 81231634 = 1 ∧ iter 166 731084705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81231634 ↔ P 731084705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 81231634 = iter 203 731084705 := by
  decide +kernel
/-- Cell 7 at j = 1101: u = 35 + 1101*256 = 281891, B = 162369298, arrivals 205/110. -/
theorem cell7_arrivals :
    iter 205 162369298 = 1 ∧ iter 110 1461323681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162369298 ↔ P 1461323681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 162369298 ≠ iter k 1461323681 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1101: u = 419 + 1101*512 = 564131, B = 324939538, arrivals 111/195. -/
theorem cell8_arrivals :
    iter 111 324939538 = 1 ∧ iter 195 2924455841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324939538 ↔ P 2924455841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 194, value 2. -/
theorem cell8_meet : iter 194 324939538 = iter 194 2924455841 := by
  decide +kernel
/-- Cell 9 at j = 1101: u = 675 + 1101*1024 = 1128099, B = 649785106, arrivals 96/115. -/
theorem cell9_arrivals :
    iter 96 649785106 = 1 ∧ iter 115 5848065953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649785106 ↔ P 5848065953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 649785106 ≠ iter k 5848065953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1101: u = 163 + 1101*2048 = 2255011, B = 1298886418, arrivals 151/254. -/
theorem cell10_arrivals :
    iter 151 1298886418 = 1 ∧ iter 254 11689977761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1298886418 ↔ P 11689977761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1298886418 ≠ iter k 11689977761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1101: u = 1187 + 1101*4096 = 4510883, B = 2598268690, arrivals 82/179. -/
theorem cell11_arrivals :
    iter 82 2598268690 = 1 ∧ iter 179 23384418209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2598268690 ↔ P 23384418209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2598268690 ≠ iter k 23384418209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1101: u = 7331 + 1101*8192 = 9026723, B = 5199392530, arrivals 107/191. -/
theorem cell12_arrivals :
    iter 107 5199392530 = 1 ∧ iter 191 46794532769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5199392530 ↔ P 46794532769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 5199392530 = iter 190 46794532769 := by
  decide +kernel
/-- Cell 13 at j = 1101: u = 3235 + 1101*16384 = 18042019, B = 10392203026, arrivals 173/257. -/
theorem cell13_arrivals :
    iter 173 10392203026 = 1 ∧ iter 257 93529827233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10392203026 ↔ P 93529827233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 256, value 2. -/
theorem cell13_meet : iter 256 10392203026 = iter 256 93529827233 := by
  decide +kernel
/-- Cell 14 at j = 1101: u = 11427 + 1101*32768 = 36088995, B = 20787261202, arrivals 155/239. -/
theorem cell14_arrivals :
    iter 155 20787261202 = 1 ∧ iter 239 187085350817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20787261202 ↔ P 187085350817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 238, value 2. -/
theorem cell14_meet : iter 238 20787261202 = iter 238 187085350817 := by
  decide +kernel
/-- Cell 16 at j = 1101: u = 27811 + 1101*131072 = 144338083, B = 83138735890, arrivals 184/176. -/
theorem cell16_arrivals :
    iter 184 83138735890 = 1 ∧ iter 176 748248623009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83138735890 ↔ P 748248623009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 83138735890 = iter 183 748248623009 := by
  decide +kernel
/-- Cell 17 at j = 1101: u = 224419 + 1101*262144 = 288844963, B = 166374698770, arrivals 112/188. -/
theorem cell17_arrivals :
    iter 112 166374698770 = 1 ∧ iter 188 1497372288929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166374698770 ↔ P 1497372288929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 166374698770 = iter 187 1497372288929 := by
  decide +kernel
/-- Cell 18 at j = 1101: u = 93347 + 1101*524288 = 577334435, B = 332544634642, arrivals 159/189. -/
theorem cell18_arrivals :
    iter 159 332544634642 = 1 ∧ iter 189 2992901711777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332544634642 ↔ P 2992901711777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 332544634642 = iter 188 2992901711777 := by
  decide +kernel
/-- Cell 28 at j = 1101: u = 409824419 + 1101*452984832 = 499146124451, B = 287508167683858, arrivals 164/248. -/
theorem cell28_arrivals :
    iter 164 287508167683858 = 1 ∧ iter 248 2587573509154721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287508167683858 ↔ P 2587573509154721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 287508167683858 = iter 247 2587573509154721 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1101: [4, 5, 7, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20304658 ≠ iter k 182741921 ∧
    iter k 40589074 ≠ iter k 365301665 ∧
    iter k 162369298 ≠ iter k 1461323681 ∧
    iter k 649785106 ≠ iter k 5848065953 ∧
    iter k 1298886418 ≠ iter k 11689977761 ∧
    iter k 2598268690 ≠ iter k 23384418209 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ1101
