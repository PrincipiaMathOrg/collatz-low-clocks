set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3545.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3545, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3545 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3545.  For the 0 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3545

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










/-- Cell 0 at j = 3545: u = 0 + 3545*2 = 7090, B = 4083922, arrivals 73/111. -/
theorem cell0_arrivals :
    iter 73 4083922 = 1 ∧ iter 111 36755297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4083922 ↔ P 36755297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 4083922 = iter 110 36755297 := by
  decide +kernel
/-- Cell 1 at j = 3545: u = 1 + 3545*4 = 14181, B = 8168338, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 8168338 = 1 ∧ iter 112 73515041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8168338 ↔ P 73515041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 209. -/
theorem cell1_meet : iter 85 8168338 = iter 85 73515041 := by
  decide +kernel
/-- Cell 2 at j = 3545: u = 7 + 3545*8 = 28367, B = 16339474, arrivals 113/159. -/
theorem cell2_arrivals :
    iter 113 16339474 = 1 ∧ iter 159 147055265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16339474 ↔ P 147055265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 16339474 = iter 158 147055265 := by
  decide +kernel
/-- Cell 3 at j = 3545: u = 11 + 3545*16 = 56731, B = 32677138, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 32677138 = 1 ∧ iter 87 294094241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32677138 ↔ P 294094241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 15720470. -/
theorem cell3_meet : iter 28 32677138 = iter 28 294094241 := by
  decide +kernel
/-- Cell 4 at j = 3545: u = 19 + 3545*32 = 113459, B = 65352466, arrivals 172/172. -/
theorem cell4_arrivals :
    iter 172 65352466 = 1 ∧ iter 172 588172193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65352466 ↔ P 588172193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 44765255. -/
theorem cell4_meet : iter 37 65352466 = iter 37 588172193 := by
  decide +kernel
/-- Cell 5 at j = 3545: u = 3 + 3545*64 = 226883, B = 130684690, arrivals 238/238. -/
theorem cell5_arrivals :
    iter 238 130684690 = 1 ∧ iter 238 1176162209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130684690 ↔ P 1176162209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 67, value 1196255. -/
theorem cell5_meet : iter 67 130684690 = iter 67 1176162209 := by
  decide +kernel
/-- Cell 6 at j = 3545: u = 99 + 3545*128 = 453859, B = 261422866, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 261422866 = 1 ∧ iter 155 2352805793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261422866 ↔ P 2352805793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 13974059. -/
theorem cell6_meet : iter 28 261422866 = iter 28 2352805793 := by
  decide +kernel
/-- Cell 7 at j = 3545: u = 35 + 3545*256 = 907555, B = 522751762, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 522751762 = 1 ∧ iter 118 4704765857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522751762 ↔ P 4704765857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 78501305. -/
theorem cell7_meet : iter 17 522751762 = iter 17 4704765857 := by
  decide +kernel
/-- Cell 8 at j = 3545: u = 419 + 3545*512 = 1815459, B = 1045704466, arrivals 176/130. -/
theorem cell8_arrivals :
    iter 176 1045704466 = 1 ∧ iter 130 9411340193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045704466 ↔ P 9411340193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 1045704466 = iter 175 9411340193 := by
  decide +kernel
/-- Cell 9 at j = 3545: u = 675 + 3545*1024 = 3630755, B = 2091314962, arrivals 139/131. -/
theorem cell9_arrivals :
    iter 139 2091314962 = 1 ∧ iter 131 18821834657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2091314962 ↔ P 18821834657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 2091314962 = iter 138 18821834657 := by
  decide +kernel
/-- Cell 10 at j = 3545: u = 163 + 3545*2048 = 7260323, B = 4181946130, arrivals 121/243. -/
theorem cell10_arrivals :
    iter 121 4181946130 = 1 ∧ iter 243 37637515169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4181946130 ↔ P 37637515169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 242, value 2. -/
theorem cell10_meet : iter 242 4181946130 = iter 242 37637515169 := by
  decide +kernel
/-- Cell 11 at j = 3545: u = 1187 + 3545*4096 = 14521507, B = 8364388114, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8364388114 = 1 ∧ iter 122 75279493025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8364388114 ↔ P 75279493025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 94311992. -/
theorem cell11_meet : iter 35 8364388114 = iter 35 75279493025 := by
  decide +kernel
/-- Cell 12 at j = 3545: u = 7331 + 3545*8192 = 29047971, B = 16731631378, arrivals 123/245. -/
theorem cell12_arrivals :
    iter 123 16731631378 = 1 ∧ iter 245 150584682401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16731631378 ↔ P 150584682401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 16731631378 = iter 244 150584682401 := by
  decide +kernel
/-- Cell 13 at j = 3545: u = 3235 + 3545*16384 = 58084515, B = 33456680722, arrivals 162/108. -/
theorem cell13_arrivals :
    iter 162 33456680722 = 1 ∧ iter 108 301110126497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33456680722 ↔ P 301110126497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 33456680722 = iter 161 301110126497 := by
  decide +kernel
/-- Cell 14 at j = 3545: u = 11427 + 3545*32768 = 116173987, B = 66916216594, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 66916216594 = 1 ∧ iter 144 602245949345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66916216594 ↔ P 602245949345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 6380552. -/
theorem cell14_meet : iter 72 66916216594 = iter 72 602245949345 := by
  decide +kernel
/-- Cell 16 at j = 3545: u = 27811 + 3545*131072 = 464678051, B = 267654557458, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 267654557458 = 1 ∧ iter 127 2408891017121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267654557458 ↔ P 2408891017121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 3315584. -/
theorem cell16_meet : iter 48 267654557458 = iter 48 2408891017121 := by
  decide +kernel
/-- Cell 17 at j = 3545: u = 224419 + 3545*262144 = 929524899, B = 535406341906, arrivals 128/204. -/
theorem cell17_arrivals :
    iter 128 535406341906 = 1 ∧ iter 204 4818657077153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535406341906 ↔ P 4818657077153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 535406341906 = iter 203 4818657077153 := by
  decide +kernel
/-- Cell 18 at j = 3545: u = 93347 + 3545*524288 = 1858694307, B = 1070607920914, arrivals 232/232. -/
theorem cell18_arrivals :
    iter 232 1070607920914 = 1 ∧ iter 232 9635471288225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070607920914 ↔ P 9635471288225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 106097645. -/
theorem cell18_meet : iter 45 1070607920914 = iter 45 9635471288225 := by
  decide +kernel
/-- Cell 28 at j = 3545: u = 409824419 + 3545*452984832 = 1606241053859, B = 925194847022866, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 925194847022866 = 1 ∧ iter 256 8326753623205793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925194847022866 ↔ P 8326753623205793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 193184457266. -/
theorem cell28_meet : iter 36 925194847022866 = iter 36 8326753623205793 := by
  decide +kernel
/-- The 0 opposite-parity cells at j = 3545: []. -/
theorem never_meet_cells (k : Nat) : True := trivial

end GuardedOutstandingJ3545
