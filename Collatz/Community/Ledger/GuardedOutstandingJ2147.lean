set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2147.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2147, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2147 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2147.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2147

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










/-- Cell 0 at j = 2147: u = 0 + 2147*2 = 4294, B = 2473426, arrivals 134/153. -/
theorem cell0_arrivals :
    iter 134 2473426 = 1 ∧ iter 153 22260833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2473426 ↔ P 22260833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2473426 ≠ iter k 22260833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2147: u = 1 + 2147*4 = 8589, B = 4947346, arrivals 135/154. -/
theorem cell1_arrivals :
    iter 135 4947346 = 1 ∧ iter 154 44526113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4947346 ↔ P 44526113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4947346 ≠ iter k 44526113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2147: u = 7 + 2147*8 = 17183, B = 9897490, arrivals 125/155. -/
theorem cell2_arrivals :
    iter 125 9897490 = 1 ∧ iter 155 89077409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9897490 ↔ P 89077409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 9897490 = iter 154 89077409 := by
  decide +kernel
/-- Cell 3 at j = 2147: u = 11 + 2147*16 = 34363, B = 19793170, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 19793170 = 1 ∧ iter 129 178138529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19793170 ↔ P 178138529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 53684. -/
theorem cell3_meet : iter 64 19793170 = iter 64 178138529 := by
  decide +kernel
/-- Cell 4 at j = 2147: u = 19 + 2147*32 = 68723, B = 39584530, arrivals 127/100. -/
theorem cell4_arrivals :
    iter 127 39584530 = 1 ∧ iter 100 356260769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39584530 ↔ P 356260769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39584530 ≠ iter k 356260769 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2147: u = 3 + 2147*64 = 137411, B = 79148818, arrivals 147/101. -/
theorem cell5_arrivals :
    iter 147 79148818 = 1 ∧ iter 101 712339361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79148818 ↔ P 712339361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 79148818 = iter 146 712339361 := by
  decide +kernel
/-- Cell 6 at j = 2147: u = 99 + 2147*128 = 274915, B = 158351122, arrivals 102/83. -/
theorem cell6_arrivals :
    iter 102 158351122 = 1 ∧ iter 83 1425160097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158351122 ↔ P 1425160097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 158351122 ≠ iter k 1425160097 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2147: u = 35 + 2147*256 = 549667, B = 316608274, arrivals 328/141. -/
theorem cell7_arrivals :
    iter 328 316608274 = 1 ∧ iter 141 2849474465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316608274 ↔ P 2849474465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 316608274 ≠ iter k 2849474465 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2147: u = 419 + 2147*512 = 1099683, B = 633417490, arrivals 161/150. -/
theorem cell8_arrivals :
    iter 161 633417490 = 1 ∧ iter 150 5700757409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633417490 ↔ P 5700757409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 633417490 ≠ iter k 5700757409 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2147: u = 675 + 2147*1024 = 2199203, B = 1266741010, arrivals 105/208. -/
theorem cell9_arrivals :
    iter 105 1266741010 = 1 ∧ iter 208 11400669089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1266741010 ↔ P 11400669089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1266741010 ≠ iter k 11400669089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2147: u = 163 + 2147*2048 = 4397219, B = 2532798226, arrivals 163/152. -/
theorem cell10_arrivals :
    iter 163 2532798226 = 1 ∧ iter 152 22795184033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2532798226 ↔ P 22795184033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2532798226 ≠ iter k 22795184033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2147: u = 1187 + 2147*4096 = 8795299, B = 5066092306, arrivals 229/164. -/
theorem cell11_arrivals :
    iter 229 5066092306 = 1 ∧ iter 164 45594830753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5066092306 ↔ P 45594830753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5066092306 ≠ iter k 45594830753 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2147: u = 7331 + 2147*8192 = 17595555, B = 10135039762, arrivals 108/146. -/
theorem cell12_arrivals :
    iter 108 10135039762 = 1 ∧ iter 146 91215357857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10135039762 ↔ P 91215357857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 10135039762 = iter 145 91215357857 := by
  decide +kernel
/-- Cell 13 at j = 2147: u = 3235 + 2147*16384 = 35179683, B = 20263497490, arrivals 109/231. -/
theorem cell13_arrivals :
    iter 109 20263497490 = 1 ∧ iter 231 182371477409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20263497490 ↔ P 182371477409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 230, value 2. -/
theorem cell13_meet : iter 230 20263497490 = iter 230 182371477409 := by
  decide +kernel
/-- Cell 14 at j = 2147: u = 11427 + 2147*32768 = 70364323, B = 40529850130, arrivals 129/129. -/
theorem cell14_arrivals :
    iter 129 40529850130 = 1 ∧ iter 129 364768651169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40529850130 ↔ P 364768651169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 52, value 22875356. -/
theorem cell14_meet : iter 52 40529850130 = iter 52 364768651169 := by
  decide +kernel
/-- Cell 16 at j = 2147: u = 27811 + 2147*131072 = 281439395, B = 162109091602, arrivals 226/226. -/
theorem cell16_arrivals :
    iter 226 162109091602 = 1 ∧ iter 226 1458981824417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162109091602 ↔ P 1458981824417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 481408562. -/
theorem cell16_meet : iter 29 162109091602 = iter 29 1458981824417 := by
  decide +kernel
/-- Cell 17 at j = 2147: u = 224419 + 2147*262144 = 563047587, B = 324315410194, arrivals 170/159. -/
theorem cell17_arrivals :
    iter 170 324315410194 = 1 ∧ iter 159 2918838691745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324315410194 ↔ P 2918838691745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 324315410194 ≠ iter k 2918838691745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2147: u = 93347 + 2147*524288 = 1125739683, B = 648426057490, arrivals 160/160. -/
theorem cell18_arrivals :
    iter 160 648426057490 = 1 ∧ iter 160 5835834517409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648426057490 ↔ P 5835834517409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 105, value 3827. -/
theorem cell18_meet : iter 105 648426057490 = iter 105 5835834517409 := by
  decide +kernel
/-- Cell 28 at j = 2147: u = 409824419 + 2147*452984832 = 972968258723, B = 560429717024530, arrivals 279/157. -/
theorem cell28_arrivals :
    iter 279 560429717024530 = 1 ∧ iter 157 5043867453220769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560429717024530 ↔ P 5043867453220769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 278, value 2. -/
theorem cell28_meet : iter 278 560429717024530 = iter 278 5043867453220769 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2147: [0, 1, 4, 6, 7, 8, 9, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2473426 ≠ iter k 22260833 ∧
    iter k 4947346 ≠ iter k 44526113 ∧
    iter k 39584530 ≠ iter k 356260769 ∧
    iter k 158351122 ≠ iter k 1425160097 ∧
    iter k 316608274 ≠ iter k 2849474465 ∧
    iter k 633417490 ≠ iter k 5700757409 ∧
    iter k 1266741010 ≠ iter k 11400669089 ∧
    iter k 2532798226 ≠ iter k 22795184033 ∧
    iter k 5066092306 ≠ iter k 45594830753 ∧
    iter k 324315410194 ≠ iter k 2918838691745 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2147
