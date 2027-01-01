set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3420.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3420, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3420 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3420.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3420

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










/-- Cell 0 at j = 3420: u = 0 + 3420*2 = 6840, B = 3939922, arrivals 122/84. -/
theorem cell0_arrivals :
    iter 122 3939922 = 1 ∧ iter 84 35459297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3939922 ↔ P 35459297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3939922 = iter 121 35459297 := by
  decide +kernel
/-- Cell 1 at j = 3420: u = 1 + 3420*4 = 13681, B = 7880338, arrivals 123/131. -/
theorem cell1_arrivals :
    iter 123 7880338 = 1 ∧ iter 131 70923041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7880338 ↔ P 70923041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 7880338 = iter 130 70923041 := by
  decide +kernel
/-- Cell 2 at j = 3420: u = 7 + 3420*8 = 27367, B = 15763474, arrivals 124/273. -/
theorem cell2_arrivals :
    iter 124 15763474 = 1 ∧ iter 273 141871265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15763474 ↔ P 141871265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15763474 ≠ iter k 141871265 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3420: u = 11 + 3420*16 = 54731, B = 31525138, arrivals 79/182. -/
theorem cell3_arrivals :
    iter 79 31525138 = 1 ∧ iter 182 283726241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31525138 ↔ P 283726241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31525138 ≠ iter k 283726241 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3420: u = 19 + 3420*32 = 109459, B = 63048466, arrivals 126/88. -/
theorem cell4_arrivals :
    iter 126 63048466 = 1 ∧ iter 88 567436193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63048466 ↔ P 567436193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 63048466 = iter 125 567436193 := by
  decide +kernel
/-- Cell 5 at j = 3420: u = 3 + 3420*64 = 218883, B = 126076690, arrivals 146/154. -/
theorem cell5_arrivals :
    iter 146 126076690 = 1 ∧ iter 154 1134690209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126076690 ↔ P 1134690209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 126076690 = iter 153 1134690209 := by
  decide +kernel
/-- Cell 6 at j = 3420: u = 99 + 3420*128 = 437859, B = 252206866, arrivals 128/166. -/
theorem cell6_arrivals :
    iter 128 252206866 = 1 ∧ iter 166 2269861793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252206866 ↔ P 2269861793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 252206866 = iter 165 2269861793 := by
  decide +kernel
/-- Cell 7 at j = 3420: u = 35 + 3420*256 = 875555, B = 504319762, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 504319762 = 1 ∧ iter 167 4538877857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504319762 ↔ P 4538877857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50488922. -/
theorem cell7_meet : iter 16 504319762 = iter 16 4538877857 := by
  decide +kernel
/-- Cell 8 at j = 3420: u = 419 + 3420*512 = 1751459, B = 1008840466, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 1008840466 = 1 ∧ iter 149 9079564193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008840466 ↔ P 9079564193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 7583402. -/
theorem cell8_meet : iter 34 1008840466 = iter 34 9079564193 := by
  decide +kernel
/-- Cell 9 at j = 3420: u = 675 + 3420*1024 = 3502755, B = 2017586962, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 2017586962 = 1 ∧ iter 180 18158282657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2017586962 ↔ P 18158282657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 31954898. -/
theorem cell9_meet : iter 25 2017586962 = iter 25 18158282657 := by
  decide +kernel
/-- Cell 10 at j = 3420: u = 163 + 3420*2048 = 7004323, B = 4034490130, arrivals 170/216. -/
theorem cell10_arrivals :
    iter 170 4034490130 = 1 ∧ iter 216 36310411169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4034490130 ↔ P 36310411169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 4034490130 = iter 215 36310411169 := by
  decide +kernel
/-- Cell 11 at j = 3420: u = 1187 + 3420*4096 = 14009507, B = 8069476114, arrivals 171/209. -/
theorem cell11_arrivals :
    iter 171 8069476114 = 1 ∧ iter 209 72625285025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8069476114 ↔ P 72625285025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 8069476114 = iter 208 72625285025 := by
  decide +kernel
/-- Cell 12 at j = 3420: u = 7331 + 3420*8192 = 28023971, B = 16141807378, arrivals 134/180. -/
theorem cell12_arrivals :
    iter 134 16141807378 = 1 ∧ iter 180 145276266401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16141807378 ↔ P 145276266401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 16141807378 = iter 179 145276266401 := by
  decide +kernel
/-- Cell 13 at j = 3420: u = 3235 + 3420*16384 = 56036515, B = 32277032722, arrivals 211/249. -/
theorem cell13_arrivals :
    iter 211 32277032722 = 1 ∧ iter 249 290493294497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32277032722 ↔ P 290493294497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 248, value 2. -/
theorem cell13_meet : iter 248 32277032722 = iter 248 290493294497 := by
  decide +kernel
/-- Cell 14 at j = 3420: u = 11427 + 3420*32768 = 112077987, B = 64556920594, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 64556920594 = 1 ∧ iter 144 581012285345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64556920594 ↔ P 581012285345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 107, value 7715. -/
theorem cell14_meet : iter 107 64556920594 = iter 107 581012285345 := by
  decide +kernel
/-- Cell 16 at j = 3420: u = 27811 + 3420*131072 = 448294051, B = 258217373458, arrivals 119/146. -/
theorem cell16_arrivals :
    iter 119 258217373458 = 1 ∧ iter 146 2323956361121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258217373458 ↔ P 2323956361121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 258217373458 ≠ iter k 2323956361121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3420: u = 224419 + 3420*262144 = 896756899, B = 516531973906, arrivals 158/177. -/
theorem cell17_arrivals :
    iter 158 516531973906 = 1 ∧ iter 177 4648787765153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516531973906 ↔ P 4648787765153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 516531973906 ≠ iter k 4648787765153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3420: u = 93347 + 3420*524288 = 1793158307, B = 1032859184914, arrivals 316/148. -/
theorem cell18_arrivals :
    iter 316 1032859184914 = 1 ∧ iter 148 9295732664225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032859184914 ↔ P 9295732664225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 315, value 2. -/
theorem cell18_meet : iter 315 1032859184914 = iter 315 9295732664225 := by
  decide +kernel
/-- Cell 28 at j = 3420: u = 409824419 + 3420*452984832 = 1549617949859, B = 892579939118866, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 892579939118866 = 1 ∧ iter 194 8033219452069793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892579939118866 ↔ P 8033219452069793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 125, value 889562. -/
theorem cell28_meet : iter 125 892579939118866 = iter 125 8033219452069793 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3420: [2, 3, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15763474 ≠ iter k 141871265 ∧
    iter k 31525138 ≠ iter k 283726241 ∧
    iter k 258217373458 ≠ iter k 2323956361121 ∧
    iter k 516531973906 ≠ iter k 4648787765153 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3420
