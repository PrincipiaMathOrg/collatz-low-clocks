set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3323.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3323, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3323 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3323.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3323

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










/-- Cell 0 at j = 3323: u = 0 + 3323*2 = 6646, B = 3828178, arrivals 141/114. -/
theorem cell0_arrivals :
    iter 141 3828178 = 1 ∧ iter 114 34453601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3828178 ↔ P 34453601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3828178 ≠ iter k 34453601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3323: u = 1 + 3323*4 = 13293, B = 7656850, arrivals 142/115. -/
theorem cell1_arrivals :
    iter 142 7656850 = 1 ∧ iter 115 68911649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7656850 ↔ P 68911649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7656850 ≠ iter k 68911649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3323: u = 7 + 3323*8 = 26591, B = 15316498, arrivals 86/162. -/
theorem cell2_arrivals :
    iter 86 15316498 = 1 ∧ iter 162 137848481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15316498 ↔ P 137848481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15316498 = iter 161 137848481 := by
  decide +kernel
/-- Cell 3 at j = 3323: u = 11 + 3323*16 = 53179, B = 30631186, arrivals 144/163. -/
theorem cell3_arrivals :
    iter 144 30631186 = 1 ∧ iter 163 275680673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30631186 ↔ P 275680673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30631186 ≠ iter k 275680673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3323: u = 19 + 3323*32 = 106355, B = 61260562, arrivals 145/267. -/
theorem cell4_arrivals :
    iter 145 61260562 = 1 ∧ iter 267 551345057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61260562 ↔ P 551345057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 266, value 2. -/
theorem cell4_meet : iter 266 61260562 = iter 266 551345057 := by
  decide +kernel
/-- Cell 5 at j = 3323: u = 3 + 3323*64 = 212675, B = 122500882, arrivals 173/127. -/
theorem cell5_arrivals :
    iter 173 122500882 = 1 ∧ iter 127 1102507937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122500882 ↔ P 1102507937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 122500882 = iter 172 1102507937 := by
  decide +kernel
/-- Cell 6 at j = 3323: u = 99 + 3323*128 = 425443, B = 245055250, arrivals 166/147. -/
theorem cell6_arrivals :
    iter 166 245055250 = 1 ∧ iter 147 2205497249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245055250 ↔ P 2205497249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 245055250 ≠ iter k 2205497249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3323: u = 35 + 3323*256 = 850723, B = 490016530, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 490016530 = 1 ∧ iter 83 4410148769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490016530 ↔ P 4410148769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 372526472. -/
theorem cell7_meet : iter 21 490016530 = iter 21 4410148769 := by
  decide +kernel
/-- Cell 8 at j = 3323: u = 419 + 3323*512 = 1701795, B = 980234002, arrivals 92/130. -/
theorem cell8_arrivals :
    iter 92 980234002 = 1 ∧ iter 130 8822106017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980234002 ↔ P 8822106017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 980234002 = iter 129 8822106017 := by
  decide +kernel
/-- Cell 9 at j = 3323: u = 675 + 3323*1024 = 3403427, B = 1960374034, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 1960374034 = 1 ∧ iter 169 17643366305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1960374034 ↔ P 17643366305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 65, value 7975442. -/
theorem cell9_meet : iter 65 1960374034 = iter 65 17643366305 := by
  decide +kernel
/-- Cell 10 at j = 3323: u = 163 + 3323*2048 = 6805667, B = 3920064274, arrivals 170/170. -/
theorem cell10_arrivals :
    iter 170 3920064274 = 1 ∧ iter 170 35280578465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3920064274 ↔ P 35280578465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 30, value 5820626. -/
theorem cell10_meet : iter 30 3920064274 = iter 30 35280578465 := by
  decide +kernel
/-- Cell 11 at j = 3323: u = 1187 + 3323*4096 = 13612195, B = 7840624402, arrivals 179/171. -/
theorem cell11_arrivals :
    iter 179 7840624402 = 1 ∧ iter 171 70565619617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7840624402 ↔ P 70565619617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 7840624402 = iter 178 70565619617 := by
  decide +kernel
/-- Cell 12 at j = 3323: u = 7331 + 3323*8192 = 27229347, B = 15684103954, arrivals 172/126. -/
theorem cell12_arrivals :
    iter 172 15684103954 = 1 ∧ iter 126 141156935585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15684103954 ↔ P 141156935585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 15684103954 = iter 171 141156935585 := by
  decide +kernel
/-- Cell 13 at j = 3323: u = 3235 + 3323*16384 = 54447267, B = 31361625874, arrivals 165/165. -/
theorem cell13_arrivals :
    iter 165 31361625874 = 1 ∧ iter 165 282254632865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31361625874 ↔ P 282254632865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 64, value 9451055. -/
theorem cell13_meet : iter 64 31361625874 = iter 64 282254632865 := by
  decide +kernel
/-- Cell 14 at j = 3323: u = 11427 + 3323*32768 = 108899491, B = 62726106898, arrivals 212/277. -/
theorem cell14_arrivals :
    iter 212 62726106898 = 1 ∧ iter 277 564534962081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62726106898 ↔ P 564534962081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62726106898 ≠ iter k 564534962081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3323: u = 27811 + 3323*131072 = 435580067, B = 250894118674, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 250894118674 = 1 ∧ iter 157 2258047068065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250894118674 ↔ P 2258047068065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 496713152. -/
theorem cell16_meet : iter 28 250894118674 = iter 28 2258047068065 := by
  decide +kernel
/-- Cell 17 at j = 3323: u = 224419 + 3323*262144 = 871328931, B = 501885464338, arrivals 253/139. -/
theorem cell17_arrivals :
    iter 253 501885464338 = 1 ∧ iter 139 4516969179041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501885464338 ↔ P 4516969179041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 252, value 2. -/
theorem cell17_meet : iter 252 501885464338 = iter 252 4516969179041 := by
  decide +kernel
/-- Cell 18 at j = 3323: u = 93347 + 3323*524288 = 1742302371, B = 1003566165778, arrivals 132/170. -/
theorem cell18_arrivals :
    iter 132 1003566165778 = 1 ∧ iter 170 9032095492001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003566165778 ↔ P 9032095492001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 1003566165778 = iter 169 9032095492001 := by
  decide +kernel
/-- Cell 28 at j = 3323: u = 409824419 + 3323*452984832 = 1505678421155, B = 867270770585362, arrivals 137/183. -/
theorem cell28_arrivals :
    iter 137 867270770585362 = 1 ∧ iter 183 7805436935268257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867270770585362 ↔ P 7805436935268257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 182, value 2. -/
theorem cell28_meet : iter 182 867270770585362 = iter 182 7805436935268257 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3323: [0, 1, 3, 6, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3828178 ≠ iter k 34453601 ∧
    iter k 7656850 ≠ iter k 68911649 ∧
    iter k 30631186 ≠ iter k 275680673 ∧
    iter k 245055250 ≠ iter k 2205497249 ∧
    iter k 62726106898 ≠ iter k 564534962081 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3323
