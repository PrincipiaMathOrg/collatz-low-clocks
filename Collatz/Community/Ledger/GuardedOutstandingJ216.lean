set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 216.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 216, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 216 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 216.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ216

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










/-- Cell 0 at j = 216: u = 0 + 216*2 = 432, B = 248914, arrivals 145/118. -/
theorem cell0_arrivals :
    iter 145 248914 = 1 ∧ iter 118 2240225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248914 ↔ P 2240225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 248914 ≠ iter k 2240225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 216: u = 1 + 216*4 = 865, B = 498322, arrivals 138/138. -/
theorem cell1_arrivals :
    iter 138 498322 = 1 ∧ iter 138 4484897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498322 ↔ P 4484897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 182. -/
theorem cell1_meet : iter 78 498322 = iter 78 4484897 := by
  decide +kernel
/-- Cell 2 at j = 216: u = 7 + 216*8 = 1735, B = 999442, arrivals 93/166. -/
theorem cell2_arrivals :
    iter 93 999442 = 1 ∧ iter 166 8994977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999442 ↔ P 8994977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 999442 ≠ iter k 8994977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 216: u = 11 + 216*16 = 3467, B = 1997074, arrivals 113/113. -/
theorem cell3_arrivals :
    iter 113 1997074 = 1 ∧ iter 113 17973665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1997074 ↔ P 17973665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 1621289. -/
theorem cell3_meet : iter 32 1997074 = iter 32 17973665 := by
  decide +kernel
/-- Cell 4 at j = 216: u = 19 + 216*32 = 6931, B = 3992338, arrivals 57/95. -/
theorem cell4_arrivals :
    iter 57 3992338 = 1 ∧ iter 95 35931041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3992338 ↔ P 35931041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 94, value 2. -/
theorem cell4_meet : iter 94 3992338 = iter 94 35931041 := by
  decide +kernel
/-- Cell 5 at j = 216: u = 3 + 216*64 = 13827, B = 7964434, arrivals 66/66. -/
theorem cell5_arrivals :
    iter 66 7964434 = 1 ∧ iter 66 71679905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7964434 ↔ P 71679905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 1135280. -/
theorem cell5_meet : iter 25 7964434 = iter 25 71679905 := by
  decide +kernel
/-- Cell 6 at j = 216: u = 99 + 216*128 = 27747, B = 15982354, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 15982354 = 1 ∧ iter 170 143841185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15982354 ↔ P 143841185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 759395. -/
theorem cell6_meet : iter 25 15982354 = iter 25 143841185 := by
  decide +kernel
/-- Cell 7 at j = 216: u = 35 + 216*256 = 55331, B = 31870738, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 31870738 = 1 ∧ iter 114 286836641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31870738 ↔ P 286836641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3190673. -/
theorem cell7_meet : iter 16 31870738 = iter 16 286836641 := by
  decide +kernel
/-- Cell 8 at j = 216: u = 419 + 216*512 = 111011, B = 63942418, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 63942418 = 1 ∧ iter 153 575481761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63942418 ↔ P 575481761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 4801097. -/
theorem cell8_meet : iter 18 63942418 = iter 18 575481761 := by
  decide +kernel
/-- Cell 9 at j = 216: u = 675 + 216*1024 = 221859, B = 127790866, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 127790866 = 1 ∧ iter 135 1150117793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127790866 ↔ P 1150117793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 810506. -/
theorem cell9_meet : iter 39 127790866 = iter 39 1150117793 := by
  decide +kernel
/-- Cell 10 at j = 216: u = 163 + 216*2048 = 442531, B = 254897938, arrivals 147/117. -/
theorem cell10_arrivals :
    iter 147 254897938 = 1 ∧ iter 117 2294081441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254897938 ↔ P 2294081441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 254897938 = iter 146 2294081441 := by
  decide +kernel
/-- Cell 11 at j = 216: u = 1187 + 216*4096 = 885923, B = 510291730, arrivals 148/148. -/
theorem cell11_arrivals :
    iter 148 510291730 = 1 ∧ iter 148 4592625569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510291730 ↔ P 4592625569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 88, value 182. -/
theorem cell11_meet : iter 88 510291730 = iter 88 4592625569 := by
  decide +kernel
/-- Cell 12 at j = 216: u = 7331 + 216*8192 = 1776803, B = 1023438610, arrivals 103/157. -/
theorem cell12_arrivals :
    iter 103 1023438610 = 1 ∧ iter 157 9210947489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023438610 ↔ P 9210947489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 1023438610 = iter 156 9210947489 := by
  decide +kernel
/-- Cell 13 at j = 216: u = 3235 + 216*16384 = 3542179, B = 2040295186, arrivals 123/196. -/
theorem cell13_arrivals :
    iter 123 2040295186 = 1 ∧ iter 196 18362656673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2040295186 ↔ P 18362656673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2040295186 ≠ iter k 18362656673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 216: u = 11427 + 216*32768 = 7089315, B = 4083445522, arrivals 216/113. -/
theorem cell14_arrivals :
    iter 216 4083445522 = 1 ∧ iter 113 36751009697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4083445522 ↔ P 36751009697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4083445522 ≠ iter k 36751009697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 216: u = 27811 + 216*131072 = 28339363, B = 16323473170, arrivals 199/226. -/
theorem cell16_arrivals :
    iter 199 16323473170 = 1 ∧ iter 226 146911258529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16323473170 ↔ P 146911258529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 16323473170 ≠ iter k 146911258529 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 216: u = 224419 + 216*262144 = 56847523, B = 32744173330, arrivals 230/265. -/
theorem cell17_arrivals :
    iter 230 32744173330 = 1 ∧ iter 265 294697559969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32744173330 ↔ P 294697559969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 32744173330 ≠ iter k 294697559969 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 216: u = 93347 + 216*524288 = 113339555, B = 65283583762, arrivals 239/239. -/
theorem cell18_arrivals :
    iter 239 65283583762 = 1 ∧ iter 239 587552253857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65283583762 ↔ P 587552253857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 93, value 525818. -/
theorem cell18_meet : iter 93 65283583762 = iter 93 587552253857 := by
  decide +kernel
/-- Cell 28 at j = 216: u = 409824419 + 216*452984832 = 98254548131, B = 56594619723538, arrivals 198/206. -/
theorem cell28_arrivals :
    iter 198 56594619723538 = 1 ∧ iter 206 509351577511841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56594619723538 ↔ P 509351577511841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 205, value 2. -/
theorem cell28_meet : iter 205 56594619723538 = iter 205 509351577511841 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 216: [0, 2, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 248914 ≠ iter k 2240225 ∧
    iter k 999442 ≠ iter k 8994977 ∧
    iter k 2040295186 ≠ iter k 18362656673 ∧
    iter k 4083445522 ≠ iter k 36751009697 ∧
    iter k 16323473170 ≠ iter k 146911258529 ∧
    iter k 32744173330 ≠ iter k 294697559969 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ216
