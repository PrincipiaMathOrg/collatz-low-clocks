set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1977.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1977, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1977 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1977.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1977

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










/-- Cell 0 at j = 1977: u = 0 + 1977*2 = 3954, B = 2277586, arrivals 118/137. -/
theorem cell0_arrivals :
    iter 118 2277586 = 1 ∧ iter 137 20498273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2277586 ↔ P 20498273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2277586 ≠ iter k 20498273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1977: u = 1 + 1977*4 = 7909, B = 4555666, arrivals 57/89. -/
theorem cell1_arrivals :
    iter 57 4555666 = 1 ∧ iter 89 41000993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4555666 ↔ P 41000993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 2. -/
theorem cell1_meet : iter 88 4555666 = iter 88 41000993 := by
  decide +kernel
/-- Cell 2 at j = 1977: u = 7 + 1977*8 = 15823, B = 9114130, arrivals 101/231. -/
theorem cell2_arrivals :
    iter 101 9114130 = 1 ∧ iter 231 82027169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9114130 ↔ P 82027169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 230, value 2. -/
theorem cell2_meet : iter 230 9114130 = iter 230 82027169 := by
  decide +kernel
/-- Cell 3 at j = 1977: u = 11 + 1977*16 = 31643, B = 18226450, arrivals 148/148. -/
theorem cell3_arrivals :
    iter 148 18226450 = 1 ∧ iter 148 164038049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18226450 ↔ P 164038049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 520202. -/
theorem cell3_meet : iter 40 18226450 = iter 40 164038049 := by
  decide +kernel
/-- Cell 4 at j = 1977: u = 19 + 1977*32 = 63283, B = 36451090, arrivals 103/103. -/
theorem cell4_arrivals :
    iter 103 36451090 = 1 ∧ iter 103 328059809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36451090 ↔ P 328059809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 308252. -/
theorem cell4_meet : iter 37 36451090 = iter 37 328059809 := by
  decide +kernel
/-- Cell 5 at j = 1977: u = 3 + 1977*64 = 126531, B = 72881938, arrivals 142/134. -/
theorem cell5_arrivals :
    iter 142 72881938 = 1 ∧ iter 134 655937441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72881938 ↔ P 655937441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 72881938 = iter 141 655937441 := by
  decide +kernel
/-- Cell 6 at j = 1977: u = 99 + 1977*128 = 253155, B = 145817362, arrivals 151/151. -/
theorem cell6_arrivals :
    iter 151 145817362 = 1 ∧ iter 151 1312356257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145817362 ↔ P 1312356257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 16422977. -/
theorem cell6_meet : iter 19 145817362 = iter 19 1312356257 := by
  decide +kernel
/-- Cell 7 at j = 1977: u = 35 + 1977*256 = 506147, B = 291540754, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 291540754 = 1 ∧ iter 147 2623866785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291540754 ↔ P 2623866785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 43780493. -/
theorem cell7_meet : iter 17 291540754 = iter 17 2623866785 := by
  decide +kernel
/-- Cell 8 at j = 1977: u = 419 + 1977*512 = 1012643, B = 583282450, arrivals 237/148. -/
theorem cell8_arrivals :
    iter 237 583282450 = 1 ∧ iter 148 5249542049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583282450 ↔ P 5249542049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 583282450 ≠ iter k 5249542049 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1977: u = 675 + 1977*1024 = 2025123, B = 1166470930, arrivals 149/127. -/
theorem cell9_arrivals :
    iter 149 1166470930 = 1 ∧ iter 127 10498238369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166470930 ↔ P 10498238369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 1166470930 = iter 148 10498238369 := by
  decide +kernel
/-- Cell 10 at j = 1977: u = 163 + 1977*2048 = 4049059, B = 2332258066, arrivals 182/277. -/
theorem cell10_arrivals :
    iter 182 2332258066 = 1 ∧ iter 277 20990322593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2332258066 ↔ P 20990322593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2332258066 ≠ iter k 20990322593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1977: u = 1187 + 1977*4096 = 8098979, B = 4665011986, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4665011986 = 1 ∧ iter 156 41985107873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4665011986 ↔ P 41985107873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 462305. -/
theorem cell11_meet : iter 45 4665011986 = iter 45 41985107873 := by
  decide +kernel
/-- Cell 12 at j = 1977: u = 7331 + 1977*8192 = 16202915, B = 9332879122, arrivals 119/241. -/
theorem cell12_arrivals :
    iter 119 9332879122 = 1 ∧ iter 241 83995912097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9332879122 ↔ P 83995912097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 240, value 2. -/
theorem cell12_meet : iter 240 9332879122 = iter 240 83995912097 := by
  decide +kernel
/-- Cell 13 at j = 1977: u = 3235 + 1977*16384 = 32394403, B = 18659176210, arrivals 158/142. -/
theorem cell13_arrivals :
    iter 158 18659176210 = 1 ∧ iter 142 167932585889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18659176210 ↔ P 167932585889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 157, value 2. -/
theorem cell13_meet : iter 157 18659176210 = iter 157 167932585889 := by
  decide +kernel
/-- Cell 14 at j = 1977: u = 11427 + 1977*32768 = 64793763, B = 37321207570, arrivals 170/243. -/
theorem cell14_arrivals :
    iter 170 37321207570 = 1 ∧ iter 243 335890868129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37321207570 ↔ P 335890868129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37321207570 ≠ iter k 335890868129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1977: u = 27811 + 1977*131072 = 259157155, B = 149274521362, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 149274521362 = 1 ∧ iter 145 1343470692257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149274521362 ↔ P 1343470692257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 16642307. -/
theorem cell16_meet : iter 48 149274521362 = iter 48 1343470692257 := by
  decide +kernel
/-- Cell 17 at j = 1977: u = 224419 + 1977*262144 = 518483107, B = 298646269714, arrivals 124/284. -/
theorem cell17_arrivals :
    iter 124 298646269714 = 1 ∧ iter 284 2687816427425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298646269714 ↔ P 2687816427425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 283, value 2. -/
theorem cell17_meet : iter 283 298646269714 = iter 283 2687816427425 := by
  decide +kernel
/-- Cell 18 at j = 1977: u = 93347 + 1977*524288 = 1036610723, B = 597087776530, arrivals 174/247. -/
theorem cell18_arrivals :
    iter 174 597087776530 = 1 ∧ iter 247 5373789988769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597087776530 ↔ P 5373789988769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 597087776530 ≠ iter k 5373789988769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1977: u = 409824419 + 1977*452984832 = 895960837283, B = 516073442275090, arrivals 271/271. -/
theorem cell28_arrivals :
    iter 271 516073442275090 = 1 ∧ iter 271 4644660980475809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516073442275090 ↔ P 4644660980475809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 51143070674. -/
theorem cell28_meet : iter 45 516073442275090 = iter 45 4644660980475809 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1977: [0, 8, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2277586 ≠ iter k 20498273 ∧
    iter k 583282450 ≠ iter k 5249542049 ∧
    iter k 2332258066 ≠ iter k 20990322593 ∧
    iter k 37321207570 ≠ iter k 335890868129 ∧
    iter k 597087776530 ≠ iter k 5373789988769 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1977
