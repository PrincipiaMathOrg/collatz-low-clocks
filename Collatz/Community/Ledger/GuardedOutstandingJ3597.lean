set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3597.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3597, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3597 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3597.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3597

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










/-- Cell 0 at j = 3597: u = 0 + 3597*2 = 7194, B = 4143826, arrivals 122/122. -/
theorem cell0_arrivals :
    iter 122 4143826 = 1 ∧ iter 122 37294433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4143826 ↔ P 37294433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 59, value 39962. -/
theorem cell0_meet : iter 59 4143826 = iter 59 37294433 := by
  decide +kernel
/-- Cell 1 at j = 3597: u = 1 + 3597*4 = 14389, B = 8288146, arrivals 177/107. -/
theorem cell1_arrivals :
    iter 177 8288146 = 1 ∧ iter 107 74593313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8288146 ↔ P 74593313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8288146 = iter 176 74593313 := by
  decide +kernel
/-- Cell 2 at j = 3597: u = 7 + 3597*8 = 28783, B = 16579090, arrivals 113/178. -/
theorem cell2_arrivals :
    iter 113 16579090 = 1 ∧ iter 178 149211809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16579090 ↔ P 149211809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16579090 ≠ iter k 149211809 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3597: u = 11 + 3597*16 = 57563, B = 33156370, arrivals 76/109. -/
theorem cell3_arrivals :
    iter 76 33156370 = 1 ∧ iter 109 298407329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33156370 ↔ P 298407329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33156370 ≠ iter k 298407329 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3597: u = 19 + 3597*32 = 115123, B = 66310930, arrivals 134/237. -/
theorem cell4_arrivals :
    iter 134 66310930 = 1 ∧ iter 237 596798369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66310930 ↔ P 596798369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66310930 ≠ iter k 596798369 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3597: u = 3 + 3597*64 = 230211, B = 132601618, arrivals 192/111. -/
theorem cell5_arrivals :
    iter 192 132601618 = 1 ∧ iter 111 1193414561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132601618 ↔ P 1193414561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132601618 ≠ iter k 1193414561 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3597: u = 99 + 3597*128 = 460515, B = 265256722, arrivals 90/128. -/
theorem cell6_arrivals :
    iter 90 265256722 = 1 ∧ iter 128 2387310497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265256722 ↔ P 2387310497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 265256722 = iter 127 2387310497 := by
  decide +kernel
/-- Cell 7 at j = 3597: u = 35 + 3597*256 = 920867, B = 530419474, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 530419474 = 1 ∧ iter 129 4773775265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530419474 ↔ P 4773775265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 45, value 473084. -/
theorem cell7_meet : iter 45 530419474 = iter 45 4773775265 := by
  decide +kernel
/-- Cell 8 at j = 3597: u = 419 + 3597*512 = 1842083, B = 1061039890, arrivals 100/130. -/
theorem cell8_arrivals :
    iter 100 1061039890 = 1 ∧ iter 130 9549359009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061039890 ↔ P 9549359009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 1061039890 = iter 129 9549359009 := by
  decide +kernel
/-- Cell 9 at j = 3597: u = 675 + 3597*1024 = 3684003, B = 2121985810, arrivals 101/93. -/
theorem cell9_arrivals :
    iter 101 2121985810 = 1 ∧ iter 93 19097872289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2121985810 ↔ P 19097872289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 2. -/
theorem cell9_meet : iter 100 2121985810 = iter 100 19097872289 := by
  decide +kernel
/-- Cell 10 at j = 3597: u = 163 + 3597*2048 = 7366819, B = 4243287826, arrivals 186/132. -/
theorem cell10_arrivals :
    iter 186 4243287826 = 1 ∧ iter 132 38189590433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4243287826 ↔ P 38189590433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4243287826 = iter 185 38189590433 := by
  decide +kernel
/-- Cell 11 at j = 3597: u = 1187 + 3597*4096 = 14734499, B = 8487071506, arrivals 179/117. -/
theorem cell11_arrivals :
    iter 179 8487071506 = 1 ∧ iter 117 76383643553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8487071506 ↔ P 76383643553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 8487071506 = iter 178 76383643553 := by
  decide +kernel
/-- Cell 12 at j = 3597: u = 7331 + 3597*8192 = 29473955, B = 16976998162, arrivals 104/337. -/
theorem cell12_arrivals :
    iter 104 16976998162 = 1 ∧ iter 337 152792983457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16976998162 ↔ P 152792983457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16976998162 ≠ iter k 152792983457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3597: u = 3235 + 3597*16384 = 58936483, B = 33947414290, arrivals 124/200. -/
theorem cell13_arrivals :
    iter 124 33947414290 = 1 ∧ iter 200 305526728609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33947414290 ↔ P 305526728609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 33947414290 = iter 199 305526728609 := by
  decide +kernel
/-- Cell 14 at j = 3597: u = 11427 + 3597*32768 = 117877923, B = 67897683730, arrivals 228/155. -/
theorem cell14_arrivals :
    iter 228 67897683730 = 1 ∧ iter 155 611079153569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67897683730 ↔ P 611079153569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67897683730 ≠ iter k 611079153569 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3597: u = 27811 + 3597*131072 = 471493795, B = 271580426002, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 271580426002 = 1 ∧ iter 138 2444223834017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271580426002 ↔ P 2444223834017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 121111748. -/
theorem cell16_meet : iter 46 271580426002 = iter 46 2444223834017 := by
  decide +kernel
/-- Cell 17 at j = 3597: u = 224419 + 3597*262144 = 943156387, B = 543258078994, arrivals 109/207. -/
theorem cell17_arrivals :
    iter 109 543258078994 = 1 ∧ iter 207 4889322710945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543258078994 ↔ P 4889322710945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 543258078994 = iter 206 4889322710945 := by
  decide +kernel
/-- Cell 18 at j = 3597: u = 93347 + 3597*524288 = 1885957283, B = 1086311395090, arrivals 186/232. -/
theorem cell18_arrivals :
    iter 186 1086311395090 = 1 ∧ iter 232 9776802555809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086311395090 ↔ P 9776802555809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 1086311395090 = iter 231 9776802555809 := by
  decide +kernel
/-- Cell 28 at j = 3597: u = 409824419 + 3597*452984832 = 1629796265123, B = 938762648710930, arrivals 218/229. -/
theorem cell28_arrivals :
    iter 218 938762648710930 = 1 ∧ iter 229 8448863838398369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938762648710930 ↔ P 8448863838398369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 938762648710930 ≠ iter k 8448863838398369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3597: [2, 3, 4, 5, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16579090 ≠ iter k 149211809 ∧
    iter k 33156370 ≠ iter k 298407329 ∧
    iter k 66310930 ≠ iter k 596798369 ∧
    iter k 132601618 ≠ iter k 1193414561 ∧
    iter k 16976998162 ≠ iter k 152792983457 ∧
    iter k 67897683730 ≠ iter k 611079153569 ∧
    iter k 938762648710930 ≠ iter k 8448863838398369 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3597
