set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1261.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1261, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1261 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1261.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1261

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










/-- Cell 0 at j = 1261: u = 0 + 1261*2 = 2522, B = 1452754, arrivals 62/184. -/
theorem cell0_arrivals :
    iter 62 1452754 = 1 ∧ iter 184 13074785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1452754 ↔ P 13074785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 1452754 = iter 183 13074785 := by
  decide +kernel
/-- Cell 1 at j = 1261: u = 1 + 1261*4 = 5045, B = 2906002, arrivals 112/120. -/
theorem cell1_arrivals :
    iter 112 2906002 = 1 ∧ iter 120 26154017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2906002 ↔ P 26154017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 2906002 = iter 119 26154017 := by
  decide +kernel
/-- Cell 2 at j = 1261: u = 7 + 1261*8 = 10095, B = 5814802, arrivals 102/224. -/
theorem cell2_arrivals :
    iter 102 5814802 = 1 ∧ iter 224 52333217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5814802 ↔ P 52333217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 223, value 2. -/
theorem cell2_meet : iter 223 5814802 = iter 223 52333217 := by
  decide +kernel
/-- Cell 3 at j = 1261: u = 11 + 1261*16 = 20187, B = 11627794, arrivals 225/76. -/
theorem cell3_arrivals :
    iter 225 11627794 = 1 ∧ iter 76 104650145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11627794 ↔ P 104650145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11627794 ≠ iter k 104650145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1261: u = 19 + 1261*32 = 40371, B = 23253778, arrivals 69/123. -/
theorem cell4_arrivals :
    iter 69 23253778 = 1 ∧ iter 123 209284001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23253778 ↔ P 209284001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 23253778 = iter 122 209284001 := by
  decide +kernel
/-- Cell 5 at j = 1261: u = 3 + 1261*64 = 80707, B = 46487314, arrivals 124/181. -/
theorem cell5_arrivals :
    iter 124 46487314 = 1 ∧ iter 181 418385825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46487314 ↔ P 418385825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46487314 ≠ iter k 418385825 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1261: u = 99 + 1261*128 = 161507, B = 93028114, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 93028114 = 1 ∧ iter 163 837253025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93028114 ↔ P 837253025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 75, value 89813. -/
theorem cell6_meet : iter 75 93028114 = iter 75 837253025 := by
  decide +kernel
/-- Cell 7 at j = 1261: u = 35 + 1261*256 = 322851, B = 185962258, arrivals 164/72. -/
theorem cell7_arrivals :
    iter 164 185962258 = 1 ∧ iter 72 1673660321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185962258 ↔ P 1673660321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 163, value 2. -/
theorem cell7_meet : iter 163 185962258 = iter 163 1673660321 := by
  decide +kernel
/-- Cell 8 at j = 1261: u = 419 + 1261*512 = 646051, B = 372125458, arrivals 230/127. -/
theorem cell8_arrivals :
    iter 230 372125458 = 1 ∧ iter 127 3349129121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372125458 ↔ P 3349129121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 372125458 ≠ iter k 3349129121 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1261: u = 675 + 1261*1024 = 1291939, B = 744156946, arrivals 109/185. -/
theorem cell9_arrivals :
    iter 109 744156946 = 1 ∧ iter 185 6697412513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744156946 ↔ P 6697412513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 744156946 = iter 184 6697412513 := by
  decide +kernel
/-- Cell 10 at j = 1261: u = 163 + 1261*2048 = 2582691, B = 1487630098, arrivals 156/94. -/
theorem cell10_arrivals :
    iter 156 1487630098 = 1 ∧ iter 94 13388670881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1487630098 ↔ P 13388670881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 1487630098 = iter 155 13388670881 := by
  decide +kernel
/-- Cell 11 at j = 1261: u = 1187 + 1261*4096 = 5166243, B = 2975756050, arrivals 130/149. -/
theorem cell11_arrivals :
    iter 130 2975756050 = 1 ∧ iter 149 26781804449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2975756050 ↔ P 26781804449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2975756050 ≠ iter k 26781804449 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1261: u = 7331 + 1261*8192 = 10337443, B = 5954367250, arrivals 112/161. -/
theorem cell12_arrivals :
    iter 112 5954367250 = 1 ∧ iter 161 53589305249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5954367250 ↔ P 53589305249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5954367250 ≠ iter k 53589305249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1261: u = 3235 + 1261*16384 = 20663459, B = 11902152466, arrivals 151/159. -/
theorem cell13_arrivals :
    iter 151 11902152466 = 1 ∧ iter 159 107119372193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11902152466 ↔ P 107119372193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 11902152466 = iter 158 107119372193 := by
  decide +kernel
/-- Cell 14 at j = 1261: u = 11427 + 1261*32768 = 41331875, B = 23807160082, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 23807160082 = 1 ∧ iter 152 214264440737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23807160082 ↔ P 214264440737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 10077707. -/
theorem cell14_meet : iter 54 23807160082 = iter 54 214264440737 := by
  decide +kernel
/-- Cell 16 at j = 1261: u = 27811 + 1261*131072 = 165309603, B = 95218331410, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 95218331410 = 1 ∧ iter 154 856964982689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95218331410 ↔ P 856964982689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 89468894. -/
theorem cell16_meet : iter 37 95218331410 = iter 37 856964982689 := by
  decide +kernel
/-- Cell 17 at j = 1261: u = 224419 + 1261*262144 = 330788003, B = 190533889810, arrivals 155/193. -/
theorem cell17_arrivals :
    iter 155 190533889810 = 1 ∧ iter 193 1714805008289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190533889810 ↔ P 1714805008289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 190533889810 = iter 192 1714805008289 := by
  decide +kernel
/-- Cell 18 at j = 1261: u = 93347 + 1261*524288 = 661220515, B = 380863016722, arrivals 137/148. -/
theorem cell18_arrivals :
    iter 137 380863016722 = 1 ∧ iter 148 3427767150497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380863016722 ↔ P 3427767150497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 380863016722 ≠ iter k 3427767150497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1261: u = 409824419 + 1261*452984832 = 571623697571, B = 329255249800978, arrivals 161/207. -/
theorem cell28_arrivals :
    iter 161 329255249800978 = 1 ∧ iter 207 2963297248208801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329255249800978 ↔ P 2963297248208801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 329255249800978 = iter 206 2963297248208801 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1261: [3, 5, 8, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11627794 ≠ iter k 104650145 ∧
    iter k 46487314 ≠ iter k 418385825 ∧
    iter k 372125458 ≠ iter k 3349129121 ∧
    iter k 2975756050 ≠ iter k 26781804449 ∧
    iter k 5954367250 ≠ iter k 53589305249 ∧
    iter k 380863016722 ≠ iter k 3427767150497 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1261
