set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1972.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1972, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1972 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1972.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1972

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










/-- Cell 0 at j = 1972: u = 0 + 1972*2 = 3944, B = 2271826, arrivals 202/202. -/
theorem cell0_arrivals :
    iter 202 2271826 = 1 ∧ iter 202 20446433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2271826 ↔ P 20446433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2855. -/
theorem cell0_meet : iter 119 2271826 = iter 119 20446433 := by
  decide +kernel
/-- Cell 1 at j = 1972: u = 1 + 1972*4 = 7889, B = 4544146, arrivals 119/119. -/
theorem cell1_arrivals :
    iter 119 4544146 = 1 ∧ iter 119 40897313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4544146 ↔ P 40897313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 14411. -/
theorem cell1_meet : iter 40 4544146 = iter 40 40897313 := by
  decide +kernel
/-- Cell 2 at j = 1972: u = 7 + 1972*8 = 15783, B = 9091090, arrivals 90/82. -/
theorem cell2_arrivals :
    iter 90 9091090 = 1 ∧ iter 82 81819809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9091090 ↔ P 81819809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 89, value 2. -/
theorem cell2_meet : iter 89 9091090 = iter 89 81819809 := by
  decide +kernel
/-- Cell 3 at j = 1972: u = 11 + 1972*16 = 31563, B = 18180370, arrivals 167/167. -/
theorem cell3_arrivals :
    iter 167 18180370 = 1 ∧ iter 167 163623329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18180370 ↔ P 163623329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 101, value 47. -/
theorem cell3_meet : iter 101 18180370 = iter 101 163623329 := by
  decide +kernel
/-- Cell 4 at j = 1972: u = 19 + 1972*32 = 63123, B = 36358930, arrivals 65/168. -/
theorem cell4_arrivals :
    iter 65 36358930 = 1 ∧ iter 168 327230369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36358930 ↔ P 327230369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36358930 ≠ iter k 327230369 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1972: u = 3 + 1972*64 = 126211, B = 72697618, arrivals 150/150. -/
theorem cell5_arrivals :
    iter 150 72697618 = 1 ∧ iter 150 654278561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72697618 ↔ P 654278561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 2302796. -/
theorem cell5_meet : iter 24 72697618 = iter 24 654278561 := by
  decide +kernel
/-- Cell 6 at j = 1972: u = 99 + 1972*128 = 252515, B = 145448722, arrivals 67/189. -/
theorem cell6_arrivals :
    iter 67 145448722 = 1 ∧ iter 189 1309038497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145448722 ↔ P 1309038497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 188, value 2. -/
theorem cell6_meet : iter 188 145448722 = iter 188 1309038497 := by
  decide +kernel
/-- Cell 7 at j = 1972: u = 35 + 1972*256 = 504867, B = 290803474, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 290803474 = 1 ∧ iter 125 2617231265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290803474 ↔ P 2617231265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29113184. -/
theorem cell7_meet : iter 16 290803474 = iter 16 2617231265 := by
  decide +kernel
/-- Cell 8 at j = 1972: u = 419 + 1972*512 = 1010083, B = 581807890, arrivals 229/153. -/
theorem cell8_arrivals :
    iter 229 581807890 = 1 ∧ iter 153 5236271009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581807890 ↔ P 5236271009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 228, value 2. -/
theorem cell8_meet : iter 228 581807890 = iter 228 5236271009 := by
  decide +kernel
/-- Cell 9 at j = 1972: u = 675 + 1972*1024 = 2020003, B = 1163521810, arrivals 219/219. -/
theorem cell9_arrivals :
    iter 219 1163521810 = 1 ∧ iter 219 10471696289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1163521810 ↔ P 10471696289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 51, value 11820611. -/
theorem cell9_meet : iter 51 1163521810 = iter 51 10471696289 := by
  decide +kernel
/-- Cell 10 at j = 1972: u = 163 + 1972*2048 = 4038819, B = 2326359826, arrivals 212/166. -/
theorem cell10_arrivals :
    iter 212 2326359826 = 1 ∧ iter 166 20937238433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2326359826 ↔ P 20937238433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 211, value 2. -/
theorem cell10_meet : iter 211 2326359826 = iter 211 20937238433 := by
  decide +kernel
/-- Cell 11 at j = 1972: u = 1187 + 1972*4096 = 8078499, B = 4653215506, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4653215506 = 1 ∧ iter 156 41878939553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4653215506 ↔ P 41878939553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 49132298. -/
theorem cell11_meet : iter 24 4653215506 = iter 24 41878939553 := by
  decide +kernel
/-- Cell 12 at j = 1972: u = 7331 + 1972*8192 = 16161955, B = 9309286162, arrivals 157/214. -/
theorem cell12_arrivals :
    iter 157 9309286162 = 1 ∧ iter 214 83783575457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9309286162 ↔ P 83783575457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9309286162 ≠ iter k 83783575457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1972: u = 3235 + 1972*16384 = 32312483, B = 18611990290, arrivals 215/237. -/
theorem cell13_arrivals :
    iter 215 18611990290 = 1 ∧ iter 237 167507912609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18611990290 ↔ P 167507912609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 236, value 2. -/
theorem cell13_meet : iter 236 18611990290 = iter 236 167507912609 := by
  decide +kernel
/-- Cell 14 at j = 1972: u = 11427 + 1972*32768 = 64629923, B = 37226835730, arrivals 105/105. -/
theorem cell14_arrivals :
    iter 105 37226835730 = 1 ∧ iter 105 335041521569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37226835730 ↔ P 335041521569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 4918925. -/
theorem cell14_meet : iter 43 37226835730 = iter 43 335041521569 := by
  decide +kernel
/-- Cell 16 at j = 1972: u = 27811 + 1972*131072 = 258501795, B = 148897034002, arrivals 188/180. -/
theorem cell16_arrivals :
    iter 188 148897034002 = 1 ∧ iter 180 1340073306017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148897034002 ↔ P 1340073306017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 187, value 2. -/
theorem cell16_meet : iter 187 148897034002 = iter 187 1340073306017 := by
  decide +kernel
/-- Cell 17 at j = 1972: u = 224419 + 1972*262144 = 517172387, B = 297891294994, arrivals 181/181. -/
theorem cell17_arrivals :
    iter 181 297891294994 = 1 ∧ iter 181 2681021654945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297891294994 ↔ P 2681021654945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 3125. -/
theorem cell17_meet : iter 101 297891294994 = iter 101 2681021654945 := by
  decide +kernel
/-- Cell 18 at j = 1972: u = 93347 + 1972*524288 = 1033989283, B = 595577827090, arrivals 163/220. -/
theorem cell18_arrivals :
    iter 163 595577827090 = 1 ∧ iter 220 5360200443809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595577827090 ↔ P 5360200443809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 595577827090 ≠ iter k 5360200443809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1972: u = 409824419 + 1972*452984832 = 893695913123, B = 514768845958930, arrivals 263/244. -/
theorem cell28_arrivals :
    iter 263 514768845958930 = 1 ∧ iter 244 4632919613630369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514768845958930 ↔ P 4632919613630369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 514768845958930 ≠ iter k 4632919613630369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1972: [4, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36358930 ≠ iter k 327230369 ∧
    iter k 9309286162 ≠ iter k 83783575457 ∧
    iter k 595577827090 ≠ iter k 5360200443809 ∧
    iter k 514768845958930 ≠ iter k 4632919613630369 :=
  ⟨cell4_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1972
