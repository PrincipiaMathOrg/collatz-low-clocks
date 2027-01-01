set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3756.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3756, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3756 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3756.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3756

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










/-- Cell 0 at j = 3756: u = 0 + 3756*2 = 7512, B = 4326994, arrivals 149/149. -/
theorem cell0_arrivals :
    iter 149 4326994 = 1 ∧ iter 149 38942945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4326994 ↔ P 38942945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 95168. -/
theorem cell0_meet : iter 80 4326994 = iter 80 38942945 := by
  decide +kernel
/-- Cell 1 at j = 3756: u = 1 + 3756*4 = 15025, B = 8654482, arrivals 112/120. -/
theorem cell1_arrivals :
    iter 112 8654482 = 1 ∧ iter 120 77890337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8654482 ↔ P 77890337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8654482 = iter 119 77890337 := by
  decide +kernel
/-- Cell 2 at j = 3756: u = 7 + 3756*8 = 30055, B = 17311762, arrivals 51/167. -/
theorem cell2_arrivals :
    iter 51 17311762 = 1 ∧ iter 167 155805857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17311762 ↔ P 155805857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 17311762 = iter 166 155805857 := by
  decide +kernel
/-- Cell 3 at j = 3756: u = 11 + 3756*16 = 60107, B = 34621714, arrivals 141/225. -/
theorem cell3_arrivals :
    iter 141 34621714 = 1 ∧ iter 225 311595425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34621714 ↔ P 311595425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 224, value 2. -/
theorem cell3_meet : iter 224 34621714 = iter 224 311595425 := by
  decide +kernel
/-- Cell 4 at j = 3756: u = 19 + 3756*32 = 120211, B = 69241618, arrivals 123/104. -/
theorem cell4_arrivals :
    iter 123 69241618 = 1 ∧ iter 104 623174561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69241618 ↔ P 623174561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69241618 ≠ iter k 623174561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3756: u = 3 + 3756*64 = 240387, B = 138462994, arrivals 170/116. -/
theorem cell5_arrivals :
    iter 170 138462994 = 1 ∧ iter 116 1246166945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138462994 ↔ P 1246166945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 138462994 = iter 169 1246166945 := by
  decide +kernel
/-- Cell 6 at j = 3756: u = 99 + 3756*128 = 480867, B = 276979474, arrivals 163/117. -/
theorem cell6_arrivals :
    iter 163 276979474 = 1 ∧ iter 117 2492815265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276979474 ↔ P 2492815265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 276979474 = iter 162 2492815265 := by
  decide +kernel
/-- Cell 7 at j = 3756: u = 35 + 3756*256 = 961571, B = 553864978, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 553864978 = 1 ∧ iter 156 4984784801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553864978 ↔ P 4984784801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55449038. -/
theorem cell7_meet : iter 16 553864978 = iter 16 4984784801 := by
  decide +kernel
/-- Cell 8 at j = 3756: u = 419 + 3756*512 = 1923491, B = 1107930898, arrivals 157/165. -/
theorem cell8_arrivals :
    iter 157 1107930898 = 1 ∧ iter 165 9971378081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107930898 ↔ P 9971378081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1107930898 = iter 164 9971378081 := by
  decide +kernel
/-- Cell 9 at j = 3756: u = 675 + 3756*1024 = 3846819, B = 2215767826, arrivals 128/166. -/
theorem cell9_arrivals :
    iter 128 2215767826 = 1 ∧ iter 166 19941910433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2215767826 ↔ P 19941910433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2215767826 = iter 165 19941910433 := by
  decide +kernel
/-- Cell 10 at j = 3756: u = 163 + 3756*2048 = 7692451, B = 4430851858, arrivals 129/129. -/
theorem cell10_arrivals :
    iter 129 4430851858 = 1 ∧ iter 129 39877666721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4430851858 ↔ P 39877666721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 277868. -/
theorem cell10_meet : iter 52 4430851858 = iter 52 39877666721 := by
  decide +kernel
/-- Cell 11 at j = 3756: u = 1187 + 3756*4096 = 15385763, B = 8862199570, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8862199570 = 1 ∧ iter 130 79759796129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8862199570 ↔ P 79759796129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 50, value 2223065. -/
theorem cell11_meet : iter 50 8862199570 = iter 50 79759796129 := by
  decide +kernel
/-- Cell 12 at j = 3756: u = 7331 + 3756*8192 = 30776483, B = 17727254290, arrivals 169/145. -/
theorem cell12_arrivals :
    iter 169 17727254290 = 1 ∧ iter 145 159545288609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17727254290 ↔ P 159545288609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 17727254290 = iter 168 159545288609 := by
  decide +kernel
/-- Cell 13 at j = 3756: u = 3235 + 3756*16384 = 61541539, B = 35447926546, arrivals 135/243. -/
theorem cell13_arrivals :
    iter 135 35447926546 = 1 ∧ iter 243 319031338913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35447926546 ↔ P 319031338913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 242, value 2. -/
theorem cell13_meet : iter 242 35447926546 = iter 242 319031338913 := by
  decide +kernel
/-- Cell 14 at j = 3756: u = 11427 + 3756*32768 = 123088035, B = 70898708242, arrivals 179/179. -/
theorem cell14_arrivals :
    iter 179 70898708242 = 1 ∧ iter 179 638088374177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70898708242 ↔ P 638088374177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 84, value 133688. -/
theorem cell14_meet : iter 84 70898708242 = iter 84 638088374177 := by
  decide +kernel
/-- Cell 16 at j = 3756: u = 27811 + 3756*131072 = 492334243, B = 283584524050, arrivals 238/165. -/
theorem cell16_arrivals :
    iter 238 283584524050 = 1 ∧ iter 165 2552260716449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283584524050 ↔ P 2552260716449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 283584524050 ≠ iter k 2552260716449 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3756: u = 224419 + 3756*262144 = 984837283, B = 567266275090, arrivals 101/239. -/
theorem cell17_arrivals :
    iter 101 567266275090 = 1 ∧ iter 239 5105396475809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567266275090 ↔ P 5105396475809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 567266275090 = iter 238 5105396475809 := by
  decide +kernel
/-- Cell 18 at j = 3756: u = 93347 + 3756*524288 = 1969319075, B = 1134327787282, arrivals 118/427. -/
theorem cell18_arrivals :
    iter 118 1134327787282 = 1 ∧ iter 427 10208950085537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1134327787282 ↔ P 10208950085537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1134327787282 ≠ iter k 10208950085537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3756: u = 409824419 + 3756*452984832 = 1701820853411, B = 980248811564818, arrivals 172/283. -/
theorem cell28_arrivals :
    iter 172 980248811564818 = 1 ∧ iter 283 8822239304083361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980248811564818 ↔ P 8822239304083361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 980248811564818 ≠ iter k 8822239304083361 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3756: [4, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 69241618 ≠ iter k 623174561 ∧
    iter k 283584524050 ≠ iter k 2552260716449 ∧
    iter k 1134327787282 ≠ iter k 10208950085537 ∧
    iter k 980248811564818 ≠ iter k 8822239304083361 :=
  ⟨cell4_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3756
