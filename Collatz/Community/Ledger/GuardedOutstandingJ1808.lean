set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1808.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1808, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1808 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1808.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1808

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










/-- Cell 0 at j = 1808: u = 0 + 1808*2 = 3616, B = 2082898, arrivals 91/213. -/
theorem cell0_arrivals :
    iter 91 2082898 = 1 ∧ iter 213 18746081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2082898 ↔ P 18746081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 212, value 2. -/
theorem cell0_meet : iter 212 2082898 = iter 212 18746081 := by
  decide +kernel
/-- Cell 1 at j = 1808: u = 1 + 1808*4 = 7233, B = 4166290, arrivals 122/122. -/
theorem cell1_arrivals :
    iter 122 4166290 = 1 ∧ iter 122 37496609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4166290 ↔ P 37496609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 33446. -/
theorem cell1_meet : iter 45 4166290 = iter 45 37496609 := by
  decide +kernel
/-- Cell 2 at j = 1808: u = 7 + 1808*8 = 14471, B = 8335378, arrivals 169/93. -/
theorem cell2_arrivals :
    iter 169 8335378 = 1 ∧ iter 93 75018401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8335378 ↔ P 75018401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 8335378 = iter 168 75018401 := by
  decide +kernel
/-- Cell 3 at j = 1808: u = 11 + 1808*16 = 28939, B = 16668946, arrivals 124/151. -/
theorem cell3_arrivals :
    iter 124 16668946 = 1 ∧ iter 151 150020513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16668946 ↔ P 150020513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16668946 ≠ iter k 150020513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1808: u = 19 + 1808*32 = 57875, B = 33336082, arrivals 109/106. -/
theorem cell4_arrivals :
    iter 109 33336082 = 1 ∧ iter 106 300024737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33336082 ↔ P 300024737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33336082 ≠ iter k 300024737 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1808: u = 3 + 1808*64 = 115715, B = 66651922, arrivals 142/110. -/
theorem cell5_arrivals :
    iter 142 66651922 = 1 ∧ iter 110 599867297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66651922 ↔ P 599867297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 66651922 = iter 141 599867297 := by
  decide +kernel
/-- Cell 6 at j = 1808: u = 99 + 1808*128 = 231523, B = 133357330, arrivals 154/238. -/
theorem cell6_arrivals :
    iter 154 133357330 = 1 ∧ iter 238 1200215969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133357330 ↔ P 1200215969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 237, value 2. -/
theorem cell6_meet : iter 237 133357330 = iter 237 1200215969 := by
  decide +kernel
/-- Cell 7 at j = 1808: u = 35 + 1808*256 = 462883, B = 266620690, arrivals 212/212. -/
theorem cell7_arrivals :
    iter 212 266620690 = 1 ∧ iter 212 2399586209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266620690 ↔ P 2399586209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26692175. -/
theorem cell7_meet : iter 16 266620690 = iter 16 2399586209 := by
  decide +kernel
/-- Cell 8 at j = 1808: u = 419 + 1808*512 = 926115, B = 533442322, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 533442322 = 1 ∧ iter 99 4800980897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533442322 ↔ P 4800980897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 40053350. -/
theorem cell8_meet : iter 18 533442322 = iter 18 4800980897 := by
  decide +kernel
/-- Cell 9 at j = 1808: u = 675 + 1808*1024 = 1852067, B = 1066790674, arrivals 114/114. -/
theorem cell9_arrivals :
    iter 114 1066790674 = 1 ∧ iter 114 9601116065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066790674 ↔ P 9601116065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 9504011. -/
theorem cell9_meet : iter 29 1066790674 = iter 29 9601116065 := by
  decide +kernel
/-- Cell 10 at j = 1808: u = 163 + 1808*2048 = 3702947, B = 2132897554, arrivals 101/231. -/
theorem cell10_arrivals :
    iter 101 2132897554 = 1 ∧ iter 231 19196077985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2132897554 ↔ P 19196077985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 230, value 2. -/
theorem cell10_meet : iter 230 2132897554 = iter 230 19196077985 := by
  decide +kernel
/-- Cell 11 at j = 1808: u = 1187 + 1808*4096 = 7406755, B = 4266290962, arrivals 132/148. -/
theorem cell11_arrivals :
    iter 132 4266290962 = 1 ∧ iter 148 38396618657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4266290962 ↔ P 38396618657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 147, value 2. -/
theorem cell11_meet : iter 147 4266290962 = iter 147 38396618657 := by
  decide +kernel
/-- Cell 12 at j = 1808: u = 7331 + 1808*8192 = 14818467, B = 8535437074, arrivals 187/117. -/
theorem cell12_arrivals :
    iter 187 8535437074 = 1 ∧ iter 117 76818933665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8535437074 ↔ P 76818933665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 8535437074 = iter 186 76818933665 := by
  decide +kernel
/-- Cell 13 at j = 1808: u = 3235 + 1808*16384 = 29625507, B = 17064292114, arrivals 207/207. -/
theorem cell13_arrivals :
    iter 207 17064292114 = 1 ∧ iter 207 153578629025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17064292114 ↔ P 153578629025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 61, value 4571066. -/
theorem cell13_meet : iter 61 17064292114 = iter 61 153578629025 := by
  decide +kernel
/-- Cell 14 at j = 1808: u = 11427 + 1808*32768 = 59255971, B = 34131439378, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 34131439378 = 1 ∧ iter 151 307182954401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34131439378 ↔ P 307182954401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 42760703. -/
theorem cell14_meet : iter 35 34131439378 = iter 35 307182954401 := by
  decide +kernel
/-- Cell 16 at j = 1808: u = 27811 + 1808*131072 = 237005987, B = 136515448594, arrivals 107/121. -/
theorem cell16_arrivals :
    iter 107 136515448594 = 1 ∧ iter 121 1228639037345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136515448594 ↔ P 1228639037345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 120, value 2. -/
theorem cell16_meet : iter 120 136515448594 = iter 120 1228639037345 := by
  decide +kernel
/-- Cell 17 at j = 1808: u = 224419 + 1808*262144 = 474180771, B = 273128124178, arrivals 230/249. -/
theorem cell17_arrivals :
    iter 230 273128124178 = 1 ∧ iter 249 2458153117601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273128124178 ↔ P 2458153117601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 273128124178 ≠ iter k 2458153117601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1808: u = 93347 + 1808*524288 = 948006051, B = 546051485458, arrivals 239/174. -/
theorem cell18_arrivals :
    iter 239 546051485458 = 1 ∧ iter 174 4914463369121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546051485458 ↔ P 4914463369121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 546051485458 ≠ iter k 4914463369121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1808: u = 409824419 + 1808*452984832 = 819406400675, B = 471978086788882, arrivals 255/255. -/
theorem cell28_arrivals :
    iter 255 471978086788882 = 1 ∧ iter 255 4247802781099937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471978086788882 ↔ P 4247802781099937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 166304727083. -/
theorem cell28_meet : iter 40 471978086788882 = iter 40 4247802781099937 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1808: [3, 4, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16668946 ≠ iter k 150020513 ∧
    iter k 33336082 ≠ iter k 300024737 ∧
    iter k 273128124178 ≠ iter k 2458153117601 ∧
    iter k 546051485458 ≠ iter k 4914463369121 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1808
