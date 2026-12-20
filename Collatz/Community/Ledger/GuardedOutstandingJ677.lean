set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 677.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 677, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 677 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 677.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ677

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










/-- Cell 0 at j = 677: u = 0 + 677*2 = 1354, B = 779986, arrivals 118/118. -/
theorem cell0_arrivals :
    iter 118 779986 = 1 ∧ iter 118 7019873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779986 ↔ P 7019873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 1982. -/
theorem cell0_meet : iter 53 779986 = iter 53 7019873 := by
  decide +kernel
/-- Cell 1 at j = 677: u = 1 + 677*4 = 2709, B = 1560466, arrivals 70/89. -/
theorem cell1_arrivals :
    iter 70 1560466 = 1 ∧ iter 89 14044193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1560466 ↔ P 14044193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1560466 ≠ iter k 14044193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 677: u = 7 + 677*8 = 5423, B = 3123730, arrivals 90/90. -/
theorem cell2_arrivals :
    iter 90 3123730 = 1 ∧ iter 90 28113569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3123730 ↔ P 28113569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 11. -/
theorem cell2_meet : iter 80 3123730 = iter 80 28113569 := by
  decide +kernel
/-- Cell 3 at j = 677: u = 11 + 677*16 = 10843, B = 6245650, arrivals 72/72. -/
theorem cell3_arrivals :
    iter 72 6245650 = 1 ∧ iter 72 56210849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6245650 ↔ P 56210849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 197840. -/
theorem cell3_meet : iter 24 6245650 = iter 24 56210849 := by
  decide +kernel
/-- Cell 4 at j = 677: u = 19 + 677*32 = 21683, B = 12489490, arrivals 138/138. -/
theorem cell4_arrivals :
    iter 138 12489490 = 1 ∧ iter 138 112405409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12489490 ↔ P 112405409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 35687. -/
theorem cell4_meet : iter 56 12489490 = iter 56 112405409 := by
  decide +kernel
/-- Cell 5 at j = 677: u = 3 + 677*64 = 43331, B = 24958738, arrivals 223/223. -/
theorem cell5_arrivals :
    iter 223 24958738 = 1 ∧ iter 223 224628641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24958738 ↔ P 224628641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 1266392. -/
theorem cell5_meet : iter 36 24958738 = iter 36 224628641 := by
  decide +kernel
/-- Cell 6 at j = 677: u = 99 + 677*128 = 86755, B = 49970962, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 49970962 = 1 ∧ iter 132 449738657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49970962 ↔ P 449738657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 6331592. -/
theorem cell6_meet : iter 22 49970962 = iter 22 449738657 := by
  decide +kernel
/-- Cell 7 at j = 677: u = 35 + 677*256 = 173347, B = 99847954, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 99847954 = 1 ∧ iter 125 898631585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99847954 ↔ P 898631585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 60, value 1982. -/
theorem cell7_meet : iter 60 99847954 = iter 60 898631585 := by
  decide +kernel
/-- Cell 8 at j = 677: u = 419 + 677*512 = 347043, B = 199896850, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 199896850 = 1 ∧ iter 110 1799071649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199896850 ↔ P 1799071649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 32055770. -/
theorem cell8_meet : iter 28 199896850 = iter 28 1799071649 := by
  decide +kernel
/-- Cell 9 at j = 677: u = 675 + 677*1024 = 693923, B = 399699730, arrivals 162/127. -/
theorem cell9_arrivals :
    iter 162 399699730 = 1 ∧ iter 127 3597297569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399699730 ↔ P 3597297569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 399699730 ≠ iter k 3597297569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 677: u = 163 + 677*2048 = 1386659, B = 798715666, arrivals 266/166. -/
theorem cell10_arrivals :
    iter 266 798715666 = 1 ∧ iter 166 7188440993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798715666 ↔ P 7188440993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 265, value 2. -/
theorem cell10_meet : iter 265 798715666 = iter 265 7188440993 := by
  decide +kernel
/-- Cell 11 at j = 677: u = 1187 + 677*4096 = 2774179, B = 1597927186, arrivals 129/145. -/
theorem cell11_arrivals :
    iter 129 1597927186 = 1 ∧ iter 145 14381344673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1597927186 ↔ P 14381344673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 1597927186 = iter 144 14381344673 := by
  decide +kernel
/-- Cell 12 at j = 677: u = 7331 + 677*8192 = 5553315, B = 3198709522, arrivals 81/100. -/
theorem cell12_arrivals :
    iter 81 3198709522 = 1 ∧ iter 100 28788385697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3198709522 ↔ P 28788385697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3198709522 ≠ iter k 28788385697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 677: u = 3235 + 677*16384 = 11095203, B = 6390837010, arrivals 147/104. -/
theorem cell13_arrivals :
    iter 147 6390837010 = 1 ∧ iter 104 57517533089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6390837010 ↔ P 57517533089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6390837010 ≠ iter k 57517533089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 677: u = 11427 + 677*32768 = 22195363, B = 12784529170, arrivals 132/102. -/
theorem cell14_arrivals :
    iter 132 12784529170 = 1 ∧ iter 102 115060762529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12784529170 ↔ P 115060762529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 131, value 2. -/
theorem cell14_meet : iter 131 12784529170 = iter 131 115060762529 := by
  decide +kernel
/-- Cell 16 at j = 677: u = 27811 + 677*131072 = 88763555, B = 51127807762, arrivals 207/104. -/
theorem cell16_arrivals :
    iter 207 51127807762 = 1 ∧ iter 104 460150269857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51127807762 ↔ P 460150269857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 51127807762 ≠ iter k 460150269857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 677: u = 224419 + 677*262144 = 177695907, B = 102352842514, arrivals 135/311. -/
theorem cell17_arrivals :
    iter 135 102352842514 = 1 ∧ iter 311 921175582625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102352842514 ↔ P 921175582625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 310, value 2. -/
theorem cell17_meet : iter 310 102352842514 = iter 310 921175582625 := by
  decide +kernel
/-- Cell 18 at j = 677: u = 93347 + 677*524288 = 355036323, B = 204500922130, arrivals 209/209. -/
theorem cell18_arrivals :
    iter 209 204500922130 = 1 ∧ iter 209 1840508299169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204500922130 ↔ P 1840508299169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 129, value 3098. -/
theorem cell18_meet : iter 129 204500922130 = iter 129 1840508299169 := by
  decide +kernel
/-- Cell 28 at j = 677: u = 409824419 + 677*452984832 = 307080555683, B = 176878400073490, arrivals 260/233. -/
theorem cell28_arrivals :
    iter 260 176878400073490 = 1 ∧ iter 233 1591905600661409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176878400073490 ↔ P 1591905600661409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 176878400073490 ≠ iter k 1591905600661409 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 677: [1, 9, 12, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1560466 ≠ iter k 14044193 ∧
    iter k 399699730 ≠ iter k 3597297569 ∧
    iter k 3198709522 ≠ iter k 28788385697 ∧
    iter k 6390837010 ≠ iter k 57517533089 ∧
    iter k 51127807762 ≠ iter k 460150269857 ∧
    iter k 176878400073490 ≠ iter k 1591905600661409 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ677
