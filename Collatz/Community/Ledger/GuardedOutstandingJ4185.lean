set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4185.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4185, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4185 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4185.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4185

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










/-- Cell 0 at j = 4185: u = 0 + 4185*2 = 8370, B = 4821202, arrivals 65/135. -/
theorem cell0_arrivals :
    iter 65 4821202 = 1 ∧ iter 135 43390817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4821202 ↔ P 43390817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 4821202 = iter 134 43390817 := by
  decide +kernel
/-- Cell 1 at j = 4185: u = 1 + 4185*4 = 16741, B = 9642898, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 9642898 = 1 ∧ iter 82 86786081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9642898 ↔ P 86786081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 6041. -/
theorem cell1_meet : iter 36 9642898 = iter 36 86786081 := by
  decide +kernel
/-- Cell 2 at j = 4185: u = 7 + 4185*8 = 33487, B = 19288594, arrivals 137/83. -/
theorem cell2_arrivals :
    iter 137 19288594 = 1 ∧ iter 83 173597345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19288594 ↔ P 173597345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 19288594 = iter 136 173597345 := by
  decide +kernel
/-- Cell 3 at j = 4185: u = 11 + 4185*16 = 66971, B = 38575378, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 38575378 = 1 ∧ iter 92 347178401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38575378 ↔ P 347178401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 1159877. -/
theorem cell3_meet : iter 32 38575378 = iter 32 347178401 := by
  decide +kernel
/-- Cell 4 at j = 4185: u = 19 + 4185*32 = 133939, B = 77148946, arrivals 85/177. -/
theorem cell4_arrivals :
    iter 85 77148946 = 1 ∧ iter 177 694340513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77148946 ↔ P 694340513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 77148946 = iter 176 694340513 := by
  decide +kernel
/-- Cell 5 at j = 4185: u = 3 + 4185*64 = 267843, B = 154277650, arrivals 140/86. -/
theorem cell5_arrivals :
    iter 140 154277650 = 1 ∧ iter 86 1388498849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154277650 ↔ P 1388498849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 154277650 = iter 139 1388498849 := by
  decide +kernel
/-- Cell 6 at j = 4185: u = 99 + 4185*128 = 535779, B = 308608786, arrivals 95/103. -/
theorem cell6_arrivals :
    iter 95 308608786 = 1 ∧ iter 103 2777479073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308608786 ↔ P 2777479073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 102, value 2. -/
theorem cell6_meet : iter 102 308608786 = iter 102 2777479073 := by
  decide +kernel
/-- Cell 7 at j = 4185: u = 35 + 4185*256 = 1071395, B = 617123602, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 617123602 = 1 ∧ iter 96 5554112417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617123602 ↔ P 5554112417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 92673065. -/
theorem cell7_meet : iter 17 617123602 = iter 17 5554112417 := by
  decide +kernel
/-- Cell 8 at j = 4185: u = 419 + 4185*512 = 2143139, B = 1234448146, arrivals 143/181. -/
theorem cell8_arrivals :
    iter 143 1234448146 = 1 ∧ iter 181 11110033313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234448146 ↔ P 11110033313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 1234448146 = iter 180 11110033313 := by
  decide +kernel
/-- Cell 9 at j = 4185: u = 675 + 4185*1024 = 4286115, B = 2468802322, arrivals 106/163. -/
theorem cell9_arrivals :
    iter 106 2468802322 = 1 ∧ iter 163 22219220897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2468802322 ↔ P 22219220897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2468802322 ≠ iter k 22219220897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4185: u = 163 + 4185*2048 = 8571043, B = 4936920850, arrivals 107/145. -/
theorem cell10_arrivals :
    iter 107 4936920850 = 1 ∧ iter 145 44432287649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4936920850 ↔ P 44432287649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 4936920850 = iter 144 44432287649 := by
  decide +kernel
/-- Cell 11 at j = 4185: u = 1187 + 4185*4096 = 17142947, B = 9874337554, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9874337554 = 1 ∧ iter 176 88869037985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9874337554 ↔ P 88869037985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 351880868. -/
theorem cell11_meet : iter 27 9874337554 = iter 27 88869037985 := by
  decide +kernel
/-- Cell 12 at j = 4185: u = 7331 + 4185*8192 = 34290851, B = 19751530258, arrivals 147/196. -/
theorem cell12_arrivals :
    iter 147 19751530258 = 1 ∧ iter 196 177763772321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19751530258 ↔ P 177763772321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19751530258 ≠ iter k 177763772321 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4185: u = 3235 + 4185*16384 = 68570275, B = 39496478482, arrivals 148/197. -/
theorem cell13_arrivals :
    iter 148 39496478482 = 1 ∧ iter 197 355468306337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39496478482 ↔ P 355468306337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39496478482 ≠ iter k 355468306337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4185: u = 11427 + 4185*32768 = 137145507, B = 78995812114, arrivals 179/179. -/
theorem cell14_arrivals :
    iter 179 78995812114 = 1 ∧ iter 179 710962309025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78995812114 ↔ P 710962309025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 65, value 3967661. -/
theorem cell14_meet : iter 65 78995812114 = iter 65 710962309025 := by
  decide +kernel
/-- Cell 16 at j = 4185: u = 27811 + 4185*131072 = 548564131, B = 315972939538, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 315972939538 = 1 ∧ iter 181 2843756455841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315972939538 ↔ P 2843756455841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 55667621. -/
theorem cell16_meet : iter 41 315972939538 = iter 41 2843756455841 := by
  decide +kernel
/-- Cell 17 at j = 4185: u = 224419 + 4185*262144 = 1097297059, B = 632043106066, arrivals 190/239. -/
theorem cell17_arrivals :
    iter 190 632043106066 = 1 ∧ iter 239 5688387954593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632043106066 ↔ P 5688387954593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 632043106066 ≠ iter k 5688387954593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4185: u = 93347 + 4185*524288 = 2194238627, B = 1263881449234, arrivals 210/210. -/
theorem cell18_arrivals :
    iter 210 1263881449234 = 1 ∧ iter 210 11374933043105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1263881449234 ↔ P 11374933043105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 83, value 4766375. -/
theorem cell18_meet : iter 83 1263881449234 = iter 83 11374933043105 := by
  decide +kernel
/-- Cell 28 at j = 4185: u = 409824419 + 4185*452984832 = 1896151346339, B = 1092183175491346, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 1092183175491346 = 1 ∧ iter 207 9829648579422113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092183175491346 ↔ P 9829648579422113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 228052301276. -/
theorem cell28_meet : iter 36 1092183175491346 = iter 36 9829648579422113 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4185: [9, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2468802322 ≠ iter k 22219220897 ∧
    iter k 19751530258 ≠ iter k 177763772321 ∧
    iter k 39496478482 ≠ iter k 355468306337 ∧
    iter k 632043106066 ≠ iter k 5688387954593 :=
  ⟨cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4185
