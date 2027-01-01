set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3136.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3136, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3136 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3136.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3136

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










/-- Cell 0 at j = 3136: u = 0 + 3136*2 = 6272, B = 3612754, arrivals 63/95. -/
theorem cell0_arrivals :
    iter 63 3612754 = 1 ∧ iter 95 32514785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3612754 ↔ P 32514785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 94, value 2. -/
theorem cell0_meet : iter 94 3612754 = iter 94 32514785 := by
  decide +kernel
/-- Cell 1 at j = 3136: u = 1 + 3136*4 = 12545, B = 7226002, arrivals 80/99. -/
theorem cell1_arrivals :
    iter 80 7226002 = 1 ∧ iter 99 65034017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7226002 ↔ P 65034017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7226002 ≠ iter k 65034017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3136: u = 7 + 3136*8 = 25095, B = 14454802, arrivals 65/135. -/
theorem cell2_arrivals :
    iter 65 14454802 = 1 ∧ iter 135 130093217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14454802 ↔ P 130093217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14454802 = iter 134 130093217 := by
  decide +kernel
/-- Cell 3 at j = 3136: u = 11 + 3136*16 = 50187, B = 28907794, arrivals 155/155. -/
theorem cell3_arrivals :
    iter 155 28907794 = 1 ∧ iter 155 260170145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28907794 ↔ P 260170145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 1738388. -/
theorem cell3_meet : iter 31 28907794 = iter 31 260170145 := by
  decide +kernel
/-- Cell 4 at j = 3136: u = 19 + 3136*32 = 100371, B = 57813778, arrivals 156/99. -/
theorem cell4_arrivals :
    iter 156 57813778 = 1 ∧ iter 99 520324001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57813778 ↔ P 520324001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57813778 ≠ iter k 520324001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3136: u = 3 + 3136*64 = 200707, B = 115607314, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 115607314 = 1 ∧ iter 100 1040465825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115607314 ↔ P 1040465825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 13020509. -/
theorem cell5_meet : iter 19 115607314 = iter 19 1040465825 := by
  decide +kernel
/-- Cell 6 at j = 3136: u = 99 + 3136*128 = 401507, B = 231268114, arrivals 69/166. -/
theorem cell6_arrivals :
    iter 69 231268114 = 1 ∧ iter 166 2081413025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231268114 ↔ P 2081413025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 231268114 ≠ iter k 2081413025 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3136: u = 35 + 3136*256 = 802851, B = 462442258, arrivals 300/300. -/
theorem cell7_arrivals :
    iter 300 462442258 = 1 ∧ iter 300 4161980321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462442258 ↔ P 4161980321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46296443. -/
theorem cell7_meet : iter 16 462442258 = iter 16 4161980321 := by
  decide +kernel
/-- Cell 8 at j = 3136: u = 419 + 3136*512 = 1606051, B = 925085458, arrivals 71/71. -/
theorem cell8_arrivals :
    iter 71 925085458 = 1 ∧ iter 71 8325769121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925085458 ↔ P 8325769121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 69459752. -/
theorem cell8_meet : iter 18 925085458 = iter 18 8325769121 := by
  decide +kernel
/-- Cell 9 at j = 3136: u = 675 + 3136*1024 = 3211939, B = 1850076946, arrivals 88/172. -/
theorem cell9_arrivals :
    iter 88 1850076946 = 1 ∧ iter 172 16650692513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1850076946 ↔ P 16650692513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 171, value 2. -/
theorem cell9_meet : iter 171 1850076946 = iter 171 16650692513 := by
  decide +kernel
/-- Cell 10 at j = 3136: u = 163 + 3136*2048 = 6422691, B = 3699470098, arrivals 135/170. -/
theorem cell10_arrivals :
    iter 135 3699470098 = 1 ∧ iter 170 33295230881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3699470098 ↔ P 33295230881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3699470098 ≠ iter k 33295230881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3136: u = 1187 + 3136*4096 = 12846243, B = 7399436050, arrivals 109/201. -/
theorem cell11_arrivals :
    iter 109 7399436050 = 1 ∧ iter 201 66594924449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7399436050 ↔ P 66594924449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 7399436050 = iter 200 66594924449 := by
  decide +kernel
/-- Cell 12 at j = 3136: u = 7331 + 3136*8192 = 25697443, B = 14801727250, arrivals 145/172. -/
theorem cell12_arrivals :
    iter 145 14801727250 = 1 ∧ iter 172 133215545249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14801727250 ↔ P 133215545249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14801727250 ≠ iter k 133215545249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3136: u = 3235 + 3136*16384 = 51383459, B = 29596872466, arrivals 138/192. -/
theorem cell13_arrivals :
    iter 138 29596872466 = 1 ∧ iter 192 266371852193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29596872466 ↔ P 266371852193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 29596872466 = iter 191 266371852193 := by
  decide +kernel
/-- Cell 14 at j = 3136: u = 11427 + 3136*32768 = 102771875, B = 59196600082, arrivals 223/147. -/
theorem cell14_arrivals :
    iter 223 59196600082 = 1 ∧ iter 147 532769400737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59196600082 ↔ P 532769400737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 222, value 2. -/
theorem cell14_meet : iter 222 59196600082 = iter 222 532769400737 := by
  decide +kernel
/-- Cell 16 at j = 3136: u = 27811 + 3136*131072 = 411069603, B = 236776091410, arrivals 206/195. -/
theorem cell16_arrivals :
    iter 206 236776091410 = 1 ∧ iter 195 2130984822689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236776091410 ↔ P 2130984822689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 236776091410 ≠ iter k 2130984822689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3136: u = 224419 + 3136*262144 = 822308003, B = 473649409810, arrivals 177/177. -/
theorem cell17_arrivals :
    iter 177 473649409810 = 1 ∧ iter 177 4262844688289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473649409810 ↔ P 4262844688289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 89, value 27911. -/
theorem cell17_meet : iter 89 473649409810 = iter 89 4262844688289 := by
  decide +kernel
/-- Cell 18 at j = 3136: u = 93347 + 3136*524288 = 1644260515, B = 947094056722, arrivals 116/235. -/
theorem cell18_arrivals :
    iter 116 947094056722 = 1 ∧ iter 235 8523846510497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947094056722 ↔ P 8523846510497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 947094056722 ≠ iter k 8523846510497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3136: u = 409824419 + 3136*452984832 = 1420970257571, B = 818478868360978, arrivals 202/251. -/
theorem cell28_arrivals :
    iter 202 818478868360978 = 1 ∧ iter 251 7366309815248801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818478868360978 ↔ P 7366309815248801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 818478868360978 ≠ iter k 7366309815248801 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3136: [1, 4, 6, 10, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7226002 ≠ iter k 65034017 ∧
    iter k 57813778 ≠ iter k 520324001 ∧
    iter k 231268114 ≠ iter k 2081413025 ∧
    iter k 3699470098 ≠ iter k 33295230881 ∧
    iter k 14801727250 ≠ iter k 133215545249 ∧
    iter k 236776091410 ≠ iter k 2130984822689 ∧
    iter k 947094056722 ≠ iter k 8523846510497 ∧
    iter k 818478868360978 ≠ iter k 7366309815248801 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3136
