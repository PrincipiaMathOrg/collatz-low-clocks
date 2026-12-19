set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 411.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 411, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 411 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 411.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ411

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










/-- Cell 0 at j = 411: u = 0 + 411*2 = 822, B = 473554, arrivals 138/68. -/
theorem cell0_arrivals :
    iter 138 473554 = 1 ∧ iter 68 4261985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473554 ↔ P 4261985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 473554 = iter 137 4261985 := by
  decide +kernel
/-- Cell 1 at j = 411: u = 1 + 411*4 = 1645, B = 947602, arrivals 55/139. -/
theorem cell1_arrivals :
    iter 55 947602 = 1 ∧ iter 139 8528417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947602 ↔ P 8528417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 947602 = iter 138 8528417 := by
  decide +kernel
/-- Cell 2 at j = 411: u = 7 + 411*8 = 3295, B = 1898002, arrivals 105/178. -/
theorem cell2_arrivals :
    iter 105 1898002 = 1 ∧ iter 178 17082017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1898002 ↔ P 17082017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1898002 ≠ iter k 17082017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 411: u = 11 + 411*16 = 6587, B = 3794194, arrivals 71/141. -/
theorem cell3_arrivals :
    iter 71 3794194 = 1 ∧ iter 141 34147745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3794194 ↔ P 34147745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 3794194 = iter 140 34147745 := by
  decide +kernel
/-- Cell 4 at j = 411: u = 19 + 411*32 = 13171, B = 7586578, arrivals 104/245. -/
theorem cell4_arrivals :
    iter 104 7586578 = 1 ∧ iter 245 68279201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7586578 ↔ P 68279201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7586578 ≠ iter k 68279201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 411: u = 3 + 411*64 = 26307, B = 15152914, arrivals 73/157. -/
theorem cell5_arrivals :
    iter 73 15152914 = 1 ∧ iter 157 136376225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15152914 ↔ P 136376225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 15152914 = iter 156 136376225 := by
  decide +kernel
/-- Cell 6 at j = 411: u = 99 + 411*128 = 52707, B = 30359314, arrivals 174/106. -/
theorem cell6_arrivals :
    iter 174 30359314 = 1 ∧ iter 106 273233825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30359314 ↔ P 273233825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 30359314 = iter 173 273233825 := by
  decide +kernel
/-- Cell 7 at j = 411: u = 35 + 411*256 = 105251, B = 60624658, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 60624658 = 1 ∧ iter 91 545621921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60624658 ↔ P 545621921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 155549828. -/
theorem cell7_meet : iter 24 60624658 = iter 24 545621921 := by
  decide +kernel
/-- Cell 8 at j = 411: u = 419 + 411*512 = 210851, B = 121450258, arrivals 92/184. -/
theorem cell8_arrivals :
    iter 92 121450258 = 1 ∧ iter 184 1093052321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121450258 ↔ P 1093052321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 183, value 2. -/
theorem cell8_meet : iter 183 121450258 = iter 183 1093052321 := by
  decide +kernel
/-- Cell 9 at j = 411: u = 675 + 411*1024 = 421539, B = 242806546, arrivals 77/193. -/
theorem cell9_arrivals :
    iter 77 242806546 = 1 ∧ iter 193 2185258913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242806546 ↔ P 2185258913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 242806546 = iter 192 2185258913 := by
  decide +kernel
/-- Cell 10 at j = 411: u = 163 + 411*2048 = 841891, B = 484929298, arrivals 78/113. -/
theorem cell10_arrivals :
    iter 78 484929298 = 1 ∧ iter 113 4364363681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484929298 ↔ P 4364363681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 484929298 ≠ iter k 4364363681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 411: u = 1187 + 411*4096 = 1684643, B = 970354450, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 970354450 = 1 ∧ iter 149 8733190049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970354450 ↔ P 8733190049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 35051231. -/
theorem cell11_meet : iter 46 970354450 = iter 46 8733190049 := by
  decide +kernel
/-- Cell 12 at j = 411: u = 7331 + 411*8192 = 3374243, B = 1943564050, arrivals 150/80. -/
theorem cell12_arrivals :
    iter 150 1943564050 = 1 ∧ iter 80 17492076449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1943564050 ↔ P 17492076449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 1943564050 = iter 149 17492076449 := by
  decide +kernel
/-- Cell 13 at j = 411: u = 3235 + 411*16384 = 6737059, B = 3880546066, arrivals 113/113. -/
theorem cell13_arrivals :
    iter 113 3880546066 = 1 ∧ iter 113 34924914593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3880546066 ↔ P 34924914593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 16408046. -/
theorem cell13_meet : iter 38 3880546066 = iter 38 34924914593 := by
  decide +kernel
/-- Cell 14 at j = 411: u = 11427 + 411*32768 = 13479075, B = 7763947282, arrivals 114/182. -/
theorem cell14_arrivals :
    iter 114 7763947282 = 1 ∧ iter 182 69875525537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7763947282 ↔ P 69875525537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 7763947282 = iter 181 69875525537 := by
  decide +kernel
/-- Cell 16 at j = 411: u = 27811 + 411*131072 = 53898403, B = 31045480210, arrivals 100/100. -/
theorem cell16_arrivals :
    iter 100 31045480210 = 1 ∧ iter 100 279409321889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31045480210 ↔ P 279409321889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 61462973. -/
theorem cell16_meet : iter 28 31045480210 = iter 28 279409321889 := by
  decide +kernel
/-- Cell 17 at j = 411: u = 224419 + 411*262144 = 107965603, B = 62188187410, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 62188187410 = 1 ∧ iter 155 559693686689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62188187410 ↔ P 559693686689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 145, value 11. -/
theorem cell17_meet : iter 145 62188187410 = iter 145 559693686689 := by
  decide +kernel
/-- Cell 18 at j = 411: u = 93347 + 411*524288 = 215575715, B = 124171611922, arrivals 102/186. -/
theorem cell18_arrivals :
    iter 102 124171611922 = 1 ∧ iter 186 1117544507297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124171611922 ↔ P 1117544507297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 124171611922 = iter 185 1117544507297 := by
  decide +kernel
/-- Cell 28 at j = 411: u = 409824419 + 411*452984832 = 186586590371, B = 107473876053778, arrivals 161/191. -/
theorem cell28_arrivals :
    iter 161 107473876053778 = 1 ∧ iter 191 967264884484001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107473876053778 ↔ P 967264884484001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 2. -/
theorem cell28_meet : iter 190 107473876053778 = iter 190 967264884484001 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 411: [2, 4, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1898002 ≠ iter k 17082017 ∧
    iter k 7586578 ≠ iter k 68279201 ∧
    iter k 484929298 ≠ iter k 4364363681 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ411
