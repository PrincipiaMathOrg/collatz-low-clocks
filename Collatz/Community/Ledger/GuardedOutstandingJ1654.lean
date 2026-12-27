set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1654.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1654, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1654 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1654.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1654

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










/-- Cell 0 at j = 1654: u = 0 + 1654*2 = 3308, B = 1905490, arrivals 102/102. -/
theorem cell0_arrivals :
    iter 102 1905490 = 1 ∧ iter 102 17149409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1905490 ↔ P 17149409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 65, value 2585. -/
theorem cell0_meet : iter 65 1905490 = iter 65 17149409 := by
  decide +kernel
/-- Cell 1 at j = 1654: u = 1 + 1654*4 = 6617, B = 3811474, arrivals 122/122. -/
theorem cell1_arrivals :
    iter 122 3811474 = 1 ∧ iter 122 34303265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3811474 ↔ P 34303265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 286184. -/
theorem cell1_meet : iter 18 3811474 = iter 18 34303265 := by
  decide +kernel
/-- Cell 2 at j = 1654: u = 7 + 1654*8 = 13239, B = 7625746, arrivals 104/161. -/
theorem cell2_arrivals :
    iter 104 7625746 = 1 ∧ iter 161 68631713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7625746 ↔ P 68631713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7625746 ≠ iter k 68631713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1654: u = 11 + 1654*16 = 26475, B = 15249682, arrivals 105/97. -/
theorem cell3_arrivals :
    iter 105 15249682 = 1 ∧ iter 97 137247137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15249682 ↔ P 137247137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 104, value 2. -/
theorem cell3_meet : iter 104 15249682 = iter 104 137247137 := by
  decide +kernel
/-- Cell 4 at j = 1654: u = 19 + 1654*32 = 52947, B = 30497554, arrivals 106/163. -/
theorem cell4_arrivals :
    iter 106 30497554 = 1 ∧ iter 163 274477985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30497554 ↔ P 274477985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30497554 ≠ iter k 274477985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1654: u = 3 + 1654*64 = 105859, B = 60974866, arrivals 145/107. -/
theorem cell5_arrivals :
    iter 145 60974866 = 1 ∧ iter 107 548773793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60974866 ↔ P 548773793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 60974866 = iter 144 548773793 := by
  decide +kernel
/-- Cell 6 at j = 1654: u = 99 + 1654*128 = 211811, B = 122003218, arrivals 146/184. -/
theorem cell6_arrivals :
    iter 146 122003218 = 1 ∧ iter 184 1098028961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122003218 ↔ P 1098028961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 183, value 2. -/
theorem cell6_meet : iter 183 122003218 = iter 183 1098028961 := by
  decide +kernel
/-- Cell 7 at j = 1654: u = 35 + 1654*256 = 423459, B = 243912466, arrivals 166/128. -/
theorem cell7_arrivals :
    iter 166 243912466 = 1 ∧ iter 128 2195212193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243912466 ↔ P 2195212193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 165, value 2. -/
theorem cell7_meet : iter 165 243912466 = iter 165 2195212193 := by
  decide +kernel
/-- Cell 8 at j = 1654: u = 419 + 1654*512 = 847267, B = 488025874, arrivals 148/64. -/
theorem cell8_arrivals :
    iter 148 488025874 = 1 ∧ iter 64 4392232865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488025874 ↔ P 4392232865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 147, value 2. -/
theorem cell8_meet : iter 147 488025874 = iter 147 4392232865 := by
  decide +kernel
/-- Cell 9 at j = 1654: u = 675 + 1654*1024 = 1694371, B = 975957778, arrivals 290/103. -/
theorem cell9_arrivals :
    iter 290 975957778 = 1 ∧ iter 103 8783620001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975957778 ↔ P 8783620001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 975957778 ≠ iter k 8783620001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1654: u = 163 + 1654*2048 = 3387555, B = 1951231762, arrivals 131/177. -/
theorem cell10_arrivals :
    iter 131 1951231762 = 1 ∧ iter 177 17561085857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1951231762 ↔ P 17561085857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 1951231762 = iter 176 17561085857 := by
  decide +kernel
/-- Cell 11 at j = 1654: u = 1187 + 1654*4096 = 6775971, B = 3902959378, arrivals 178/151. -/
theorem cell11_arrivals :
    iter 178 3902959378 = 1 ∧ iter 151 35126634401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3902959378 ↔ P 35126634401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3902959378 ≠ iter k 35126634401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1654: u = 7331 + 1654*8192 = 13556899, B = 7808773906, arrivals 171/152. -/
theorem cell12_arrivals :
    iter 171 7808773906 = 1 ∧ iter 152 70278965153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7808773906 ↔ P 70278965153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7808773906 ≠ iter k 70278965153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1654: u = 3235 + 1654*16384 = 27102371, B = 15610965778, arrivals 180/83. -/
theorem cell13_arrivals :
    iter 180 15610965778 = 1 ∧ iter 83 140498692001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15610965778 ↔ P 140498692001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15610965778 ≠ iter k 140498692001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1654: u = 11427 + 1654*32768 = 54209699, B = 31224786706, arrivals 135/192. -/
theorem cell14_arrivals :
    iter 135 31224786706 = 1 ∧ iter 192 281023080353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31224786706 ↔ P 281023080353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31224786706 ≠ iter k 281023080353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1654: u = 27811 + 1654*131072 = 216820899, B = 124888837906, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 124888837906 = 1 ∧ iter 175 1123999541153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124888837906 ↔ P 1123999541153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 176021768. -/
theorem cell16_meet : iter 38 124888837906 = iter 38 1123999541153 := by
  decide +kernel
/-- Cell 17 at j = 1654: u = 224419 + 1654*262144 = 433810595, B = 249874902802, arrivals 119/157. -/
theorem cell17_arrivals :
    iter 119 249874902802 = 1 ∧ iter 157 2248874125217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249874902802 ↔ P 2248874125217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 249874902802 = iter 156 2248874125217 := by
  decide +kernel
/-- Cell 18 at j = 1654: u = 93347 + 1654*524288 = 867265699, B = 499545042706, arrivals 139/177. -/
theorem cell18_arrivals :
    iter 139 499545042706 = 1 ∧ iter 177 4495905384353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499545042706 ↔ P 4495905384353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 176, value 2. -/
theorem cell18_meet : iter 176 499545042706 = iter 176 4495905384353 := by
  decide +kernel
/-- Cell 28 at j = 1654: u = 409824419 + 1654*452984832 = 749646736547, B = 431796520251154, arrivals 247/163. -/
theorem cell28_arrivals :
    iter 247 431796520251154 = 1 ∧ iter 163 3886168682260385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431796520251154 ↔ P 3886168682260385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 431796520251154 = iter 246 3886168682260385 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1654: [2, 4, 9, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7625746 ≠ iter k 68631713 ∧
    iter k 30497554 ≠ iter k 274477985 ∧
    iter k 975957778 ≠ iter k 8783620001 ∧
    iter k 3902959378 ≠ iter k 35126634401 ∧
    iter k 7808773906 ≠ iter k 70278965153 ∧
    iter k 15610965778 ≠ iter k 140498692001 ∧
    iter k 31224786706 ≠ iter k 281023080353 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1654
