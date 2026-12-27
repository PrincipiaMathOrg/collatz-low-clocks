set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1764.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1764, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1764 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1764.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1764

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










/-- Cell 0 at j = 1764: u = 0 + 1764*2 = 3528, B = 2032210, arrivals 121/121. -/
theorem cell0_arrivals :
    iter 121 2032210 = 1 ∧ iter 121 18289889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2032210 ↔ P 18289889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 116003. -/
theorem cell0_meet : iter 39 2032210 = iter 39 18289889 := by
  decide +kernel
/-- Cell 1 at j = 1764: u = 1 + 1764*4 = 7057, B = 4064914, arrivals 60/149. -/
theorem cell1_arrivals :
    iter 60 4064914 = 1 ∧ iter 149 36584225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4064914 ↔ P 36584225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4064914 ≠ iter k 36584225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1764: u = 7 + 1764*8 = 14119, B = 8132626, arrivals 61/150. -/
theorem cell2_arrivals :
    iter 61 8132626 = 1 ∧ iter 150 73193633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8132626 ↔ P 73193633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8132626 ≠ iter k 73193633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1764: u = 11 + 1764*16 = 28235, B = 16263442, arrivals 178/162. -/
theorem cell3_arrivals :
    iter 178 16263442 = 1 ∧ iter 162 146370977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16263442 ↔ P 146370977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 177, value 2. -/
theorem cell3_meet : iter 177 16263442 = iter 177 146370977 := by
  decide +kernel
/-- Cell 4 at j = 1764: u = 19 + 1764*32 = 56467, B = 32525074, arrivals 63/63. -/
theorem cell4_arrivals :
    iter 63 32525074 = 1 ∧ iter 63 292725665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32525074 ↔ P 292725665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 1221068. -/
theorem cell4_meet : iter 19 32525074 = iter 19 292725665 := by
  decide +kernel
/-- Cell 5 at j = 1764: u = 3 + 1764*64 = 112899, B = 65029906, arrivals 237/126. -/
theorem cell5_arrivals :
    iter 237 65029906 = 1 ∧ iter 126 585269153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65029906 ↔ P 585269153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 65029906 ≠ iter k 585269153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1764: u = 99 + 1764*128 = 225891, B = 130113298, arrivals 135/154. -/
theorem cell6_arrivals :
    iter 135 130113298 = 1 ∧ iter 154 1171019681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130113298 ↔ P 1171019681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 130113298 ≠ iter k 1171019681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1764: u = 35 + 1764*256 = 451619, B = 260132626, arrivals 66/66. -/
theorem cell7_arrivals :
    iter 66 260132626 = 1 ∧ iter 66 2341193633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260132626 ↔ P 2341193633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26042636. -/
theorem cell7_meet : iter 16 260132626 = iter 16 2341193633 := by
  decide +kernel
/-- Cell 8 at j = 1764: u = 419 + 1764*512 = 903587, B = 520466194, arrivals 194/67. -/
theorem cell8_arrivals :
    iter 194 520466194 = 1 ∧ iter 67 4684195745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520466194 ↔ P 4684195745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 520466194 ≠ iter k 4684195745 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1764: u = 675 + 1764*1024 = 1807011, B = 1040838418, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 1040838418 = 1 ∧ iter 138 9367545761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040838418 ↔ P 9367545761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 5215952. -/
theorem cell9_meet : iter 33 1040838418 = iter 33 9367545761 := by
  decide +kernel
/-- Cell 10 at j = 1764: u = 163 + 1764*2048 = 3612835, B = 2080993042, arrivals 69/196. -/
theorem cell10_arrivals :
    iter 69 2080993042 = 1 ∧ iter 196 18728937377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2080993042 ↔ P 18728937377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2080993042 ≠ iter k 18728937377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1764: u = 1187 + 1764*4096 = 7226531, B = 4162481938, arrivals 140/243. -/
theorem cell11_arrivals :
    iter 140 4162481938 = 1 ∧ iter 243 37462337441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4162481938 ↔ P 37462337441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4162481938 ≠ iter k 37462337441 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1764: u = 7331 + 1764*8192 = 14458019, B = 8327819026, arrivals 103/171. -/
theorem cell12_arrivals :
    iter 103 8327819026 = 1 ∧ iter 171 74950371233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8327819026 ↔ P 74950371233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 170, value 2. -/
theorem cell12_meet : iter 170 8327819026 = iter 170 74950371233 := by
  decide +kernel
/-- Cell 13 at j = 1764: u = 3235 + 1764*16384 = 28904611, B = 16649056018, arrivals 107/218. -/
theorem cell13_arrivals :
    iter 107 16649056018 = 1 ∧ iter 218 149841504161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16649056018 ↔ P 149841504161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16649056018 ≠ iter k 149841504161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1764: u = 11427 + 1764*32768 = 57814179, B = 33300967186, arrivals 108/173. -/
theorem cell14_arrivals :
    iter 108 33300967186 = 1 ∧ iter 173 299708704673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33300967186 ↔ P 299708704673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33300967186 ≠ iter k 299708704673 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1764: u = 27811 + 1764*131072 = 231238819, B = 133193559826, arrivals 175/145. -/
theorem cell16_arrivals :
    iter 175 133193559826 = 1 ∧ iter 145 1198742038433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133193559826 ↔ P 1198742038433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 174, value 2. -/
theorem cell16_meet : iter 174 133193559826 = iter 174 1198742038433 := by
  decide +kernel
/-- Cell 17 at j = 1764: u = 224419 + 1764*262144 = 462646435, B = 266484346642, arrivals 108/108. -/
theorem cell17_arrivals :
    iter 108 266484346642 = 1 ∧ iter 108 2398359119777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266484346642 ↔ P 2398359119777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 86, value 173. -/
theorem cell17_meet : iter 86 266484346642 = iter 86 2398359119777 := by
  decide +kernel
/-- Cell 18 at j = 1764: u = 93347 + 1764*524288 = 924937379, B = 532763930386, arrivals 112/204. -/
theorem cell18_arrivals :
    iter 112 532763930386 = 1 ∧ iter 204 4794875373473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532763930386 ↔ P 4794875373473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 532763930386 = iter 203 4794875373473 := by
  decide +kernel
/-- Cell 28 at j = 1764: u = 409824419 + 1764*452984832 = 799475068067, B = 460497639206674, arrivals 152/236. -/
theorem cell28_arrivals :
    iter 152 460497639206674 = 1 ∧ iter 236 4144478752860065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460497639206674 ↔ P 4144478752860065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 460497639206674 = iter 235 4144478752860065 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1764: [1, 2, 5, 6, 8, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4064914 ≠ iter k 36584225 ∧
    iter k 8132626 ≠ iter k 73193633 ∧
    iter k 65029906 ≠ iter k 585269153 ∧
    iter k 130113298 ≠ iter k 1171019681 ∧
    iter k 520466194 ≠ iter k 4684195745 ∧
    iter k 2080993042 ≠ iter k 18728937377 ∧
    iter k 4162481938 ≠ iter k 37462337441 ∧
    iter k 16649056018 ≠ iter k 149841504161 ∧
    iter k 33300967186 ≠ iter k 299708704673 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1764
