set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2903.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2903, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2903 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2903.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2903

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










/-- Cell 0 at j = 2903: u = 0 + 2903*2 = 5806, B = 3344338, arrivals 125/182. -/
theorem cell0_arrivals :
    iter 125 3344338 = 1 ∧ iter 182 30099041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3344338 ↔ P 30099041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3344338 ≠ iter k 30099041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2903: u = 1 + 2903*4 = 11613, B = 6689170, arrivals 80/118. -/
theorem cell1_arrivals :
    iter 80 6689170 = 1 ∧ iter 118 60202529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6689170 ↔ P 60202529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6689170 = iter 117 60202529 := by
  decide +kernel
/-- Cell 2 at j = 2903: u = 7 + 2903*8 = 23231, B = 13381138, arrivals 111/65. -/
theorem cell2_arrivals :
    iter 111 13381138 = 1 ∧ iter 65 120430241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13381138 ↔ P 120430241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 13381138 = iter 110 120430241 := by
  decide +kernel
/-- Cell 3 at j = 2903: u = 11 + 2903*16 = 46459, B = 26760466, arrivals 185/185. -/
theorem cell3_arrivals :
    iter 185 26760466 = 1 ∧ iter 185 240844193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26760466 ↔ P 240844193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 119, value 47. -/
theorem cell3_meet : iter 119 26760466 = iter 119 240844193 := by
  decide +kernel
/-- Cell 4 at j = 2903: u = 19 + 2903*32 = 92915, B = 53519122, arrivals 129/167. -/
theorem cell4_arrivals :
    iter 129 53519122 = 1 ∧ iter 167 481672097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53519122 ↔ P 481672097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 53519122 = iter 166 481672097 := by
  decide +kernel
/-- Cell 5 at j = 2903: u = 3 + 2903*64 = 185795, B = 107018002, arrivals 187/122. -/
theorem cell5_arrivals :
    iter 187 107018002 = 1 ∧ iter 122 963162017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107018002 ↔ P 963162017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 107018002 ≠ iter k 963162017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2903: u = 99 + 2903*128 = 371683, B = 214089490, arrivals 115/142. -/
theorem cell6_arrivals :
    iter 115 214089490 = 1 ∧ iter 142 1926805409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214089490 ↔ P 1926805409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 214089490 ≠ iter k 1926805409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2903: u = 35 + 2903*256 = 743203, B = 428085010, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 428085010 = 1 ∧ iter 116 3852765089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428085010 ↔ P 3852765089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 49, value 214769. -/
theorem cell7_meet : iter 49 428085010 = iter 49 3852765089 := by
  decide +kernel
/-- Cell 8 at j = 2903: u = 419 + 2903*512 = 1486755, B = 856370962, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 856370962 = 1 ∧ iter 117 7707338657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856370962 ↔ P 7707338657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 88, value 911. -/
theorem cell8_meet : iter 88 856370962 = iter 88 7707338657 := by
  decide +kernel
/-- Cell 9 at j = 2903: u = 675 + 2903*1024 = 2973347, B = 1712647954, arrivals 164/191. -/
theorem cell9_arrivals :
    iter 164 1712647954 = 1 ∧ iter 191 15413831585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1712647954 ↔ P 15413831585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1712647954 ≠ iter k 15413831585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2903: u = 163 + 2903*2048 = 5945507, B = 3424612114, arrivals 116/192. -/
theorem cell10_arrivals :
    iter 116 3424612114 = 1 ∧ iter 192 30821509025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3424612114 ↔ P 30821509025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 3424612114 = iter 191 30821509025 := by
  decide +kernel
/-- Cell 11 at j = 2903: u = 1187 + 2903*4096 = 11891875, B = 6849720082, arrivals 193/136. -/
theorem cell11_arrivals :
    iter 193 6849720082 = 1 ∧ iter 136 61647480737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6849720082 ↔ P 61647480737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6849720082 ≠ iter k 61647480737 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2903: u = 7331 + 2903*8192 = 23788707, B = 13702295314, arrivals 194/186. -/
theorem cell12_arrivals :
    iter 194 13702295314 = 1 ∧ iter 186 123320657825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13702295314 ↔ P 123320657825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13702295314 = iter 193 123320657825 := by
  decide +kernel
/-- Cell 13 at j = 2903: u = 3235 + 2903*16384 = 47565987, B = 27398008594, arrivals 195/252. -/
theorem cell13_arrivals :
    iter 195 27398008594 = 1 ∧ iter 252 246582077345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27398008594 ↔ P 246582077345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27398008594 ≠ iter k 246582077345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2903: u = 11427 + 2903*32768 = 95136931, B = 54798872338, arrivals 234/196. -/
theorem cell14_arrivals :
    iter 234 54798872338 = 1 ∧ iter 196 493189851041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54798872338 ↔ P 493189851041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 54798872338 = iter 233 493189851041 := by
  decide +kernel
/-- Cell 16 at j = 2903: u = 27811 + 2903*131072 = 380529827, B = 219185180434, arrivals 198/160. -/
theorem cell16_arrivals :
    iter 198 219185180434 = 1 ∧ iter 160 1972666623905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219185180434 ↔ P 1972666623905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 219185180434 = iter 197 1972666623905 := by
  decide +kernel
/-- Cell 17 at j = 2903: u = 224419 + 2903*262144 = 761228451, B = 438467587858, arrivals 161/161. -/
theorem cell17_arrivals :
    iter 161 438467587858 = 1 ∧ iter 161 3946208290721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438467587858 ↔ P 3946208290721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 110, value 176780. -/
theorem cell17_meet : iter 110 438467587858 = iter 110 3946208290721 := by
  decide +kernel
/-- Cell 18 at j = 2903: u = 93347 + 2903*524288 = 1522101411, B = 876730412818, arrivals 200/238. -/
theorem cell18_arrivals :
    iter 200 876730412818 = 1 ∧ iter 238 7890573715361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876730412818 ↔ P 7890573715361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 237, value 2. -/
theorem cell18_meet : iter 237 876730412818 = iter 237 7890573715361 := by
  decide +kernel
/-- Cell 28 at j = 2903: u = 409824419 + 2903*452984832 = 1315424791715, B = 757684680027922, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 757684680027922 = 1 ∧ iter 251 6819162120251297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757684680027922 ↔ P 6819162120251297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 266975411474. -/
theorem cell28_meet : iter 40 757684680027922 = iter 40 6819162120251297 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2903: [0, 5, 6, 9, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3344338 ≠ iter k 30099041 ∧
    iter k 107018002 ≠ iter k 963162017 ∧
    iter k 214089490 ≠ iter k 1926805409 ∧
    iter k 1712647954 ≠ iter k 15413831585 ∧
    iter k 6849720082 ≠ iter k 61647480737 ∧
    iter k 27398008594 ≠ iter k 246582077345 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2903
