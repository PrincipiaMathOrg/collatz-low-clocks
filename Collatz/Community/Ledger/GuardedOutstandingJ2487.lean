set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2487.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2487, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2487 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2487.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2487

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










/-- Cell 0 at j = 2487: u = 0 + 2487*2 = 4974, B = 2865106, arrivals 139/82. -/
theorem cell0_arrivals :
    iter 139 2865106 = 1 ∧ iter 82 25785953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2865106 ↔ P 25785953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2865106 ≠ iter k 25785953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2487: u = 1 + 2487*4 = 9949, B = 5730706, arrivals 56/159. -/
theorem cell1_arrivals :
    iter 56 5730706 = 1 ∧ iter 159 51576353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5730706 ↔ P 51576353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5730706 ≠ iter k 51576353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2487: u = 7 + 2487*8 = 19903, B = 11464210, arrivals 168/198. -/
theorem cell2_arrivals :
    iter 168 11464210 = 1 ∧ iter 198 103177889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11464210 ↔ P 103177889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 197, value 2. -/
theorem cell2_meet : iter 197 11464210 = iter 197 103177889 := by
  decide +kernel
/-- Cell 3 at j = 2487: u = 11 + 2487*16 = 39803, B = 22926610, arrivals 88/88. -/
theorem cell3_arrivals :
    iter 88 22926610 = 1 ∧ iter 88 206339489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22926610 ↔ P 206339489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 436232. -/
theorem cell3_meet : iter 39 22926610 = iter 39 206339489 := by
  decide +kernel
/-- Cell 4 at j = 2487: u = 19 + 2487*32 = 79603, B = 45851410, arrivals 162/108. -/
theorem cell4_arrivals :
    iter 162 45851410 = 1 ∧ iter 108 412662689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45851410 ↔ P 412662689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 45851410 = iter 161 412662689 := by
  decide +kernel
/-- Cell 5 at j = 2487: u = 3 + 2487*64 = 159171, B = 91682578, arrivals 163/106. -/
theorem cell5_arrivals :
    iter 163 91682578 = 1 ∧ iter 106 825143201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91682578 ↔ P 825143201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 91682578 ≠ iter k 825143201 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2487: u = 99 + 2487*128 = 318435, B = 183418642, arrivals 88/91. -/
theorem cell6_arrivals :
    iter 88 183418642 = 1 ∧ iter 91 1650767777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183418642 ↔ P 1650767777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 183418642 ≠ iter k 1650767777 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2487: u = 35 + 2487*256 = 636707, B = 366743314, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 366743314 = 1 ∧ iter 111 3300689825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366743314 ↔ P 3300689825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 60, value 65495. -/
theorem cell7_meet : iter 60 366743314 = iter 60 3300689825 := by
  decide +kernel
/-- Cell 8 at j = 2487: u = 419 + 2487*512 = 1273763, B = 733687570, arrivals 204/93. -/
theorem cell8_arrivals :
    iter 204 733687570 = 1 ∧ iter 93 6603188129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733687570 ↔ P 6603188129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 733687570 ≠ iter k 6603188129 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2487: u = 675 + 2487*1024 = 2547363, B = 1467281170, arrivals 186/140. -/
theorem cell9_arrivals :
    iter 186 1467281170 = 1 ∧ iter 140 13205530529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1467281170 ↔ P 13205530529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 185, value 2. -/
theorem cell9_meet : iter 185 1467281170 = iter 185 13205530529 := by
  decide +kernel
/-- Cell 10 at j = 2487: u = 163 + 2487*2048 = 5093539, B = 2933878546, arrivals 149/187. -/
theorem cell10_arrivals :
    iter 149 2933878546 = 1 ∧ iter 187 26404906913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2933878546 ↔ P 26404906913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 2933878546 = iter 186 26404906913 := by
  decide +kernel
/-- Cell 11 at j = 2487: u = 1187 + 2487*4096 = 10187939, B = 5868252946, arrivals 207/150. -/
theorem cell11_arrivals :
    iter 207 5868252946 = 1 ∧ iter 150 52814276513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5868252946 ↔ P 52814276513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5868252946 ≠ iter k 52814276513 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2487: u = 7331 + 2487*8192 = 20380835, B = 11739361042, arrivals 208/235. -/
theorem cell12_arrivals :
    iter 208 11739361042 = 1 ∧ iter 235 105654249377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11739361042 ↔ P 105654249377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11739361042 ≠ iter k 105654249377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2487: u = 3235 + 2487*16384 = 40750243, B = 23472140050, arrivals 209/209. -/
theorem cell13_arrivals :
    iter 209 23472140050 = 1 ∧ iter 209 211249260449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23472140050 ↔ P 211249260449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 50300453. -/
theorem cell13_meet : iter 58 23472140050 = iter 58 211249260449 := by
  decide +kernel
/-- Cell 14 at j = 2487: u = 11427 + 2487*32768 = 81505443, B = 46947135250, arrivals 99/180. -/
theorem cell14_arrivals :
    iter 99 46947135250 = 1 ∧ iter 180 422524217249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46947135250 ↔ P 422524217249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46947135250 ≠ iter k 422524217249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2487: u = 27811 + 2487*131072 = 326003875, B = 187778232082, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 187778232082 = 1 ∧ iter 155 1690004088737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187778232082 ↔ P 1690004088737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 39743804. -/
theorem cell16_meet : iter 55 187778232082 = iter 55 1690004088737 := by
  decide +kernel
/-- Cell 17 at j = 2487: u = 224419 + 2487*262144 = 652176547, B = 375653691154, arrivals 175/240. -/
theorem cell17_arrivals :
    iter 175 375653691154 = 1 ∧ iter 240 3380883220385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375653691154 ↔ P 3380883220385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 375653691154 ≠ iter k 3380883220385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2487: u = 93347 + 2487*524288 = 1303997603, B = 751102619410, arrivals 214/214. -/
theorem cell18_arrivals :
    iter 214 751102619410 = 1 ∧ iter 214 6759923574689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751102619410 ↔ P 6759923574689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 31830509. -/
theorem cell18_meet : iter 70 751102619410 = iter 70 6759923574689 := by
  decide +kernel
/-- Cell 28 at j = 2487: u = 409824419 + 2487*452984832 = 1126983101603, B = 649142266523410, arrivals 189/246. -/
theorem cell28_arrivals :
    iter 189 649142266523410 = 1 ∧ iter 246 5842280398710689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 649142266523410 ↔ P 5842280398710689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 649142266523410 ≠ iter k 5842280398710689 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2487: [0, 1, 5, 6, 8, 11, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2865106 ≠ iter k 25785953 ∧
    iter k 5730706 ≠ iter k 51576353 ∧
    iter k 91682578 ≠ iter k 825143201 ∧
    iter k 183418642 ≠ iter k 1650767777 ∧
    iter k 733687570 ≠ iter k 6603188129 ∧
    iter k 5868252946 ≠ iter k 52814276513 ∧
    iter k 11739361042 ≠ iter k 105654249377 ∧
    iter k 46947135250 ≠ iter k 422524217249 ∧
    iter k 375653691154 ≠ iter k 3380883220385 ∧
    iter k 649142266523410 ≠ iter k 5842280398710689 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2487
