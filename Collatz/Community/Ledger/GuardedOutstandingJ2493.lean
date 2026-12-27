set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2493.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2493, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2493 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2493.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2493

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










/-- Cell 0 at j = 2493: u = 0 + 2493*2 = 4986, B = 2872018, arrivals 139/112. -/
theorem cell0_arrivals :
    iter 139 2872018 = 1 ∧ iter 112 25848161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2872018 ↔ P 25848161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2872018 ≠ iter k 25848161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2493: u = 1 + 2493*4 = 9973, B = 5744530, arrivals 56/113. -/
theorem cell1_arrivals :
    iter 56 5744530 = 1 ∧ iter 113 51700769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5744530 ↔ P 51700769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5744530 ≠ iter k 51700769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2493: u = 7 + 2493*8 = 19951, B = 11491858, arrivals 84/87. -/
theorem cell2_arrivals :
    iter 84 11491858 = 1 ∧ iter 87 103426721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11491858 ↔ P 103426721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11491858 ≠ iter k 103426721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2493: u = 11 + 2493*16 = 39899, B = 22981906, arrivals 161/161. -/
theorem cell3_arrivals :
    iter 161 22981906 = 1 ∧ iter 161 206837153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22981906 ↔ P 206837153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 68249. -/
theorem cell3_meet : iter 29 22981906 = iter 29 206837153 := by
  decide +kernel
/-- Cell 4 at j = 2493: u = 19 + 2493*32 = 79795, B = 45962002, arrivals 86/265. -/
theorem cell4_arrivals :
    iter 86 45962002 = 1 ∧ iter 265 413658017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45962002 ↔ P 413658017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45962002 ≠ iter k 413658017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2493: u = 3 + 2493*64 = 159555, B = 91903762, arrivals 117/163. -/
theorem cell5_arrivals :
    iter 117 91903762 = 1 ∧ iter 163 827133857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91903762 ↔ P 827133857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 91903762 = iter 162 827133857 := by
  decide +kernel
/-- Cell 6 at j = 2493: u = 99 + 2493*128 = 319203, B = 183861010, arrivals 145/137. -/
theorem cell6_arrivals :
    iter 145 183861010 = 1 ∧ iter 137 1654749089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183861010 ↔ P 1654749089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 183861010 = iter 144 1654749089 := by
  decide +kernel
/-- Cell 7 at j = 2493: u = 35 + 2493*256 = 638243, B = 367628050, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 367628050 = 1 ∧ iter 127 3308652449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367628050 ↔ P 3308652449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 7763411. -/
theorem cell7_meet : iter 23 367628050 = iter 23 3308652449 := by
  decide +kernel
/-- Cell 8 at j = 2493: u = 419 + 2493*512 = 1276835, B = 735457042, arrivals 93/120. -/
theorem cell8_arrivals :
    iter 93 735457042 = 1 ∧ iter 120 6619113377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735457042 ↔ P 6619113377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 735457042 ≠ iter k 6619113377 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2493: u = 675 + 2493*1024 = 2553507, B = 1470820114, arrivals 148/148. -/
theorem cell9_arrivals :
    iter 148 1470820114 = 1 ∧ iter 148 13237381025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1470820114 ↔ P 13237381025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 345503. -/
theorem cell9_meet : iter 39 1470820114 = iter 39 13237381025 := by
  decide +kernel
/-- Cell 10 at j = 2493: u = 163 + 2493*2048 = 5105827, B = 2940956434, arrivals 233/149. -/
theorem cell10_arrivals :
    iter 233 2940956434 = 1 ∧ iter 149 26468607905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2940956434 ↔ P 26468607905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 232, value 2. -/
theorem cell10_meet : iter 232 2940956434 = iter 232 26468607905 := by
  decide +kernel
/-- Cell 11 at j = 2493: u = 1187 + 2493*4096 = 10212515, B = 5882408722, arrivals 145/169. -/
theorem cell11_arrivals :
    iter 145 5882408722 = 1 ∧ iter 169 52941678497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5882408722 ↔ P 52941678497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 5882408722 = iter 168 52941678497 := by
  decide +kernel
/-- Cell 12 at j = 2493: u = 7331 + 2493*8192 = 20429987, B = 11767672594, arrivals 97/235. -/
theorem cell12_arrivals :
    iter 97 11767672594 = 1 ∧ iter 235 105909053345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11767672594 ↔ P 105909053345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 234, value 2. -/
theorem cell12_meet : iter 234 11767672594 = iter 234 105909053345 := by
  decide +kernel
/-- Cell 13 at j = 2493: u = 3235 + 2493*16384 = 40848547, B = 23528763154, arrivals 152/171. -/
theorem cell13_arrivals :
    iter 152 23528763154 = 1 ∧ iter 171 211758868385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23528763154 ↔ P 211758868385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23528763154 ≠ iter k 211758868385 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2493: u = 11427 + 2493*32768 = 81702051, B = 47060381458, arrivals 148/153. -/
theorem cell14_arrivals :
    iter 148 47060381458 = 1 ∧ iter 153 423543433121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47060381458 ↔ P 423543433121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47060381458 ≠ iter k 423543433121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2493: u = 27811 + 2493*131072 = 326790307, B = 188231216914, arrivals 90/136. -/
theorem cell16_arrivals :
    iter 90 188231216914 = 1 ∧ iter 136 1694080952225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188231216914 ↔ P 1694080952225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 135, value 2. -/
theorem cell16_meet : iter 135 188231216914 = iter 135 1694080952225 := by
  decide +kernel
/-- Cell 17 at j = 2493: u = 224419 + 2493*262144 = 653749411, B = 376559660818, arrivals 175/259. -/
theorem cell17_arrivals :
    iter 175 376559660818 = 1 ∧ iter 259 3389036947361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376559660818 ↔ P 3389036947361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 258, value 2. -/
theorem cell17_meet : iter 258 376559660818 = iter 258 3389036947361 := by
  decide +kernel
/-- Cell 18 at j = 2493: u = 93347 + 2493*524288 = 1307143331, B = 752914558738, arrivals 130/260. -/
theorem cell18_arrivals :
    iter 130 752914558738 = 1 ∧ iter 260 6776231028641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752914558738 ↔ P 6776231028641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 259, value 2. -/
theorem cell18_meet : iter 259 752914558738 = iter 259 6776231028641 := by
  decide +kernel
/-- Cell 28 at j = 2493: u = 409824419 + 2493*452984832 = 1129701010595, B = 650707782102802, arrivals 284/181. -/
theorem cell28_arrivals :
    iter 284 650707782102802 = 1 ∧ iter 181 5856370038925217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650707782102802 ↔ P 5856370038925217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 650707782102802 ≠ iter k 5856370038925217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2493: [0, 1, 2, 4, 8, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2872018 ≠ iter k 25848161 ∧
    iter k 5744530 ≠ iter k 51700769 ∧
    iter k 11491858 ≠ iter k 103426721 ∧
    iter k 45962002 ≠ iter k 413658017 ∧
    iter k 735457042 ≠ iter k 6619113377 ∧
    iter k 23528763154 ≠ iter k 211758868385 ∧
    iter k 47060381458 ≠ iter k 423543433121 ∧
    iter k 650707782102802 ≠ iter k 5856370038925217 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2493
