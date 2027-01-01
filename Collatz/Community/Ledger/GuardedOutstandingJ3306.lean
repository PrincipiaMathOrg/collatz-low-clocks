set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3306.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3306, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3306 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3306.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3306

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










/-- Cell 0 at j = 3306: u = 0 + 3306*2 = 6612, B = 3808594, arrivals 71/141. -/
theorem cell0_arrivals :
    iter 71 3808594 = 1 ∧ iter 141 34277345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3808594 ↔ P 34277345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 3808594 = iter 140 34277345 := by
  decide +kernel
/-- Cell 1 at j = 3306: u = 1 + 3306*4 = 13225, B = 7617682, arrivals 88/245. -/
theorem cell1_arrivals :
    iter 88 7617682 = 1 ∧ iter 245 68559137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7617682 ↔ P 68559137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7617682 ≠ iter k 68559137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3306: u = 7 + 3306*8 = 26455, B = 15238162, arrivals 89/105. -/
theorem cell2_arrivals :
    iter 89 15238162 = 1 ∧ iter 105 137143457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15238162 ↔ P 137143457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 15238162 = iter 104 137143457 := by
  decide +kernel
/-- Cell 3 at j = 3306: u = 11 + 3306*16 = 52907, B = 30474514, arrivals 144/90. -/
theorem cell3_arrivals :
    iter 144 30474514 = 1 ∧ iter 90 274270625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30474514 ↔ P 274270625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 30474514 = iter 143 274270625 := by
  decide +kernel
/-- Cell 4 at j = 3306: u = 19 + 3306*32 = 105811, B = 60947218, arrivals 61/99. -/
theorem cell4_arrivals :
    iter 61 60947218 = 1 ∧ iter 99 548524961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60947218 ↔ P 548524961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 60947218 = iter 98 548524961 := by
  decide +kernel
/-- Cell 5 at j = 3306: u = 3 + 3306*64 = 211587, B = 121874194, arrivals 146/108. -/
theorem cell5_arrivals :
    iter 146 121874194 = 1 ∧ iter 108 1096867745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121874194 ↔ P 1096867745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 121874194 = iter 145 1096867745 := by
  decide +kernel
/-- Cell 6 at j = 3306: u = 99 + 3306*128 = 423267, B = 243801874, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 243801874 = 1 ∧ iter 185 2194216865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243801874 ↔ P 2194216865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 30891017. -/
theorem cell6_meet : iter 22 243801874 = iter 22 2194216865 := by
  decide +kernel
/-- Cell 7 at j = 3306: u = 35 + 3306*256 = 846371, B = 487509778, arrivals 205/102. -/
theorem cell7_arrivals :
    iter 205 487509778 = 1 ∧ iter 102 4387588001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487509778 ↔ P 4387588001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 487509778 ≠ iter k 4387588001 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3306: u = 419 + 3306*512 = 1693091, B = 975220498, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 975220498 = 1 ∧ iter 149 8776984481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975220498 ↔ P 8776984481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 247131425. -/
theorem cell8_meet : iter 21 975220498 = iter 21 8776984481 := by
  decide +kernel
/-- Cell 9 at j = 3306: u = 675 + 3306*1024 = 3386019, B = 1950347026, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 1950347026 = 1 ∧ iter 150 17553123233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1950347026 ↔ P 17553123233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 62, value 21159047. -/
theorem cell9_meet : iter 62 1950347026 = iter 62 17553123233 := by
  decide +kernel
/-- Cell 10 at j = 3306: u = 163 + 3306*2048 = 6770851, B = 3900010258, arrivals 105/181. -/
theorem cell10_arrivals :
    iter 105 3900010258 = 1 ∧ iter 181 35100092321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3900010258 ↔ P 35100092321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3900010258 = iter 180 35100092321 := by
  decide +kernel
/-- Cell 11 at j = 3306: u = 1187 + 3306*4096 = 13542563, B = 7800516370, arrivals 209/152. -/
theorem cell11_arrivals :
    iter 209 7800516370 = 1 ∧ iter 152 70204647329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7800516370 ↔ P 70204647329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7800516370 ≠ iter k 70204647329 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3306: u = 7331 + 3306*8192 = 27090083, B = 15603887890, arrivals 191/115. -/
theorem cell12_arrivals :
    iter 191 15603887890 = 1 ∧ iter 115 140434991009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15603887890 ↔ P 140434991009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 15603887890 = iter 190 140434991009 := by
  decide +kernel
/-- Cell 13 at j = 3306: u = 3235 + 3306*16384 = 54168739, B = 31201193746, arrivals 154/211. -/
theorem cell13_arrivals :
    iter 154 31201193746 = 1 ∧ iter 211 280810743713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31201193746 ↔ P 280810743713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31201193746 ≠ iter k 280810743713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3306: u = 11427 + 3306*32768 = 108342435, B = 62405242642, arrivals 212/212. -/
theorem cell14_arrivals :
    iter 212 62405242642 = 1 ∧ iter 212 561647183777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62405242642 ↔ P 561647183777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 1115705. -/
theorem cell14_meet : iter 76 62405242642 = iter 76 561647183777 := by
  decide +kernel
/-- Cell 16 at j = 3306: u = 27811 + 3306*131072 = 433351843, B = 249610661650, arrivals 157/214. -/
theorem cell16_arrivals :
    iter 157 249610661650 = 1 ∧ iter 214 2246495954849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249610661650 ↔ P 2246495954849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 249610661650 ≠ iter k 2246495954849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3306: u = 224419 + 3306*262144 = 866872483, B = 499318550290, arrivals 120/242. -/
theorem cell17_arrivals :
    iter 120 499318550290 = 1 ∧ iter 242 4493866952609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499318550290 ↔ P 4493866952609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 499318550290 = iter 241 4493866952609 := by
  decide +kernel
/-- Cell 18 at j = 3306: u = 93347 + 3306*524288 = 1733389475, B = 998432337682, arrivals 189/262. -/
theorem cell18_arrivals :
    iter 189 998432337682 = 1 ∧ iter 262 8985891039137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998432337682 ↔ P 8985891039137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 998432337682 ≠ iter k 8985891039137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3306: u = 409824419 + 3306*452984832 = 1497977679011, B = 862835143110418, arrivals 267/267. -/
theorem cell28_arrivals :
    iter 267 862835143110418 = 1 ∧ iter 267 7765516287993761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862835143110418 ↔ P 7765516287993761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 133, value 198347273. -/
theorem cell28_meet : iter 133 862835143110418 = iter 133 7765516287993761 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3306: [1, 7, 11, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7617682 ≠ iter k 68559137 ∧
    iter k 487509778 ≠ iter k 4387588001 ∧
    iter k 7800516370 ≠ iter k 70204647329 ∧
    iter k 31201193746 ≠ iter k 280810743713 ∧
    iter k 249610661650 ≠ iter k 2246495954849 ∧
    iter k 998432337682 ≠ iter k 8985891039137 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3306
