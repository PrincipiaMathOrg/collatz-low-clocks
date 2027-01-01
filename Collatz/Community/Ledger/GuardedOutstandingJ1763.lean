set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1763.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1763, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1763 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1763.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1763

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










/-- Cell 0 at j = 1763: u = 0 + 1763*2 = 3526, B = 2031058, arrivals 75/167. -/
theorem cell0_arrivals :
    iter 75 2031058 = 1 ∧ iter 167 18279521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2031058 ↔ P 18279521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 166, value 2. -/
theorem cell0_meet : iter 166 2031058 = iter 166 18279521 := by
  decide +kernel
/-- Cell 1 at j = 1763: u = 1 + 1763*4 = 7053, B = 4062610, arrivals 65/60. -/
theorem cell1_arrivals :
    iter 65 4062610 = 1 ∧ iter 60 36563489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4062610 ↔ P 36563489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4062610 ≠ iter k 36563489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1763: u = 7 + 1763*8 = 14111, B = 8128018, arrivals 47/234. -/
theorem cell2_arrivals :
    iter 47 8128018 = 1 ∧ iter 234 73152161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8128018 ↔ P 73152161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8128018 ≠ iter k 73152161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1763: u = 11 + 1763*16 = 28219, B = 16254226, arrivals 189/235. -/
theorem cell3_arrivals :
    iter 189 16254226 = 1 ∧ iter 235 146288033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16254226 ↔ P 146288033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 234, value 2. -/
theorem cell3_meet : iter 234 16254226 = iter 234 146288033 := by
  decide +kernel
/-- Cell 4 at j = 1763: u = 19 + 1763*32 = 56435, B = 32506642, arrivals 152/133. -/
theorem cell4_arrivals :
    iter 152 32506642 = 1 ∧ iter 133 292559777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32506642 ↔ P 292559777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32506642 ≠ iter k 292559777 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1763: u = 3 + 1763*64 = 112835, B = 64993042, arrivals 153/64. -/
theorem cell5_arrivals :
    iter 153 64993042 = 1 ∧ iter 64 584937377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64993042 ↔ P 584937377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64993042 ≠ iter k 584937377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1763: u = 99 + 1763*128 = 225763, B = 130039570, arrivals 219/97. -/
theorem cell6_arrivals :
    iter 219 130039570 = 1 ∧ iter 97 1170356129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130039570 ↔ P 1170356129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 218, value 2. -/
theorem cell6_meet : iter 218 130039570 = iter 218 1170356129 := by
  decide +kernel
/-- Cell 7 at j = 1763: u = 35 + 1763*256 = 451363, B = 259985170, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 259985170 = 1 ∧ iter 182 2339866529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259985170 ↔ P 2339866529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 2605727. -/
theorem cell7_meet : iter 32 259985170 = iter 32 2339866529 := by
  decide +kernel
/-- Cell 8 at j = 1763: u = 419 + 1763*512 = 903075, B = 520171282, arrivals 194/240. -/
theorem cell8_arrivals :
    iter 194 520171282 = 1 ∧ iter 240 4681541537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520171282 ↔ P 4681541537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 239, value 2. -/
theorem cell8_meet : iter 239 520171282 = iter 239 4681541537 := by
  decide +kernel
/-- Cell 9 at j = 1763: u = 675 + 1763*1024 = 1805987, B = 1040248594, arrivals 241/157. -/
theorem cell9_arrivals :
    iter 241 1040248594 = 1 ∧ iter 157 9362237345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040248594 ↔ P 9362237345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 240, value 2. -/
theorem cell9_meet : iter 240 1040248594 = iter 240 9362237345 := by
  decide +kernel
/-- Cell 10 at j = 1763: u = 163 + 1763*2048 = 3610787, B = 2079813394, arrivals 177/139. -/
theorem cell10_arrivals :
    iter 177 2079813394 = 1 ∧ iter 139 18718320545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2079813394 ↔ P 18718320545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 2079813394 = iter 176 18718320545 := by
  decide +kernel
/-- Cell 11 at j = 1763: u = 1187 + 1763*4096 = 7222435, B = 4160122642, arrivals 197/159. -/
theorem cell11_arrivals :
    iter 197 4160122642 = 1 ∧ iter 159 37441103777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4160122642 ↔ P 37441103777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 196, value 2. -/
theorem cell11_meet : iter 196 4160122642 = iter 196 37441103777 := by
  decide +kernel
/-- Cell 12 at j = 1763: u = 7331 + 1763*8192 = 14449827, B = 8323100434, arrivals 141/168. -/
theorem cell12_arrivals :
    iter 141 8323100434 = 1 ∧ iter 168 74907903905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8323100434 ↔ P 74907903905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8323100434 ≠ iter k 74907903905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1763: u = 3235 + 1763*16384 = 28888227, B = 16639618834, arrivals 142/180. -/
theorem cell13_arrivals :
    iter 142 16639618834 = 1 ∧ iter 180 149756569505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16639618834 ↔ P 149756569505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 16639618834 = iter 179 149756569505 := by
  decide +kernel
/-- Cell 14 at j = 1763: u = 11427 + 1763*32768 = 57781411, B = 33282092818, arrivals 189/189. -/
theorem cell14_arrivals :
    iter 189 33282092818 = 1 ∧ iter 189 299538835361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33282092818 ↔ P 299538835361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 100, value 508907. -/
theorem cell14_meet : iter 100 33282092818 = iter 100 299538835361 := by
  decide +kernel
/-- Cell 16 at j = 1763: u = 27811 + 1763*131072 = 231107747, B = 133118062354, arrivals 164/164. -/
theorem cell16_arrivals :
    iter 164 133118062354 = 1 ∧ iter 164 1198062561185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133118062354 ↔ P 1198062561185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 395315120. -/
theorem cell16_meet : iter 29 133118062354 = iter 29 1198062561185 := by
  decide +kernel
/-- Cell 17 at j = 1763: u = 224419 + 1763*262144 = 462384291, B = 266333351698, arrivals 173/192. -/
theorem cell17_arrivals :
    iter 173 266333351698 = 1 ∧ iter 192 2397000165281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266333351698 ↔ P 2397000165281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 266333351698 ≠ iter k 2397000165281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1763: u = 93347 + 1763*524288 = 924413091, B = 532461940498, arrivals 185/193. -/
theorem cell18_arrivals :
    iter 185 532461940498 = 1 ∧ iter 193 4792157464481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532461940498 ↔ P 4792157464481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 192, value 2. -/
theorem cell18_meet : iter 192 532461940498 = iter 192 4792157464481 := by
  decide +kernel
/-- Cell 28 at j = 1763: u = 409824419 + 1763*452984832 = 799022083235, B = 460236719943442, arrivals 255/255. -/
theorem cell28_arrivals :
    iter 255 460236719943442 = 1 ∧ iter 255 4142130479490977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460236719943442 ↔ P 4142130479490977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 16235068727. -/
theorem cell28_meet : iter 56 460236719943442 = iter 56 4142130479490977 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1763: [1, 2, 4, 5, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4062610 ≠ iter k 36563489 ∧
    iter k 8128018 ≠ iter k 73152161 ∧
    iter k 32506642 ≠ iter k 292559777 ∧
    iter k 64993042 ≠ iter k 584937377 ∧
    iter k 8323100434 ≠ iter k 74907903905 ∧
    iter k 266333351698 ≠ iter k 2397000165281 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1763
