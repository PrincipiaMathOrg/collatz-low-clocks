set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 994.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 994, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 994 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 994.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ994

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










/-- Cell 0 at j = 994: u = 0 + 994*2 = 1988, B = 1145170, arrivals 144/125. -/
theorem cell0_arrivals :
    iter 144 1145170 = 1 ∧ iter 125 10306529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145170 ↔ P 10306529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1145170 ≠ iter k 10306529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 994: u = 1 + 994*4 = 3977, B = 2290834, arrivals 42/145. -/
theorem cell1_arrivals :
    iter 42 2290834 = 1 ∧ iter 145 20617505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2290834 ↔ P 20617505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2290834 ≠ iter k 20617505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 994: u = 7 + 994*8 = 7959, B = 4584466, arrivals 92/89. -/
theorem cell2_arrivals :
    iter 92 4584466 = 1 ∧ iter 89 41260193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4584466 ↔ P 41260193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4584466 ≠ iter k 41260193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 994: u = 11 + 994*16 = 15915, B = 9167122, arrivals 139/139. -/
theorem cell3_arrivals :
    iter 139 9167122 = 1 ∧ iter 139 82504097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9167122 ↔ P 82504097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 18650. -/
theorem cell3_meet : iter 66 9167122 = iter 66 82504097 := by
  decide +kernel
/-- Cell 4 at j = 994: u = 19 + 994*32 = 31827, B = 18332434, arrivals 140/91. -/
theorem cell4_arrivals :
    iter 140 18332434 = 1 ∧ iter 91 164991905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18332434 ↔ P 164991905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18332434 ≠ iter k 164991905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 994: u = 3 + 994*64 = 63619, B = 36644626, arrivals 92/130. -/
theorem cell5_arrivals :
    iter 92 36644626 = 1 ∧ iter 130 329801633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36644626 ↔ P 329801633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 36644626 = iter 129 329801633 := by
  decide +kernel
/-- Cell 6 at j = 994: u = 99 + 994*128 = 127331, B = 73342738, arrivals 142/158. -/
theorem cell6_arrivals :
    iter 142 73342738 = 1 ∧ iter 158 660084641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73342738 ↔ P 660084641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 73342738 = iter 157 660084641 := by
  decide +kernel
/-- Cell 7 at j = 994: u = 35 + 994*256 = 254499, B = 146591506, arrivals 181/132. -/
theorem cell7_arrivals :
    iter 181 146591506 = 1 ∧ iter 132 1319323553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146591506 ↔ P 1319323553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 146591506 ≠ iter k 1319323553 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 994: u = 419 + 994*512 = 509347, B = 293383954, arrivals 95/152. -/
theorem cell8_arrivals :
    iter 95 293383954 = 1 ∧ iter 152 2640455585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293383954 ↔ P 2640455585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 293383954 ≠ iter k 2640455585 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 994: u = 675 + 994*1024 = 1018531, B = 586673938, arrivals 172/115. -/
theorem cell9_arrivals :
    iter 172 586673938 = 1 ∧ iter 115 5280065441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586673938 ↔ P 5280065441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 586673938 ≠ iter k 5280065441 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 994: u = 163 + 994*2048 = 2035875, B = 1172664082, arrivals 154/154. -/
theorem cell10_arrivals :
    iter 154 1172664082 = 1 ∧ iter 154 10553976737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172664082 ↔ P 10553976737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 47. -/
theorem cell10_meet : iter 88 1172664082 = iter 88 10553976737 := by
  decide +kernel
/-- Cell 11 at j = 994: u = 1187 + 994*4096 = 4072611, B = 2345824018, arrivals 155/155. -/
theorem cell11_arrivals :
    iter 155 2345824018 = 1 ∧ iter 155 21112416161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2345824018 ↔ P 21112416161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 5877812. -/
theorem cell11_meet : iter 34 2345824018 = iter 34 21112416161 := by
  decide +kernel
/-- Cell 12 at j = 994: u = 7331 + 994*8192 = 8150179, B = 4694503186, arrivals 137/202. -/
theorem cell12_arrivals :
    iter 137 4694503186 = 1 ∧ iter 202 42250528673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4694503186 ↔ P 42250528673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4694503186 ≠ iter k 42250528673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 994: u = 3235 + 994*16384 = 16288931, B = 9382424338, arrivals 187/138. -/
theorem cell13_arrivals :
    iter 187 9382424338 = 1 ∧ iter 138 84441819041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9382424338 ↔ P 84441819041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9382424338 ≠ iter k 84441819041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 994: u = 11427 + 994*32768 = 32582819, B = 18767703826, arrivals 139/196. -/
theorem cell14_arrivals :
    iter 139 18767703826 = 1 ∧ iter 196 168909334433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18767703826 ↔ P 168909334433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18767703826 ≠ iter k 168909334433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 994: u = 27811 + 994*131072 = 130313379, B = 75060506386, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 75060506386 = 1 ∧ iter 141 675544557473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75060506386 ↔ P 675544557473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 167178026. -/
theorem cell16_meet : iter 31 75060506386 = iter 31 675544557473 := by
  decide +kernel
/-- Cell 17 at j = 994: u = 224419 + 994*262144 = 260795555, B = 150218239762, arrivals 153/180. -/
theorem cell17_arrivals :
    iter 153 150218239762 = 1 ∧ iter 180 1351964157857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150218239762 ↔ P 1351964157857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 150218239762 ≠ iter k 1351964157857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 994: u = 93347 + 994*524288 = 521235619, B = 300231716626, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 300231716626 = 1 ∧ iter 189 2702085449633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300231716626 ↔ P 2702085449633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 1413704. -/
theorem cell18_meet : iter 70 300231716626 = iter 70 2702085449633 := by
  decide +kernel
/-- Cell 28 at j = 994: u = 409824419 + 994*452984832 = 450676747427, B = 259589806518034, arrivals 335/335. -/
theorem cell28_arrivals :
    iter 335 259589806518034 = 1 ∧ iter 335 2336308258662305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259589806518034 ↔ P 2336308258662305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 219771687044. -/
theorem cell28_meet : iter 53 259589806518034 = iter 53 2336308258662305 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 994: [0, 1, 2, 4, 7, 8, 9, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1145170 ≠ iter k 10306529 ∧
    iter k 2290834 ≠ iter k 20617505 ∧
    iter k 4584466 ≠ iter k 41260193 ∧
    iter k 18332434 ≠ iter k 164991905 ∧
    iter k 146591506 ≠ iter k 1319323553 ∧
    iter k 293383954 ≠ iter k 2640455585 ∧
    iter k 586673938 ≠ iter k 5280065441 ∧
    iter k 4694503186 ≠ iter k 42250528673 ∧
    iter k 9382424338 ≠ iter k 84441819041 ∧
    iter k 18767703826 ≠ iter k 168909334433 ∧
    iter k 150218239762 ≠ iter k 1351964157857 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ994
