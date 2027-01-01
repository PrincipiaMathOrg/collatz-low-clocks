set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3107.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3107, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3107 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3107.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3107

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










/-- Cell 0 at j = 3107: u = 0 + 3107*2 = 6214, B = 3579346, arrivals 68/68. -/
theorem cell0_arrivals :
    iter 68 3579346 = 1 ∧ iter 68 32214113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3579346 ↔ P 32214113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 20180. -/
theorem cell0_meet : iter 36 3579346 = iter 36 32214113 := by
  decide +kernel
/-- Cell 1 at j = 3107: u = 1 + 3107*4 = 12429, B = 7159186, arrivals 145/72. -/
theorem cell1_arrivals :
    iter 145 7159186 = 1 ∧ iter 72 64432673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7159186 ↔ P 64432673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7159186 ≠ iter k 64432673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3107: u = 7 + 3107*8 = 24863, B = 14321170, arrivals 127/108. -/
theorem cell2_arrivals :
    iter 127 14321170 = 1 ∧ iter 108 128890529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14321170 ↔ P 128890529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14321170 ≠ iter k 128890529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3107: u = 11 + 3107*16 = 49723, B = 28640530, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 28640530 = 1 ∧ iter 147 257764769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28640530 ↔ P 257764769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 57, value 4547. -/
theorem cell3_meet : iter 57 28640530 = iter 57 257764769 := by
  decide +kernel
/-- Cell 4 at j = 3107: u = 19 + 3107*32 = 99443, B = 57279250, arrivals 148/110. -/
theorem cell4_arrivals :
    iter 148 57279250 = 1 ∧ iter 110 515513249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57279250 ↔ P 515513249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 57279250 = iter 147 515513249 := by
  decide +kernel
/-- Cell 5 at j = 3107: u = 3 + 3107*64 = 198851, B = 114538258, arrivals 130/195. -/
theorem cell5_arrivals :
    iter 130 114538258 = 1 ∧ iter 195 1030844321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114538258 ↔ P 1030844321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 114538258 ≠ iter k 1030844321 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3107: u = 99 + 3107*128 = 397795, B = 229130002, arrivals 112/150. -/
theorem cell6_arrivals :
    iter 112 229130002 = 1 ∧ iter 150 2062170017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229130002 ↔ P 2062170017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 229130002 = iter 149 2062170017 := by
  decide +kernel
/-- Cell 7 at j = 3107: u = 35 + 3107*256 = 795427, B = 458166034, arrivals 178/89. -/
theorem cell7_arrivals :
    iter 178 458166034 = 1 ∧ iter 89 4123494305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458166034 ↔ P 4123494305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 458166034 ≠ iter k 4123494305 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3107: u = 419 + 3107*512 = 1591203, B = 916533010, arrivals 152/160. -/
theorem cell8_arrivals :
    iter 152 916533010 = 1 ∧ iter 160 8248797089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916533010 ↔ P 8248797089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 916533010 = iter 159 8248797089 := by
  decide +kernel
/-- Cell 9 at j = 3107: u = 675 + 3107*1024 = 3182243, B = 1832972050, arrivals 153/245. -/
theorem cell9_arrivals :
    iter 153 1832972050 = 1 ∧ iter 245 16496748449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1832972050 ↔ P 16496748449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 244, value 2. -/
theorem cell9_meet : iter 244 1832972050 = iter 244 16496748449 := by
  decide +kernel
/-- Cell 10 at j = 3107: u = 163 + 3107*2048 = 6363299, B = 3665260306, arrivals 200/265. -/
theorem cell10_arrivals :
    iter 200 3665260306 = 1 ∧ iter 265 32987342753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3665260306 ↔ P 32987342753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3665260306 ≠ iter k 32987342753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3107: u = 1187 + 3107*4096 = 12727459, B = 7331016466, arrivals 117/182. -/
theorem cell11_arrivals :
    iter 117 7331016466 = 1 ∧ iter 182 65979148193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7331016466 ↔ P 65979148193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7331016466 ≠ iter k 65979148193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3107: u = 7331 + 3107*8192 = 25459875, B = 14664888082, arrivals 137/164. -/
theorem cell12_arrivals :
    iter 137 14664888082 = 1 ∧ iter 164 131983992737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14664888082 ↔ P 131983992737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14664888082 ≠ iter k 131983992737 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3107: u = 3235 + 3107*16384 = 50908323, B = 29323194130, arrivals 184/249. -/
theorem cell13_arrivals :
    iter 184 29323194130 = 1 ∧ iter 249 263908747169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29323194130 ↔ P 263908747169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29323194130 ≠ iter k 263908747169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3107: u = 11427 + 3107*32768 = 101821603, B = 58649243410, arrivals 250/250. -/
theorem cell14_arrivals :
    iter 250 58649243410 = 1 ∧ iter 250 527843190689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58649243410 ↔ P 527843190689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 113, value 79805. -/
theorem cell14_meet : iter 113 58649243410 = iter 113 527843190689 := by
  decide +kernel
/-- Cell 16 at j = 3107: u = 27811 + 3107*131072 = 407268515, B = 234586664722, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 234586664722 = 1 ∧ iter 187 2111279982497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234586664722 ↔ P 2111279982497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 696642167. -/
theorem cell16_meet : iter 29 234586664722 = iter 29 2111279982497 := by
  decide +kernel
/-- Cell 17 at j = 3107: u = 224419 + 3107*262144 = 814705827, B = 469270556434, arrivals 115/161. -/
theorem cell17_arrivals :
    iter 115 469270556434 = 1 ∧ iter 161 4223435007905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469270556434 ↔ P 4223435007905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 160, value 2. -/
theorem cell17_meet : iter 160 469270556434 = iter 160 4223435007905 := by
  decide +kernel
/-- Cell 18 at j = 3107: u = 93347 + 3107*524288 = 1629056163, B = 938336349970, arrivals 100/208. -/
theorem cell18_arrivals :
    iter 100 938336349970 = 1 ∧ iter 208 8445027149729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938336349970 ↔ P 8445027149729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 938336349970 = iter 207 8445027149729 := by
  decide +kernel
/-- Cell 28 at j = 3107: u = 409824419 + 3107*452984832 = 1407833697443, B = 810912209727250, arrivals 278/202. -/
theorem cell28_arrivals :
    iter 278 810912209727250 = 1 ∧ iter 202 7298209887545249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810912209727250 ↔ P 7298209887545249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 277, value 2. -/
theorem cell28_meet : iter 277 810912209727250 = iter 277 7298209887545249 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3107: [1, 2, 5, 7, 10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7159186 ≠ iter k 64432673 ∧
    iter k 14321170 ≠ iter k 128890529 ∧
    iter k 114538258 ≠ iter k 1030844321 ∧
    iter k 458166034 ≠ iter k 4123494305 ∧
    iter k 3665260306 ≠ iter k 32987342753 ∧
    iter k 7331016466 ≠ iter k 65979148193 ∧
    iter k 14664888082 ≠ iter k 131983992737 ∧
    iter k 29323194130 ≠ iter k 263908747169 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3107
