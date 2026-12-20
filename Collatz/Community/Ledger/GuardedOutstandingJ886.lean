set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 886.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 886, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 886 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 886.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ886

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










/-- Cell 0 at j = 886: u = 0 + 886*2 = 1772, B = 1020754, arrivals 120/82. -/
theorem cell0_arrivals :
    iter 120 1020754 = 1 ∧ iter 82 9186785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020754 ↔ P 9186785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 1020754 = iter 119 9186785 := by
  decide +kernel
/-- Cell 1 at j = 886: u = 1 + 886*4 = 3545, B = 2042002, arrivals 148/148. -/
theorem cell1_arrivals :
    iter 148 2042002 = 1 ∧ iter 148 18378017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2042002 ↔ P 18378017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 109154. -/
theorem cell1_meet : iter 28 2042002 = iter 28 18378017 := by
  decide +kernel
/-- Cell 2 at j = 886: u = 7 + 886*8 = 7095, B = 4086802, arrivals 149/141. -/
theorem cell2_arrivals :
    iter 149 4086802 = 1 ∧ iter 141 36781217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4086802 ↔ P 36781217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 4086802 = iter 148 36781217 := by
  decide +kernel
/-- Cell 3 at j = 886: u = 11 + 886*16 = 14187, B = 8171794, arrivals 112/161. -/
theorem cell3_arrivals :
    iter 112 8171794 = 1 ∧ iter 161 73546145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8171794 ↔ P 73546145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8171794 ≠ iter k 73546145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 886: u = 19 + 886*32 = 28371, B = 16341778, arrivals 113/124. -/
theorem cell4_arrivals :
    iter 113 16341778 = 1 ∧ iter 124 147076001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16341778 ↔ P 147076001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16341778 ≠ iter k 147076001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 886: u = 3 + 886*64 = 56707, B = 32663314, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 32663314 = 1 ∧ iter 133 293969825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32663314 ↔ P 293969825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 103583. -/
theorem cell5_meet : iter 40 32663314 = iter 40 293969825 := by
  decide +kernel
/-- Cell 6 at j = 886: u = 99 + 886*128 = 113507, B = 65380114, arrivals 191/145. -/
theorem cell6_arrivals :
    iter 191 65380114 = 1 ∧ iter 145 588421025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65380114 ↔ P 588421025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 65380114 = iter 190 588421025 := by
  decide +kernel
/-- Cell 7 at j = 886: u = 35 + 886*256 = 226851, B = 130666258, arrivals 219/127. -/
theorem cell7_arrivals :
    iter 219 130666258 = 1 ∧ iter 127 1175996321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130666258 ↔ P 1175996321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 218, value 2. -/
theorem cell7_meet : iter 218 130666258 = iter 218 1175996321 := by
  decide +kernel
/-- Cell 8 at j = 886: u = 419 + 886*512 = 454051, B = 261533458, arrivals 239/201. -/
theorem cell8_arrivals :
    iter 239 261533458 = 1 ∧ iter 201 2353801121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261533458 ↔ P 2353801121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 238, value 2. -/
theorem cell8_meet : iter 238 261533458 = iter 238 2353801121 := by
  decide +kernel
/-- Cell 9 at j = 886: u = 675 + 886*1024 = 907939, B = 522972946, arrivals 118/221. -/
theorem cell9_arrivals :
    iter 118 522972946 = 1 ∧ iter 221 4706756513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522972946 ↔ P 4706756513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 522972946 ≠ iter k 4706756513 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 886: u = 163 + 886*2048 = 1814691, B = 1045262098, arrivals 92/195. -/
theorem cell10_arrivals :
    iter 92 1045262098 = 1 ∧ iter 195 9407358881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045262098 ↔ P 9407358881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1045262098 ≠ iter k 9407358881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 886: u = 1187 + 886*4096 = 3630243, B = 2091020050, arrivals 85/177. -/
theorem cell11_arrivals :
    iter 85 2091020050 = 1 ∧ iter 177 18819180449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2091020050 ↔ P 18819180449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 2091020050 = iter 176 18819180449 := by
  decide +kernel
/-- Cell 12 at j = 886: u = 7331 + 886*8192 = 7265443, B = 4184895250, arrivals 132/121. -/
theorem cell12_arrivals :
    iter 132 4184895250 = 1 ∧ iter 121 37664057249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4184895250 ↔ P 37664057249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4184895250 ≠ iter k 37664057249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 886: u = 3235 + 886*16384 = 14519459, B = 8363208466, arrivals 244/244. -/
theorem cell13_arrivals :
    iter 244 8363208466 = 1 ∧ iter 244 75268876193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8363208466 ↔ P 75268876193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 53043014. -/
theorem cell13_meet : iter 39 8363208466 = iter 39 75268876193 := by
  decide +kernel
/-- Cell 14 at j = 886: u = 11427 + 886*32768 = 29043875, B = 16729272082, arrivals 123/245. -/
theorem cell14_arrivals :
    iter 123 16729272082 = 1 ∧ iter 245 150563448737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16729272082 ↔ P 150563448737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 244, value 2. -/
theorem cell14_meet : iter 244 16729272082 = iter 244 150563448737 := by
  decide +kernel
/-- Cell 16 at j = 886: u = 27811 + 886*131072 = 116157603, B = 66906779410, arrivals 144/247. -/
theorem cell16_arrivals :
    iter 144 66906779410 = 1 ∧ iter 247 602161014689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66906779410 ↔ P 602161014689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 66906779410 ≠ iter k 602161014689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 886: u = 224419 + 886*262144 = 232484003, B = 133910785810, arrivals 202/202. -/
theorem cell17_arrivals :
    iter 202 133910785810 = 1 ∧ iter 202 1205197072289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133910785810 ↔ P 1205197072289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 9353. -/
theorem cell17_meet : iter 84 133910785810 = iter 84 1205197072289 := by
  decide +kernel
/-- Cell 18 at j = 886: u = 93347 + 886*524288 = 464612515, B = 267616808722, arrivals 211/203. -/
theorem cell18_arrivals :
    iter 211 267616808722 = 1 ∧ iter 203 2408551278497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267616808722 ↔ P 2408551278497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 267616808722 = iter 210 2408551278497 := by
  decide +kernel
/-- Cell 28 at j = 886: u = 409824419 + 886*452984832 = 401754385571, B = 231410526088978, arrivals 208/181. -/
theorem cell28_arrivals :
    iter 208 231410526088978 = 1 ∧ iter 181 2082694734800801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231410526088978 ↔ P 2082694734800801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 231410526088978 ≠ iter k 2082694734800801 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 886: [3, 4, 9, 10, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8171794 ≠ iter k 73546145 ∧
    iter k 16341778 ≠ iter k 147076001 ∧
    iter k 522972946 ≠ iter k 4706756513 ∧
    iter k 1045262098 ≠ iter k 9407358881 ∧
    iter k 4184895250 ≠ iter k 37664057249 ∧
    iter k 66906779410 ≠ iter k 602161014689 ∧
    iter k 231410526088978 ≠ iter k 2082694734800801 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ886
