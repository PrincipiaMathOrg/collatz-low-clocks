set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 924.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 924, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 924 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 924.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ924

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










/-- Cell 0 at j = 924: u = 0 + 924*2 = 1848, B = 1064530, arrivals 136/155. -/
theorem cell0_arrivals :
    iter 136 1064530 = 1 ∧ iter 155 9580769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064530 ↔ P 9580769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1064530 ≠ iter k 9580769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 924: u = 1 + 924*4 = 3697, B = 2129554, arrivals 137/91. -/
theorem cell1_arrivals :
    iter 137 2129554 = 1 ∧ iter 91 19165985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2129554 ↔ P 19165985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 2129554 = iter 136 19165985 := by
  decide +kernel
/-- Cell 2 at j = 924: u = 7 + 924*8 = 7399, B = 4261906, arrivals 68/100. -/
theorem cell2_arrivals :
    iter 68 4261906 = 1 ∧ iter 100 38357153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4261906 ↔ P 38357153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 4261906 = iter 99 38357153 := by
  decide +kernel
/-- Cell 3 at j = 924: u = 11 + 924*16 = 14795, B = 8522002, arrivals 69/150. -/
theorem cell3_arrivals :
    iter 69 8522002 = 1 ∧ iter 150 76698017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8522002 ↔ P 76698017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8522002 ≠ iter k 76698017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 924: u = 19 + 924*32 = 29587, B = 17042194, arrivals 75/151. -/
theorem cell4_arrivals :
    iter 75 17042194 = 1 ∧ iter 151 153379745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17042194 ↔ P 153379745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 17042194 = iter 150 153379745 := by
  decide +kernel
/-- Cell 5 at j = 924: u = 3 + 924*64 = 59139, B = 34064146, arrivals 179/133. -/
theorem cell5_arrivals :
    iter 179 34064146 = 1 ∧ iter 133 306577313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34064146 ↔ P 306577313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 34064146 = iter 178 306577313 := by
  decide +kernel
/-- Cell 6 at j = 924: u = 99 + 924*128 = 118371, B = 68181778, arrivals 72/172. -/
theorem cell6_arrivals :
    iter 72 68181778 = 1 ∧ iter 172 613636001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68181778 ↔ P 613636001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 68181778 = iter 171 613636001 := by
  decide +kernel
/-- Cell 7 at j = 924: u = 35 + 924*256 = 236579, B = 136269586, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 136269586 = 1 ∧ iter 73 1226426273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136269586 ↔ P 1226426273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13642346. -/
theorem cell7_meet : iter 16 136269586 = iter 16 1226426273 := by
  decide +kernel
/-- Cell 8 at j = 924: u = 419 + 924*512 = 473507, B = 272740114, arrivals 201/247. -/
theorem cell8_arrivals :
    iter 201 272740114 = 1 ∧ iter 247 2454661025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272740114 ↔ P 2454661025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 246, value 2. -/
theorem cell8_meet : iter 246 272740114 = iter 246 2454661025 := by
  decide +kernel
/-- Cell 9 at j = 924: u = 675 + 924*1024 = 946851, B = 545386258, arrivals 164/159. -/
theorem cell9_arrivals :
    iter 164 545386258 = 1 ∧ iter 159 4908476321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545386258 ↔ P 4908476321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 545386258 ≠ iter k 4908476321 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 924: u = 163 + 924*2048 = 1892515, B = 1090088722, arrivals 138/111. -/
theorem cell10_arrivals :
    iter 138 1090088722 = 1 ∧ iter 111 9810798497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090088722 ↔ P 9810798497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1090088722 ≠ iter k 9810798497 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 924: u = 1187 + 924*4096 = 3785891, B = 2180673298, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 2180673298 = 1 ∧ iter 139 19626059681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2180673298 ↔ P 19626059681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 79, value 182. -/
theorem cell11_meet : iter 79 2180673298 = iter 79 19626059681 := by
  decide +kernel
/-- Cell 12 at j = 924: u = 7331 + 924*8192 = 7576739, B = 4364201746, arrivals 78/232. -/
theorem cell12_arrivals :
    iter 78 4364201746 = 1 ∧ iter 232 39277815713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4364201746 ↔ P 39277815713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 231, value 2. -/
theorem cell12_meet : iter 231 4364201746 = iter 231 39277815713 := by
  decide +kernel
/-- Cell 13 at j = 924: u = 3235 + 924*16384 = 15142051, B = 8721821458, arrivals 206/263. -/
theorem cell13_arrivals :
    iter 206 8721821458 = 1 ∧ iter 263 78496393121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8721821458 ↔ P 78496393121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8721821458 ≠ iter k 78496393121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 924: u = 11427 + 924*32768 = 30289059, B = 17446498066, arrivals 150/150. -/
theorem cell14_arrivals :
    iter 150 17446498066 = 1 ∧ iter 150 157018482593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17446498066 ↔ P 157018482593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 2807237. -/
theorem cell14_meet : iter 76 17446498066 = iter 76 157018482593 := by
  decide +kernel
/-- Cell 16 at j = 924: u = 27811 + 924*131072 = 121138339, B = 69775683346, arrivals 171/166. -/
theorem cell16_arrivals :
    iter 171 69775683346 = 1 ∧ iter 166 627981150113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69775683346 ↔ P 627981150113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 69775683346 ≠ iter k 627981150113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 924: u = 224419 + 924*262144 = 242445475, B = 139648593682, arrivals 164/359. -/
theorem cell17_arrivals :
    iter 164 139648593682 = 1 ∧ iter 359 1256837343137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139648593682 ↔ P 1256837343137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 139648593682 ≠ iter k 1256837343137 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 924: u = 93347 + 924*524288 = 484535459, B = 279092424466, arrivals 168/230. -/
theorem cell18_arrivals :
    iter 168 279092424466 = 1 ∧ iter 230 2511831820193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279092424466 ↔ P 2511831820193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 279092424466 = iter 229 2511831820193 := by
  decide +kernel
/-- Cell 28 at j = 924: u = 409824419 + 924*452984832 = 418967809187, B = 241325458091794, arrivals 173/189. -/
theorem cell28_arrivals :
    iter 173 241325458091794 = 1 ∧ iter 189 2171929122826145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241325458091794 ↔ P 2171929122826145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 188, value 2. -/
theorem cell28_meet : iter 188 241325458091794 = iter 188 2171929122826145 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 924: [0, 3, 9, 10, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1064530 ≠ iter k 9580769 ∧
    iter k 8522002 ≠ iter k 76698017 ∧
    iter k 545386258 ≠ iter k 4908476321 ∧
    iter k 1090088722 ≠ iter k 9810798497 ∧
    iter k 8721821458 ≠ iter k 78496393121 ∧
    iter k 69775683346 ≠ iter k 627981150113 ∧
    iter k 139648593682 ≠ iter k 1256837343137 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ924
