set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2403.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2403, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2403 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2403.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2403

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










/-- Cell 0 at j = 2403: u = 0 + 2403*2 = 4806, B = 2768338, arrivals 85/150. -/
theorem cell0_arrivals :
    iter 85 2768338 = 1 ∧ iter 150 24915041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2768338 ↔ P 24915041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2768338 ≠ iter k 24915041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2403: u = 1 + 2403*4 = 9613, B = 5537170, arrivals 132/59. -/
theorem cell1_arrivals :
    iter 132 5537170 = 1 ∧ iter 59 49834529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5537170 ↔ P 49834529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5537170 ≠ iter k 49834529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2403: u = 7 + 2403*8 = 19231, B = 11077138, arrivals 133/152. -/
theorem cell2_arrivals :
    iter 133 11077138 = 1 ∧ iter 152 99694241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11077138 ↔ P 99694241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11077138 ≠ iter k 99694241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2403: u = 11 + 2403*16 = 38459, B = 22152466, arrivals 134/142. -/
theorem cell3_arrivals :
    iter 134 22152466 = 1 ∧ iter 142 199372193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22152466 ↔ P 199372193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 22152466 = iter 141 199372193 := by
  decide +kernel
/-- Cell 4 at j = 2403: u = 19 + 2403*32 = 76915, B = 44303122, arrivals 111/127. -/
theorem cell4_arrivals :
    iter 111 44303122 = 1 ∧ iter 127 398728097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44303122 ↔ P 398728097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 44303122 = iter 126 398728097 := by
  decide +kernel
/-- Cell 5 at j = 2403: u = 3 + 2403*64 = 153795, B = 88586002, arrivals 112/136. -/
theorem cell5_arrivals :
    iter 112 88586002 = 1 ∧ iter 136 797274017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88586002 ↔ P 797274017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 135, value 2. -/
theorem cell5_meet : iter 135 88586002 = iter 135 797274017 := by
  decide +kernel
/-- Cell 6 at j = 2403: u = 99 + 2403*128 = 307683, B = 177225490, arrivals 113/137. -/
theorem cell6_arrivals :
    iter 113 177225490 = 1 ∧ iter 137 1595029409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177225490 ↔ P 1595029409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 177225490 = iter 136 1595029409 := by
  decide +kernel
/-- Cell 7 at j = 2403: u = 35 + 2403*256 = 615203, B = 354357010, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 354357010 = 1 ∧ iter 176 3189213089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354357010 ↔ P 3189213089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 47, value 711119. -/
theorem cell7_meet : iter 47 354357010 = iter 47 3189213089 := by
  decide +kernel
/-- Cell 8 at j = 2403: u = 419 + 2403*512 = 1230755, B = 708914962, arrivals 158/223. -/
theorem cell8_arrivals :
    iter 158 708914962 = 1 ∧ iter 223 6380234657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708914962 ↔ P 6380234657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 708914962 ≠ iter k 6380234657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2403: u = 675 + 2403*1024 = 2461347, B = 1417735954, arrivals 178/148. -/
theorem cell9_arrivals :
    iter 178 1417735954 = 1 ∧ iter 148 12759623585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1417735954 ↔ P 12759623585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 177, value 2. -/
theorem cell9_meet : iter 177 1417735954 = iter 177 12759623585 := by
  decide +kernel
/-- Cell 10 at j = 2403: u = 163 + 2403*2048 = 4921507, B = 2834788114, arrivals 141/233. -/
theorem cell10_arrivals :
    iter 141 2834788114 = 1 ∧ iter 233 25513093025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2834788114 ↔ P 25513093025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 232, value 2. -/
theorem cell10_meet : iter 232 2834788114 = iter 232 25513093025 := by
  decide +kernel
/-- Cell 11 at j = 2403: u = 1187 + 2403*4096 = 9843875, B = 5670072082, arrivals 207/96. -/
theorem cell11_arrivals :
    iter 207 5670072082 = 1 ∧ iter 96 51030648737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5670072082 ↔ P 51030648737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5670072082 ≠ iter k 51030648737 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2403: u = 7331 + 2403*8192 = 19692707, B = 11342999314, arrivals 162/119. -/
theorem cell12_arrivals :
    iter 162 11342999314 = 1 ∧ iter 119 102086993825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11342999314 ↔ P 102086993825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11342999314 ≠ iter k 102086993825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2403: u = 3235 + 2403*16384 = 39373987, B = 22679416594, arrivals 144/293. -/
theorem cell13_arrivals :
    iter 144 22679416594 = 1 ∧ iter 293 204114749345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22679416594 ↔ P 204114749345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22679416594 ≠ iter k 204114749345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2403: u = 11427 + 2403*32768 = 78752931, B = 45361688338, arrivals 294/256. -/
theorem cell14_arrivals :
    iter 294 45361688338 = 1 ∧ iter 256 408255195041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45361688338 ↔ P 408255195041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 293, value 2. -/
theorem cell14_meet : iter 293 45361688338 = iter 293 408255195041 := by
  decide +kernel
/-- Cell 16 at j = 2403: u = 27811 + 2403*131072 = 314993827, B = 181436444434, arrivals 166/166. -/
theorem cell16_arrivals :
    iter 166 181436444434 = 1 ∧ iter 166 1632927999905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181436444434 ↔ P 1632927999905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 538804190. -/
theorem cell16_meet : iter 29 181436444434 = iter 29 1632927999905 := by
  decide +kernel
/-- Cell 17 at j = 2403: u = 224419 + 2403*262144 = 630156451, B = 362970115858, arrivals 140/335. -/
theorem cell17_arrivals :
    iter 140 362970115858 = 1 ∧ iter 335 3266731042721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362970115858 ↔ P 3266731042721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 362970115858 ≠ iter k 3266731042721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2403: u = 93347 + 2403*524288 = 1259957411, B = 725735468818, arrivals 168/149. -/
theorem cell18_arrivals :
    iter 168 725735468818 = 1 ∧ iter 149 6531619219361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725735468818 ↔ P 6531619219361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 725735468818 ≠ iter k 6531619219361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2403: u = 409824419 + 2403*452984832 = 1088932375715, B = 627225048411922, arrivals 165/246. -/
theorem cell28_arrivals :
    iter 165 627225048411922 = 1 ∧ iter 246 5645025435707297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627225048411922 ↔ P 5645025435707297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 627225048411922 ≠ iter k 5645025435707297 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2403: [0, 1, 2, 8, 11, 12, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2768338 ≠ iter k 24915041 ∧
    iter k 5537170 ≠ iter k 49834529 ∧
    iter k 11077138 ≠ iter k 99694241 ∧
    iter k 708914962 ≠ iter k 6380234657 ∧
    iter k 5670072082 ≠ iter k 51030648737 ∧
    iter k 11342999314 ≠ iter k 102086993825 ∧
    iter k 22679416594 ≠ iter k 204114749345 ∧
    iter k 362970115858 ≠ iter k 3266731042721 ∧
    iter k 725735468818 ≠ iter k 6531619219361 ∧
    iter k 627225048411922 ≠ iter k 5645025435707297 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2403
