set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3957.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3957, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3957 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3957.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3957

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










/-- Cell 0 at j = 3957: u = 0 + 3957*2 = 7914, B = 4558546, arrivals 62/73. -/
theorem cell0_arrivals :
    iter 62 4558546 = 1 ∧ iter 73 41026913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4558546 ↔ P 41026913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4558546 ≠ iter k 41026913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3957: u = 1 + 3957*4 = 15829, B = 9117586, arrivals 93/231. -/
theorem cell1_arrivals :
    iter 93 9117586 = 1 ∧ iter 231 82058273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9117586 ↔ P 82058273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 230, value 2. -/
theorem cell1_meet : iter 230 9117586 = iter 230 82058273 := by
  decide +kernel
/-- Cell 2 at j = 3957: u = 7 + 3957*8 = 31663, B = 18237970, arrivals 175/59. -/
theorem cell2_arrivals :
    iter 175 18237970 = 1 ∧ iter 59 164141729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18237970 ↔ P 164141729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 18237970 = iter 174 164141729 := by
  decide +kernel
/-- Cell 3 at j = 3957: u = 11 + 3957*16 = 63323, B = 36474130, arrivals 168/130. -/
theorem cell3_arrivals :
    iter 168 36474130 = 1 ∧ iter 130 328267169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36474130 ↔ P 328267169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 36474130 = iter 167 328267169 := by
  decide +kernel
/-- Cell 4 at j = 3957: u = 19 + 3957*32 = 126643, B = 72946450, arrivals 131/131. -/
theorem cell4_arrivals :
    iter 131 72946450 = 1 ∧ iter 131 656518049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72946450 ↔ P 656518049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 6580016. -/
theorem cell4_meet : iter 32 72946450 = iter 32 656518049 := by
  decide +kernel
/-- Cell 5 at j = 3957: u = 3 + 3957*64 = 253251, B = 145872658, arrivals 281/281. -/
theorem cell5_arrivals :
    iter 281 145872658 = 1 ∧ iter 281 1312853921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145872658 ↔ P 1312853921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 46784729. -/
theorem cell5_meet : iter 27 145872658 = iter 27 1312853921 := by
  decide +kernel
/-- Cell 6 at j = 3957: u = 99 + 3957*128 = 506595, B = 291798802, arrivals 133/179. -/
theorem cell6_arrivals :
    iter 133 291798802 = 1 ∧ iter 179 2626189217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291798802 ↔ P 2626189217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 291798802 = iter 178 2626189217 := by
  decide +kernel
/-- Cell 7 at j = 3957: u = 35 + 3957*256 = 1013027, B = 583503634, arrivals 283/126. -/
theorem cell7_arrivals :
    iter 283 583503634 = 1 ∧ iter 126 5251532705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583503634 ↔ P 5251532705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 583503634 ≠ iter k 5251532705 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3957: u = 419 + 3957*512 = 2026403, B = 1167208210, arrivals 154/181. -/
theorem cell8_arrivals :
    iter 154 1167208210 = 1 ∧ iter 181 10504873889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167208210 ↔ P 10504873889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1167208210 ≠ iter k 10504873889 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3957: u = 675 + 3957*1024 = 4052643, B = 2334322450, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2334322450 = 1 ∧ iter 136 21008902049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2334322450 ↔ P 21008902049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 166371347. -/
theorem cell9_meet : iter 26 2334322450 = iter 26 21008902049 := by
  decide +kernel
/-- Cell 10 at j = 3957: u = 163 + 3957*2048 = 8104099, B = 4667961106, arrivals 175/248. -/
theorem cell10_arrivals :
    iter 175 4667961106 = 1 ∧ iter 248 42011649953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4667961106 ↔ P 42011649953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4667961106 ≠ iter k 42011649953 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3957: u = 1187 + 3957*4096 = 16209059, B = 9336418066, arrivals 103/176. -/
theorem cell11_arrivals :
    iter 103 9336418066 = 1 ∧ iter 176 84027762593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9336418066 ↔ P 84027762593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9336418066 ≠ iter k 84027762593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3957: u = 7331 + 3957*8192 = 32423075, B = 18675691282, arrivals 131/185. -/
theorem cell12_arrivals :
    iter 131 18675691282 = 1 ∧ iter 185 168081221537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18675691282 ↔ P 168081221537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 18675691282 = iter 184 168081221537 := by
  decide +kernel
/-- Cell 13 at j = 3957: u = 3235 + 3957*16384 = 64834723, B = 37344800530, arrivals 186/178. -/
theorem cell13_arrivals :
    iter 186 37344800530 = 1 ∧ iter 178 336103204769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37344800530 ↔ P 336103204769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 185, value 2. -/
theorem cell13_meet : iter 185 37344800530 = iter 185 336103204769 := by
  decide +kernel
/-- Cell 14 at j = 3957: u = 11427 + 3957*32768 = 129674403, B = 74692456210, arrivals 141/252. -/
theorem cell14_arrivals :
    iter 141 74692456210 = 1 ∧ iter 252 672232105889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74692456210 ↔ P 672232105889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74692456210 ≠ iter k 672232105889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3957: u = 27811 + 3957*131072 = 518679715, B = 298759515922, arrivals 181/173. -/
theorem cell16_arrivals :
    iter 181 298759515922 = 1 ∧ iter 173 2688835643297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298759515922 ↔ P 2688835643297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 298759515922 = iter 180 2688835643297 := by
  decide +kernel
/-- Cell 17 at j = 3957: u = 224419 + 3957*262144 = 1037528227, B = 597616258834, arrivals 144/220. -/
theorem cell17_arrivals :
    iter 144 597616258834 = 1 ∧ iter 220 5378546329505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597616258834 ↔ P 5378546329505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 597616258834 = iter 219 5378546329505 := by
  decide +kernel
/-- Cell 18 at j = 3957: u = 93347 + 3957*524288 = 2074700963, B = 1195027754770, arrivals 256/213. -/
theorem cell18_arrivals :
    iter 256 1195027754770 = 1 ∧ iter 213 10755249792929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1195027754770 ↔ P 10755249792929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1195027754770 ≠ iter k 10755249792929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3957: u = 409824419 + 3957*452984832 = 1792870804643, B = 1032693583474450, arrivals 150/150. -/
theorem cell28_arrivals :
    iter 150 1032693583474450 = 1 ∧ iter 150 9294242251270049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032693583474450 ↔ P 9294242251270049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 105, value 225632. -/
theorem cell28_meet : iter 105 1032693583474450 = iter 105 9294242251270049 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3957: [0, 7, 8, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4558546 ≠ iter k 41026913 ∧
    iter k 583503634 ≠ iter k 5251532705 ∧
    iter k 1167208210 ≠ iter k 10504873889 ∧
    iter k 4667961106 ≠ iter k 42011649953 ∧
    iter k 9336418066 ≠ iter k 84027762593 ∧
    iter k 74692456210 ≠ iter k 672232105889 ∧
    iter k 1195027754770 ≠ iter k 10755249792929 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3957
