set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 520.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 520, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 520 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 520.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ520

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










/-- Cell 0 at j = 520: u = 0 + 520*2 = 1040, B = 599122, arrivals 67/170. -/
theorem cell0_arrivals :
    iter 67 599122 = 1 ∧ iter 170 5392097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599122 ↔ P 5392097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 599122 ≠ iter k 5392097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 520: u = 1 + 520*4 = 2081, B = 1198738, arrivals 125/79. -/
theorem cell1_arrivals :
    iter 125 1198738 = 1 ∧ iter 79 10788641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198738 ↔ P 10788641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 2. -/
theorem cell1_meet : iter 124 1198738 = iter 124 10788641 := by
  decide +kernel
/-- Cell 2 at j = 520: u = 7 + 520*8 = 4167, B = 2400274, arrivals 64/164. -/
theorem cell2_arrivals :
    iter 64 2400274 = 1 ∧ iter 164 21602465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2400274 ↔ P 21602465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 163, value 2. -/
theorem cell2_meet : iter 163 2400274 = iter 163 21602465 := by
  decide +kernel
/-- Cell 3 at j = 520: u = 11 + 520*16 = 8331, B = 4798738, arrivals 81/146. -/
theorem cell3_arrivals :
    iter 81 4798738 = 1 ∧ iter 146 43188641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4798738 ↔ P 43188641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4798738 ≠ iter k 43188641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 520: u = 19 + 520*32 = 16659, B = 9595666, arrivals 82/117. -/
theorem cell4_arrivals :
    iter 82 9595666 = 1 ∧ iter 117 86360993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9595666 ↔ P 86360993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9595666 ≠ iter k 86360993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 520: u = 3 + 520*64 = 33283, B = 19171090, arrivals 175/129. -/
theorem cell5_arrivals :
    iter 175 19171090 = 1 ∧ iter 129 172539809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19171090 ↔ P 172539809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 174, value 2. -/
theorem cell5_meet : iter 174 19171090 = iter 174 172539809 := by
  decide +kernel
/-- Cell 6 at j = 520: u = 99 + 520*128 = 66659, B = 38395666, arrivals 68/68. -/
theorem cell6_arrivals :
    iter 68 38395666 = 1 ∧ iter 68 345560993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38395666 ↔ P 345560993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 865856. -/
theorem cell6_meet : iter 34 38395666 = iter 34 345560993 := by
  decide +kernel
/-- Cell 7 at j = 520: u = 35 + 520*256 = 133155, B = 76697362, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 76697362 = 1 ∧ iter 158 690276257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76697362 ↔ P 690276257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7678397. -/
theorem cell7_meet : iter 16 76697362 = iter 16 690276257 := by
  decide +kernel
/-- Cell 8 at j = 520: u = 419 + 520*512 = 266659, B = 153595666, arrivals 178/178. -/
theorem cell8_arrivals :
    iter 178 153595666 = 1 ∧ iter 178 1382360993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153595666 ↔ P 1382360993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 11532683. -/
theorem cell8_meet : iter 18 153595666 = iter 18 1382360993 := by
  decide +kernel
/-- Cell 9 at j = 520: u = 675 + 520*1024 = 533155, B = 307097362, arrivals 71/71. -/
theorem cell9_arrivals :
    iter 71 307097362 = 1 ∧ iter 71 2763876257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307097362 ↔ P 2763876257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 6485150. -/
theorem cell9_meet : iter 23 307097362 = iter 23 2763876257 := by
  decide +kernel
/-- Cell 10 at j = 520: u = 163 + 520*2048 = 1065123, B = 613510930, arrivals 180/199. -/
theorem cell10_arrivals :
    iter 180 613510930 = 1 ∧ iter 199 5521598369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613510930 ↔ P 5521598369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 613510930 ≠ iter k 5521598369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 520: u = 1187 + 520*4096 = 2131107, B = 1227517714, arrivals 162/105. -/
theorem cell11_arrivals :
    iter 162 1227517714 = 1 ∧ iter 105 11047659425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227517714 ↔ P 11047659425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1227517714 ≠ iter k 11047659425 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 520: u = 7331 + 520*8192 = 4267171, B = 2457890578, arrivals 109/209. -/
theorem cell12_arrivals :
    iter 109 2457890578 = 1 ∧ iter 209 22121015201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2457890578 ↔ P 22121015201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 208, value 2. -/
theorem cell12_meet : iter 208 2457890578 = iter 208 22121015201 := by
  decide +kernel
/-- Cell 13 at j = 520: u = 3235 + 520*16384 = 8522915, B = 4909199122, arrivals 107/175. -/
theorem cell13_arrivals :
    iter 107 4909199122 = 1 ∧ iter 175 44182792097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4909199122 ↔ P 44182792097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 174, value 2. -/
theorem cell13_meet : iter 174 4909199122 = iter 174 44182792097 := by
  decide +kernel
/-- Cell 14 at j = 520: u = 11427 + 520*32768 = 17050787, B = 9821253394, arrivals 108/119. -/
theorem cell14_arrivals :
    iter 108 9821253394 = 1 ∧ iter 119 88391280545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9821253394 ↔ P 88391280545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9821253394 ≠ iter k 88391280545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 520: u = 27811 + 520*131072 = 68185251, B = 39274704658, arrivals 186/178. -/
theorem cell16_arrivals :
    iter 186 39274704658 = 1 ∧ iter 178 353472341921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39274704658 ↔ P 353472341921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 185, value 2. -/
theorem cell16_meet : iter 185 39274704658 = iter 185 353472341921 := by
  decide +kernel
/-- Cell 17 at j = 520: u = 224419 + 520*262144 = 136539299, B = 78646636306, arrivals 149/163. -/
theorem cell17_arrivals :
    iter 149 78646636306 = 1 ∧ iter 163 707819726753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78646636306 ↔ P 707819726753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 78646636306 = iter 162 707819726753 := by
  decide +kernel
/-- Cell 18 at j = 520: u = 93347 + 520*524288 = 272723107, B = 157088509714, arrivals 164/234. -/
theorem cell18_arrivals :
    iter 164 157088509714 = 1 ∧ iter 234 1413796587425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157088509714 ↔ P 1413796587425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 233, value 2. -/
theorem cell18_meet : iter 233 157088509714 = iter 233 1413796587425 := by
  decide +kernel
/-- Cell 28 at j = 520: u = 409824419 + 520*452984832 = 235961937059, B = 135914075746066, arrivals 239/185. -/
theorem cell28_arrivals :
    iter 239 135914075746066 = 1 ∧ iter 185 1223226681714593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135914075746066 ↔ P 1223226681714593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 238, value 2. -/
theorem cell28_meet : iter 238 135914075746066 = iter 238 1223226681714593 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 520: [0, 3, 4, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 599122 ≠ iter k 5392097 ∧
    iter k 4798738 ≠ iter k 43188641 ∧
    iter k 9595666 ≠ iter k 86360993 ∧
    iter k 613510930 ≠ iter k 5521598369 ∧
    iter k 1227517714 ≠ iter k 11047659425 ∧
    iter k 9821253394 ≠ iter k 88391280545 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ520
