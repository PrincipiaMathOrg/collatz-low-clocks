set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1266.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1266, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1266 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1266.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1266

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










/-- Cell 0 at j = 1266: u = 0 + 1266*2 = 2532, B = 1458514, arrivals 111/114. -/
theorem cell0_arrivals :
    iter 111 1458514 = 1 ∧ iter 114 13126625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1458514 ↔ P 13126625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1458514 ≠ iter k 13126625 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1266: u = 1 + 1266*4 = 5065, B = 2917522, arrivals 112/158. -/
theorem cell1_arrivals :
    iter 112 2917522 = 1 ∧ iter 158 26257697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2917522 ↔ P 26257697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 2917522 = iter 157 26257697 := by
  decide +kernel
/-- Cell 2 at j = 1266: u = 7 + 1266*8 = 10135, B = 5837842, arrivals 113/205. -/
theorem cell2_arrivals :
    iter 113 5837842 = 1 ∧ iter 205 52540577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5837842 ↔ P 52540577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 204, value 2. -/
theorem cell2_meet : iter 204 5837842 = iter 204 52540577 := by
  decide +kernel
/-- Cell 3 at j = 1266: u = 11 + 1266*16 = 20267, B = 11673874, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 11673874 = 1 ∧ iter 149 105064865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11673874 ↔ P 105064865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 1999100. -/
theorem cell3_meet : iter 39 11673874 = iter 39 105064865 := by
  decide +kernel
/-- Cell 4 at j = 1266: u = 19 + 1266*32 = 40531, B = 23345938, arrivals 69/142. -/
theorem cell4_arrivals :
    iter 69 23345938 = 1 ∧ iter 142 210113441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23345938 ↔ P 210113441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23345938 ≠ iter k 210113441 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1266: u = 3 + 1266*64 = 81027, B = 46671634, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 46671634 = 1 ∧ iter 135 420044705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46671634 ↔ P 420044705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 789365. -/
theorem cell5_meet : iter 36 46671634 = iter 36 420044705 := by
  decide +kernel
/-- Cell 6 at j = 1266: u = 99 + 1266*128 = 162147, B = 93396754, arrivals 163/209. -/
theorem cell6_arrivals :
    iter 163 93396754 = 1 ∧ iter 209 840570785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93396754 ↔ P 840570785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 93396754 = iter 208 840570785 := by
  decide +kernel
/-- Cell 7 at j = 1266: u = 35 + 1266*256 = 324131, B = 186699538, arrivals 145/121. -/
theorem cell7_arrivals :
    iter 145 186699538 = 1 ∧ iter 121 1680295841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186699538 ↔ P 1680295841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 144, value 2. -/
theorem cell7_meet : iter 144 186699538 = iter 144 1680295841 := by
  decide +kernel
/-- Cell 8 at j = 1266: u = 419 + 1266*512 = 648611, B = 373600018, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 373600018 = 1 ∧ iter 146 3362400161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373600018 ↔ P 3362400161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 63116192. -/
theorem cell8_meet : iter 20 373600018 = iter 20 3362400161 := by
  decide +kernel
/-- Cell 9 at j = 1266: u = 675 + 1266*1024 = 1297059, B = 747106066, arrivals 74/74. -/
theorem cell9_arrivals :
    iter 74 747106066 = 1 ∧ iter 74 6723954593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747106066 ↔ P 6723954593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 39935693. -/
theorem cell9_meet : iter 28 747106066 = iter 28 6723954593 := by
  decide +kernel
/-- Cell 10 at j = 1266: u = 163 + 1266*2048 = 2592931, B = 1493528338, arrivals 124/140. -/
theorem cell10_arrivals :
    iter 124 1493528338 = 1 ∧ iter 140 13441755041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1493528338 ↔ P 13441755041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 1493528338 = iter 139 13441755041 := by
  decide +kernel
/-- Cell 11 at j = 1266: u = 1187 + 1266*4096 = 5186723, B = 2987552530, arrivals 195/125. -/
theorem cell11_arrivals :
    iter 195 2987552530 = 1 ∧ iter 125 26887972769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2987552530 ↔ P 26887972769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 2987552530 = iter 194 26887972769 := by
  decide +kernel
/-- Cell 12 at j = 1266: u = 7331 + 1266*8192 = 10378403, B = 5977960210, arrivals 126/126. -/
theorem cell12_arrivals :
    iter 126 5977960210 = 1 ∧ iter 126 53801641889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5977960210 ↔ P 53801641889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 73, value 285005. -/
theorem cell12_meet : iter 73 5977960210 = iter 73 53801641889 := by
  decide +kernel
/-- Cell 13 at j = 1266: u = 3235 + 1266*16384 = 20745379, B = 11949338386, arrivals 189/197. -/
theorem cell13_arrivals :
    iter 189 11949338386 = 1 ∧ iter 197 107544045473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11949338386 ↔ P 107544045473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 11949338386 = iter 196 107544045473 := by
  decide +kernel
/-- Cell 14 at j = 1266: u = 11427 + 1266*32768 = 41495715, B = 23901531922, arrivals 125/163. -/
theorem cell14_arrivals :
    iter 125 23901531922 = 1 ∧ iter 163 215113787297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23901531922 ↔ P 215113787297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 23901531922 = iter 162 215113787297 := by
  decide +kernel
/-- Cell 16 at j = 1266: u = 27811 + 1266*131072 = 165964963, B = 95595818770, arrivals 238/130. -/
theorem cell16_arrivals :
    iter 238 95595818770 = 1 ∧ iter 130 860362368929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95595818770 ↔ P 860362368929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 237, value 2. -/
theorem cell16_meet : iter 237 95595818770 = iter 237 860362368929 := by
  decide +kernel
/-- Cell 17 at j = 1266: u = 224419 + 1266*262144 = 332098723, B = 191288864530, arrivals 239/131. -/
theorem cell17_arrivals :
    iter 239 191288864530 = 1 ∧ iter 131 1721599780769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191288864530 ↔ P 1721599780769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 191288864530 = iter 238 1721599780769 := by
  decide +kernel
/-- Cell 18 at j = 1266: u = 93347 + 1266*524288 = 663841955, B = 382372966162, arrivals 156/194. -/
theorem cell18_arrivals :
    iter 156 382372966162 = 1 ∧ iter 194 3441356695457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382372966162 ↔ P 3441356695457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 382372966162 = iter 193 3441356695457 := by
  decide +kernel
/-- Cell 28 at j = 1266: u = 409824419 + 1266*452984832 = 573888621731, B = 330559846117138, arrivals 137/188. -/
theorem cell28_arrivals :
    iter 137 330559846117138 = 1 ∧ iter 188 2975038615054241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330559846117138 ↔ P 2975038615054241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 330559846117138 ≠ iter k 2975038615054241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 1266: [0, 4, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1458514 ≠ iter k 13126625 ∧
    iter k 23345938 ≠ iter k 210113441 ∧
    iter k 330559846117138 ≠ iter k 2975038615054241 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1266
