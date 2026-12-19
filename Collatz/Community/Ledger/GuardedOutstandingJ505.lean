set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 505.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 505, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 505 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 505.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ505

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










/-- Cell 0 at j = 505: u = 0 + 505*2 = 1010, B = 581842, arrivals 35/124. -/
theorem cell0_arrivals :
    iter 35 581842 = 1 ∧ iter 124 5236577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581842 ↔ P 5236577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 581842 ≠ iter k 5236577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 505: u = 1 + 505*4 = 2021, B = 1164178, arrivals 52/163. -/
theorem cell1_arrivals :
    iter 52 1164178 = 1 ∧ iter 163 10477601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164178 ↔ P 10477601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1164178 ≠ iter k 10477601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 505: u = 7 + 505*8 = 4047, B = 2331154, arrivals 126/191. -/
theorem cell2_arrivals :
    iter 126 2331154 = 1 ∧ iter 191 20980385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2331154 ↔ P 20980385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2331154 ≠ iter k 20980385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 505: u = 11 + 505*16 = 8091, B = 4660498, arrivals 192/173. -/
theorem cell3_arrivals :
    iter 192 4660498 = 1 ∧ iter 173 41944481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4660498 ↔ P 41944481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4660498 ≠ iter k 41944481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 505: u = 19 + 505*32 = 16179, B = 9319186, arrivals 147/166. -/
theorem cell4_arrivals :
    iter 147 9319186 = 1 ∧ iter 166 83872673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9319186 ↔ P 83872673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9319186 ≠ iter k 83872673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 505: u = 3 + 505*64 = 32323, B = 18618130, arrivals 186/148. -/
theorem cell5_arrivals :
    iter 186 18618130 = 1 ∧ iter 148 167563169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18618130 ↔ P 167563169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 185, value 2. -/
theorem cell5_meet : iter 185 18618130 = iter 185 167563169 := by
  decide +kernel
/-- Cell 6 at j = 505: u = 99 + 505*128 = 64739, B = 37289746, arrivals 92/92. -/
theorem cell6_arrivals :
    iter 92 37289746 = 1 ∧ iter 92 335607713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37289746 ↔ P 335607713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 4199834. -/
theorem cell6_meet : iter 19 37289746 = iter 19 335607713 := by
  decide +kernel
/-- Cell 7 at j = 505: u = 35 + 505*256 = 129315, B = 74485522, arrivals 93/93. -/
theorem cell7_arrivals :
    iter 93 74485522 = 1 ∧ iter 93 670369697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74485522 ↔ P 670369697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 11185445. -/
theorem cell7_meet : iter 17 74485522 = iter 17 670369697 := by
  decide +kernel
/-- Cell 8 at j = 505: u = 419 + 505*512 = 258979, B = 149171986, arrivals 216/178. -/
theorem cell8_arrivals :
    iter 216 149171986 = 1 ∧ iter 178 1342547873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149171986 ↔ P 1342547873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 215, value 2. -/
theorem cell8_meet : iter 215 149171986 = iter 215 1342547873 := by
  decide +kernel
/-- Cell 9 at j = 505: u = 675 + 505*1024 = 517795, B = 298250002, arrivals 95/179. -/
theorem cell9_arrivals :
    iter 95 298250002 = 1 ∧ iter 179 2684250017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298250002 ↔ P 2684250017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 178, value 2. -/
theorem cell9_meet : iter 178 298250002 = iter 178 2684250017 := by
  decide +kernel
/-- Cell 10 at j = 505: u = 163 + 505*2048 = 1034403, B = 595816210, arrivals 145/142. -/
theorem cell10_arrivals :
    iter 145 595816210 = 1 ∧ iter 142 5362345889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595816210 ↔ P 5362345889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 595816210 ≠ iter k 5362345889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 505: u = 1187 + 505*4096 = 2069667, B = 1192128274, arrivals 135/135. -/
theorem cell11_arrivals :
    iter 135 1192128274 = 1 ∧ iter 135 10729154465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192128274 ↔ P 10729154465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 18881138. -/
theorem cell11_meet : iter 25 1192128274 = iter 25 10729154465 := by
  decide +kernel
/-- Cell 12 at j = 505: u = 7331 + 505*8192 = 4144291, B = 2387111698, arrivals 182/147. -/
theorem cell12_arrivals :
    iter 182 2387111698 = 1 ∧ iter 147 21484005281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2387111698 ↔ P 21484005281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2387111698 ≠ iter k 21484005281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 505: u = 3235 + 505*16384 = 8277155, B = 4767641362, arrivals 118/197. -/
theorem cell13_arrivals :
    iter 118 4767641362 = 1 ∧ iter 197 42908772257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4767641362 ↔ P 42908772257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4767641362 ≠ iter k 42908772257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 505: u = 11427 + 505*32768 = 16559267, B = 9538137874, arrivals 203/138. -/
theorem cell14_arrivals :
    iter 203 9538137874 = 1 ∧ iter 138 85843240865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9538137874 ↔ P 85843240865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9538137874 ≠ iter k 85843240865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 505: u = 27811 + 505*131072 = 66219171, B = 38142242578, arrivals 102/148. -/
theorem cell16_arrivals :
    iter 102 38142242578 = 1 ∧ iter 148 343280183201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38142242578 ↔ P 343280183201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 147, value 2. -/
theorem cell16_meet : iter 147 38142242578 = iter 147 343280183201 := by
  decide +kernel
/-- Cell 17 at j = 505: u = 224419 + 505*262144 = 132607139, B = 76381712146, arrivals 179/149. -/
theorem cell17_arrivals :
    iter 179 76381712146 = 1 ∧ iter 149 687435409313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76381712146 ↔ P 687435409313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 76381712146 = iter 178 687435409313 := by
  decide +kernel
/-- Cell 18 at j = 505: u = 93347 + 505*524288 = 264858787, B = 152558661394, arrivals 142/199. -/
theorem cell18_arrivals :
    iter 142 152558661394 = 1 ∧ iter 199 1373027952545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152558661394 ↔ P 1373027952545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 152558661394 ≠ iter k 1373027952545 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 505: u = 409824419 + 505*452984832 = 229167164579, B = 132000286797586, arrivals 231/231. -/
theorem cell28_arrivals :
    iter 231 132000286797586 = 1 ∧ iter 231 1188002581178273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132000286797586 ↔ P 1188002581178273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 3875934125. -/
theorem cell28_meet : iter 42 132000286797586 = iter 42 1188002581178273 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 505: [0, 1, 2, 3, 4, 10, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 581842 ≠ iter k 5236577 ∧
    iter k 1164178 ≠ iter k 10477601 ∧
    iter k 2331154 ≠ iter k 20980385 ∧
    iter k 4660498 ≠ iter k 41944481 ∧
    iter k 9319186 ≠ iter k 83872673 ∧
    iter k 595816210 ≠ iter k 5362345889 ∧
    iter k 2387111698 ≠ iter k 21484005281 ∧
    iter k 4767641362 ≠ iter k 42908772257 ∧
    iter k 9538137874 ≠ iter k 85843240865 ∧
    iter k 152558661394 ≠ iter k 1373027952545 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ505
