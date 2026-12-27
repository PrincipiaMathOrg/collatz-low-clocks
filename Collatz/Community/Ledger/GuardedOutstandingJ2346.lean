set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2346.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2346, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2346 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2346.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2346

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










/-- Cell 0 at j = 2346: u = 0 + 2346*2 = 4692, B = 2702674, arrivals 96/131. -/
theorem cell0_arrivals :
    iter 96 2702674 = 1 ∧ iter 131 24324065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2702674 ↔ P 24324065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2702674 ≠ iter k 24324065 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2346: u = 1 + 2346*4 = 9385, B = 5405842, arrivals 151/151. -/
theorem cell1_arrivals :
    iter 151 5405842 = 1 ∧ iter 151 48652577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5405842 ↔ P 48652577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 85, value 47. -/
theorem cell1_meet : iter 85 5405842 = iter 85 48652577 := by
  decide +kernel
/-- Cell 2 at j = 2346: u = 7 + 2346*8 = 18775, B = 10814482, arrivals 68/98. -/
theorem cell2_arrivals :
    iter 68 10814482 = 1 ∧ iter 98 97330337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10814482 ↔ P 97330337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 10814482 = iter 97 97330337 := by
  decide +kernel
/-- Cell 3 at j = 2346: u = 11 + 2346*16 = 37547, B = 21627154, arrivals 134/164. -/
theorem cell3_arrivals :
    iter 134 21627154 = 1 ∧ iter 164 194644385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21627154 ↔ P 194644385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 21627154 = iter 163 194644385 := by
  decide +kernel
/-- Cell 4 at j = 2346: u = 19 + 2346*32 = 75091, B = 43252498, arrivals 65/97. -/
theorem cell4_arrivals :
    iter 65 43252498 = 1 ∧ iter 97 389272481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43252498 ↔ P 389272481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 2. -/
theorem cell4_meet : iter 96 43252498 = iter 96 389272481 := by
  decide +kernel
/-- Cell 5 at j = 2346: u = 3 + 2346*64 = 150147, B = 86484754, arrivals 136/82. -/
theorem cell5_arrivals :
    iter 136 86484754 = 1 ∧ iter 82 778362785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86484754 ↔ P 778362785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 135, value 2. -/
theorem cell5_meet : iter 135 86484754 = iter 135 778362785 := by
  decide +kernel
/-- Cell 6 at j = 2346: u = 99 + 2346*128 = 300387, B = 173022994, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 173022994 = 1 ∧ iter 137 1557206945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173022994 ↔ P 1557206945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 14615300. -/
theorem cell6_meet : iter 21 173022994 = iter 21 1557206945 := by
  decide +kernel
/-- Cell 7 at j = 2346: u = 35 + 2346*256 = 600611, B = 345952018, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 345952018 = 1 ∧ iter 157 3113568161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345952018 ↔ P 3113568161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 48, value 4286. -/
theorem cell7_meet : iter 48 345952018 = iter 48 3113568161 := by
  decide +kernel
/-- Cell 8 at j = 2346: u = 419 + 2346*512 = 1201571, B = 692104978, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 692104978 = 1 ∧ iter 158 6228944801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692104978 ↔ P 6228944801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 175386890. -/
theorem cell8_meet : iter 21 692104978 = iter 21 6228944801 := by
  decide +kernel
/-- Cell 9 at j = 2346: u = 675 + 2346*1024 = 2402979, B = 1384115986, arrivals 159/105. -/
theorem cell9_arrivals :
    iter 159 1384115986 = 1 ∧ iter 105 12457043873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1384115986 ↔ P 12457043873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 158, value 2. -/
theorem cell9_meet : iter 158 1384115986 = iter 158 12457043873 := by
  decide +kernel
/-- Cell 10 at j = 2346: u = 163 + 2346*2048 = 4804771, B = 2767548178, arrivals 71/187. -/
theorem cell10_arrivals :
    iter 71 2767548178 = 1 ∧ iter 187 24907933601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2767548178 ↔ P 24907933601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 2767548178 = iter 186 24907933601 := by
  decide +kernel
/-- Cell 11 at j = 2346: u = 1187 + 2346*4096 = 9610403, B = 5535592210, arrivals 264/180. -/
theorem cell11_arrivals :
    iter 264 5535592210 = 1 ∧ iter 180 49820329889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5535592210 ↔ P 49820329889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 263, value 2. -/
theorem cell11_meet : iter 263 5535592210 = iter 263 49820329889 := by
  decide +kernel
/-- Cell 12 at j = 2346: u = 7331 + 2346*8192 = 19225763, B = 11074039570, arrivals 162/124. -/
theorem cell12_arrivals :
    iter 162 11074039570 = 1 ∧ iter 124 99666356129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11074039570 ↔ P 99666356129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 11074039570 = iter 161 99666356129 := by
  decide +kernel
/-- Cell 13 at j = 2346: u = 3235 + 2346*16384 = 38440099, B = 22141497106, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 22141497106 = 1 ∧ iter 144 199273473953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22141497106 ↔ P 199273473953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 11. -/
theorem cell13_meet : iter 134 22141497106 = iter 134 199273473953 := by
  decide +kernel
/-- Cell 14 at j = 2346: u = 11427 + 2346*32768 = 76885155, B = 44285849362, arrivals 191/110. -/
theorem cell14_arrivals :
    iter 191 44285849362 = 1 ∧ iter 110 398572644257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44285849362 ↔ P 398572644257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44285849362 ≠ iter k 398572644257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2346: u = 27811 + 2346*131072 = 307522723, B = 177133088530, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 177133088530 = 1 ∧ iter 147 1594197796769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177133088530 ↔ P 1594197796769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 56236085. -/
theorem cell16_meet : iter 56 177133088530 = iter 56 1594197796769 := by
  decide +kernel
/-- Cell 17 at j = 2346: u = 224419 + 2346*262144 = 615214243, B = 354363404050, arrivals 178/232. -/
theorem cell17_arrivals :
    iter 178 354363404050 = 1 ∧ iter 232 3189270636449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354363404050 ↔ P 3189270636449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 231, value 2. -/
theorem cell17_meet : iter 231 354363404050 = iter 231 3189270636449 := by
  decide +kernel
/-- Cell 18 at j = 2346: u = 93347 + 2346*524288 = 1230072995, B = 708522045202, arrivals 149/149. -/
theorem cell18_arrivals :
    iter 149 708522045202 = 1 ∧ iter 149 6376698406817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708522045202 ↔ P 6376698406817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 88865606. -/
theorem cell18_meet : iter 51 708522045202 = iter 51 6376698406817 := by
  decide +kernel
/-- Cell 28 at j = 2346: u = 409824419 + 2346*452984832 = 1063112240291, B = 612352650407698, arrivals 154/341. -/
theorem cell28_arrivals :
    iter 154 612352650407698 = 1 ∧ iter 341 5511173853669281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612352650407698 ↔ P 5511173853669281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 612352650407698 ≠ iter k 5511173853669281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 2346: [0, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2702674 ≠ iter k 24324065 ∧
    iter k 44285849362 ≠ iter k 398572644257 ∧
    iter k 612352650407698 ≠ iter k 5511173853669281 :=
  ⟨cell0_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2346
