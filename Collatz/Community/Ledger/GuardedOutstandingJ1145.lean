set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1145.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1145, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1145 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1145.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1145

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










/-- Cell 0 at j = 1145: u = 0 + 1145*2 = 2290, B = 1319122, arrivals 130/98. -/
theorem cell0_arrivals :
    iter 130 1319122 = 1 ∧ iter 98 11872097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1319122 ↔ P 11872097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 1319122 = iter 129 11872097 := by
  decide +kernel
/-- Cell 1 at j = 1145: u = 1 + 1145*4 = 4581, B = 2638738, arrivals 69/188. -/
theorem cell1_arrivals :
    iter 69 2638738 = 1 ∧ iter 188 23748641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2638738 ↔ P 23748641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2638738 ≠ iter k 23748641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1145: u = 7 + 1145*8 = 9167, B = 5280274, arrivals 105/254. -/
theorem cell2_arrivals :
    iter 105 5280274 = 1 ∧ iter 254 47522465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5280274 ↔ P 47522465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5280274 ≠ iter k 47522465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1145: u = 11 + 1145*16 = 18331, B = 10558738, arrivals 209/125. -/
theorem cell3_arrivals :
    iter 209 10558738 = 1 ∧ iter 125 95028641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10558738 ↔ P 95028641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 208, value 2. -/
theorem cell3_meet : iter 208 10558738 = iter 208 95028641 := by
  decide +kernel
/-- Cell 4 at j = 1145: u = 19 + 1145*32 = 36659, B = 21115666, arrivals 102/72. -/
theorem cell4_arrivals :
    iter 102 21115666 = 1 ∧ iter 72 190040993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21115666 ↔ P 190040993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 101, value 2. -/
theorem cell4_meet : iter 101 21115666 = iter 101 190040993 := by
  decide +kernel
/-- Cell 5 at j = 1145: u = 3 + 1145*64 = 73283, B = 42211090, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 42211090 = 1 ∧ iter 89 379899809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42211090 ↔ P 379899809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 4512692. -/
theorem cell5_meet : iter 27 42211090 = iter 27 379899809 := by
  decide +kernel
/-- Cell 6 at j = 1145: u = 99 + 1145*128 = 146659, B = 84475666, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 84475666 = 1 ∧ iter 90 760280993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84475666 ↔ P 760280993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 9514244. -/
theorem cell6_meet : iter 19 84475666 = iter 19 760280993 := by
  decide +kernel
/-- Cell 7 at j = 1145: u = 35 + 1145*256 = 293155, B = 168857362, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 168857362 = 1 ∧ iter 129 1519716257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168857362 ↔ P 1519716257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 25357205. -/
theorem cell7_meet : iter 17 168857362 = iter 17 1519716257 := by
  decide +kernel
/-- Cell 8 at j = 1145: u = 419 + 1145*512 = 586659, B = 337915666, arrivals 138/92. -/
theorem cell8_arrivals :
    iter 138 337915666 = 1 ∧ iter 92 3041240993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337915666 ↔ P 3041240993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 337915666 = iter 137 3041240993 := by
  decide +kernel
/-- Cell 9 at j = 1145: u = 675 + 1145*1024 = 1173155, B = 675737362, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 675737362 = 1 ∧ iter 139 6081636257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 675737362 ↔ P 6081636257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 117, value 173. -/
theorem cell9_meet : iter 117 675737362 = iter 117 6081636257 := by
  decide +kernel
/-- Cell 10 at j = 1145: u = 163 + 1145*2048 = 2345123, B = 1350790930, arrivals 78/178. -/
theorem cell10_arrivals :
    iter 78 1350790930 = 1 ∧ iter 178 12157118369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1350790930 ↔ P 12157118369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 1350790930 = iter 177 12157118369 := by
  decide +kernel
/-- Cell 11 at j = 1145: u = 1187 + 1145*4096 = 4691107, B = 2702077714, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 2702077714 = 1 ∧ iter 198 24318699425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2702077714 ↔ P 24318699425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 42795983. -/
theorem cell11_meet : iter 25 2702077714 = iter 25 24318699425 := by
  decide +kernel
/-- Cell 12 at j = 1145: u = 7331 + 1145*8192 = 9387171, B = 5407010578, arrivals 199/172. -/
theorem cell12_arrivals :
    iter 199 5407010578 = 1 ∧ iter 172 48663095201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5407010578 ↔ P 48663095201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5407010578 ≠ iter k 48663095201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1145: u = 3235 + 1145*16384 = 18762915, B = 10807439122, arrivals 81/127. -/
theorem cell13_arrivals :
    iter 81 10807439122 = 1 ∧ iter 127 97266952097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10807439122 ↔ P 97266952097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 2. -/
theorem cell13_meet : iter 126 10807439122 = iter 126 97266952097 := by
  decide +kernel
/-- Cell 14 at j = 1145: u = 11427 + 1145*32768 = 37530787, B = 21617733394, arrivals 112/144. -/
theorem cell14_arrivals :
    iter 112 21617733394 = 1 ∧ iter 144 194559600545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21617733394 ↔ P 194559600545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 2. -/
theorem cell14_meet : iter 143 21617733394 = iter 143 194559600545 := by
  decide +kernel
/-- Cell 16 at j = 1145: u = 27811 + 1145*131072 = 150105251, B = 86460624658, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 86460624658 = 1 ∧ iter 146 778145621921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86460624658 ↔ P 778145621921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 64189622. -/
theorem cell16_meet : iter 31 86460624658 = iter 31 778145621921 := by
  decide +kernel
/-- Cell 17 at j = 1145: u = 224419 + 1145*262144 = 300379299, B = 173018476306, arrivals 101/147. -/
theorem cell17_arrivals :
    iter 101 173018476306 = 1 ∧ iter 147 1557166286753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173018476306 ↔ P 1557166286753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 173018476306 = iter 146 1557166286753 := by
  decide +kernel
/-- Cell 18 at j = 1145: u = 93347 + 1145*524288 = 600403107, B = 345832189714, arrivals 140/148. -/
theorem cell18_arrivals :
    iter 140 345832189714 = 1 ∧ iter 148 3112489707425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345832189714 ↔ P 3112489707425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 2. -/
theorem cell18_meet : iter 147 345832189714 = iter 147 3112489707425 := by
  decide +kernel
/-- Cell 28 at j = 1145: u = 409824419 + 1145*452984832 = 519077457059, B = 298988615266066, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 298988615266066 = 1 ∧ iter 191 2690897537394593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298988615266066 ↔ P 2690897537394593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 176, value 38. -/
theorem cell28_meet : iter 176 298988615266066 = iter 176 2690897537394593 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1145: [1, 2, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2638738 ≠ iter k 23748641 ∧
    iter k 5280274 ≠ iter k 47522465 ∧
    iter k 5407010578 ≠ iter k 48663095201 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1145
