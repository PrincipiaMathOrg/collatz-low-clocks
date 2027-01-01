set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2645.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2645, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2645 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2645.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2645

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










/-- Cell 0 at j = 2645: u = 0 + 2645*2 = 5290, B = 3047122, arrivals 63/120. -/
theorem cell0_arrivals :
    iter 63 3047122 = 1 ∧ iter 120 27424097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3047122 ↔ P 27424097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3047122 ≠ iter k 27424097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2645: u = 1 + 2645*4 = 10581, B = 6094738, arrivals 156/175. -/
theorem cell1_arrivals :
    iter 156 6094738 = 1 ∧ iter 175 54852641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6094738 ↔ P 54852641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6094738 ≠ iter k 54852641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2645: u = 7 + 2645*8 = 21167, B = 12192274, arrivals 92/149. -/
theorem cell2_arrivals :
    iter 92 12192274 = 1 ∧ iter 149 109730465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12192274 ↔ P 109730465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12192274 ≠ iter k 109730465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2645: u = 11 + 2645*16 = 42331, B = 24382738, arrivals 150/66. -/
theorem cell3_arrivals :
    iter 150 24382738 = 1 ∧ iter 66 219444641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24382738 ↔ P 219444641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 24382738 = iter 149 219444641 := by
  decide +kernel
/-- Cell 4 at j = 2645: u = 19 + 2645*32 = 84659, B = 48763666, arrivals 132/151. -/
theorem cell4_arrivals :
    iter 132 48763666 = 1 ∧ iter 151 438872993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48763666 ↔ P 438872993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48763666 ≠ iter k 438872993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2645: u = 3 + 2645*64 = 169283, B = 97507090, arrivals 217/152. -/
theorem cell5_arrivals :
    iter 217 97507090 = 1 ∧ iter 152 877563809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97507090 ↔ P 877563809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97507090 ≠ iter k 877563809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2645: u = 99 + 2645*128 = 338659, B = 195067666, arrivals 161/96. -/
theorem cell6_arrivals :
    iter 161 195067666 = 1 ∧ iter 96 1755608993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195067666 ↔ P 1755608993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 195067666 ≠ iter k 1755608993 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2645: u = 35 + 2645*256 = 677155, B = 390041362, arrivals 162/173. -/
theorem cell7_arrivals :
    iter 162 390041362 = 1 ∧ iter 173 3510372257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390041362 ↔ P 3510372257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 390041362 ≠ iter k 3510372257 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2645: u = 419 + 2645*512 = 1354659, B = 780283666, arrivals 163/239. -/
theorem cell8_arrivals :
    iter 163 780283666 = 1 ∧ iter 239 7022552993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780283666 ↔ P 7022552993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 238, value 2. -/
theorem cell8_meet : iter 238 780283666 = iter 238 7022552993 := by
  decide +kernel
/-- Cell 9 at j = 2645: u = 675 + 2645*1024 = 2709155, B = 1560473362, arrivals 183/183. -/
theorem cell9_arrivals :
    iter 183 1560473362 = 1 ∧ iter 183 14044260257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1560473362 ↔ P 14044260257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 32953403. -/
theorem cell9_meet : iter 23 1560473362 = iter 23 14044260257 := by
  decide +kernel
/-- Cell 10 at j = 2645: u = 163 + 2645*2048 = 5417123, B = 3120262930, arrivals 203/130. -/
theorem cell10_arrivals :
    iter 203 3120262930 = 1 ∧ iter 130 28082366369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3120262930 ↔ P 28082366369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3120262930 ≠ iter k 28082366369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2645: u = 1187 + 2645*4096 = 10835107, B = 6241021714, arrivals 169/139. -/
theorem cell11_arrivals :
    iter 169 6241021714 = 1 ∧ iter 139 56169195425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6241021714 ↔ P 56169195425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 6241021714 = iter 168 56169195425 := by
  decide +kernel
/-- Cell 12 at j = 2645: u = 7331 + 2645*8192 = 21675171, B = 12484898578, arrivals 102/167. -/
theorem cell12_arrivals :
    iter 102 12484898578 = 1 ∧ iter 167 112364087201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12484898578 ↔ P 112364087201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12484898578 ≠ iter k 112364087201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2645: u = 3235 + 2645*16384 = 43338915, B = 24963215122, arrivals 168/198. -/
theorem cell13_arrivals :
    iter 168 24963215122 = 1 ∧ iter 198 224668936097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24963215122 ↔ P 224668936097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 24963215122 = iter 197 224668936097 := by
  decide +kernel
/-- Cell 14 at j = 2645: u = 11427 + 2645*32768 = 86682787, B = 49929285394, arrivals 172/188. -/
theorem cell14_arrivals :
    iter 172 49929285394 = 1 ∧ iter 188 449363568545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49929285394 ↔ P 449363568545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 49929285394 = iter 187 449363568545 := by
  decide +kernel
/-- Cell 16 at j = 2645: u = 27811 + 2645*131072 = 346713251, B = 199706832658, arrivals 171/228. -/
theorem cell16_arrivals :
    iter 171 199706832658 = 1 ∧ iter 228 1797361493921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199706832658 ↔ P 1797361493921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 199706832658 ≠ iter k 1797361493921 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2645: u = 224419 + 2645*262144 = 693595299, B = 399510892306, arrivals 210/248. -/
theorem cell17_arrivals :
    iter 210 399510892306 = 1 ∧ iter 248 3595598030753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399510892306 ↔ P 3595598030753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 399510892306 = iter 247 3595598030753 := by
  decide +kernel
/-- Cell 18 at j = 2645: u = 93347 + 2645*524288 = 1386835107, B = 798817021714, arrivals 192/165. -/
theorem cell18_arrivals :
    iter 192 798817021714 = 1 ∧ iter 165 7189353195425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 798817021714 ↔ P 7189353195425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 798817021714 ≠ iter k 7189353195425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2645: u = 409824419 + 2645*452984832 = 1198554705059, B = 690367510114066, arrivals 151/151. -/
theorem cell28_arrivals :
    iter 151 690367510114066 = 1 ∧ iter 151 6213307591026593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690367510114066 ↔ P 6213307591026593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 20271311948. -/
theorem cell28_meet : iter 42 690367510114066 = iter 42 6213307591026593 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 2645: [0, 1, 2, 4, 5, 6, 7, 10, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3047122 ≠ iter k 27424097 ∧
    iter k 6094738 ≠ iter k 54852641 ∧
    iter k 12192274 ≠ iter k 109730465 ∧
    iter k 48763666 ≠ iter k 438872993 ∧
    iter k 97507090 ≠ iter k 877563809 ∧
    iter k 195067666 ≠ iter k 1755608993 ∧
    iter k 390041362 ≠ iter k 3510372257 ∧
    iter k 3120262930 ≠ iter k 28082366369 ∧
    iter k 12484898578 ≠ iter k 112364087201 ∧
    iter k 199706832658 ≠ iter k 1797361493921 ∧
    iter k 798817021714 ≠ iter k 7189353195425 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2645
