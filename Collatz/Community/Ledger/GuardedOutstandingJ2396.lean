set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2396.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2396, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2396 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2396.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2396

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










/-- Cell 0 at j = 2396: u = 0 + 2396*2 = 4792, B = 2760274, arrivals 131/169. -/
theorem cell0_arrivals :
    iter 131 2760274 = 1 ∧ iter 169 24842465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2760274 ↔ P 24842465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2760274 = iter 168 24842465 := by
  decide +kernel
/-- Cell 1 at j = 2396: u = 1 + 2396*4 = 9585, B = 5521042, arrivals 59/143. -/
theorem cell1_arrivals :
    iter 59 5521042 = 1 ∧ iter 143 49689377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5521042 ↔ P 49689377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5521042 = iter 142 49689377 := by
  decide +kernel
/-- Cell 2 at j = 2396: u = 7 + 2396*8 = 19175, B = 11044882, arrivals 95/198. -/
theorem cell2_arrivals :
    iter 95 11044882 = 1 ∧ iter 198 99403937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11044882 ↔ P 99403937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11044882 ≠ iter k 99403937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2396: u = 11 + 2396*16 = 38347, B = 22087954, arrivals 256/199. -/
theorem cell3_arrivals :
    iter 256 22087954 = 1 ∧ iter 199 198791585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22087954 ↔ P 198791585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22087954 ≠ iter k 198791585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2396: u = 19 + 2396*32 = 76691, B = 44174098, arrivals 97/257. -/
theorem cell4_arrivals :
    iter 97 44174098 = 1 ∧ iter 257 397566881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44174098 ↔ P 397566881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 256, value 2. -/
theorem cell4_meet : iter 256 44174098 = iter 256 397566881 := by
  decide +kernel
/-- Cell 5 at j = 2396: u = 3 + 2396*64 = 153347, B = 88327954, arrivals 117/71. -/
theorem cell5_arrivals :
    iter 117 88327954 = 1 ∧ iter 71 794951585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88327954 ↔ P 794951585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 116, value 2. -/
theorem cell5_meet : iter 116 88327954 = iter 116 794951585 := by
  decide +kernel
/-- Cell 6 at j = 2396: u = 99 + 2396*128 = 306787, B = 176709394, arrivals 129/129. -/
theorem cell6_arrivals :
    iter 129 176709394 = 1 ∧ iter 129 1590384545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176709394 ↔ P 1590384545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 996239. -/
theorem cell6_meet : iter 36 176709394 = iter 36 1590384545 := by
  decide +kernel
/-- Cell 7 at j = 2396: u = 35 + 2396*256 = 613411, B = 353324818, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 353324818 = 1 ∧ iter 119 3179923361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353324818 ↔ P 3179923361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35372378. -/
theorem cell7_meet : iter 16 353324818 = iter 16 3179923361 := by
  decide +kernel
/-- Cell 8 at j = 2396: u = 419 + 2396*512 = 1227171, B = 706850578, arrivals 101/204. -/
theorem cell8_arrivals :
    iter 101 706850578 = 1 ∧ iter 204 6361655201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706850578 ↔ P 6361655201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 706850578 ≠ iter k 6361655201 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2396: u = 675 + 2396*1024 = 2454179, B = 1413607186, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 1413607186 = 1 ∧ iter 102 12722464673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1413607186 ↔ P 12722464673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 22388960. -/
theorem cell9_meet : iter 25 1413607186 = iter 25 12722464673 := by
  decide +kernel
/-- Cell 10 at j = 2396: u = 163 + 2396*2048 = 4907171, B = 2826530578, arrivals 141/103. -/
theorem cell10_arrivals :
    iter 141 2826530578 = 1 ∧ iter 103 25438775201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2826530578 ↔ P 25438775201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 140, value 2. -/
theorem cell10_meet : iter 140 2826530578 = iter 140 25438775201 := by
  decide +kernel
/-- Cell 11 at j = 2396: u = 1187 + 2396*4096 = 9815203, B = 5653557010, arrivals 150/226. -/
theorem cell11_arrivals :
    iter 150 5653557010 = 1 ∧ iter 226 50882013089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5653557010 ↔ P 50882013089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 225, value 2. -/
theorem cell11_meet : iter 225 5653557010 = iter 225 50882013089 := by
  decide +kernel
/-- Cell 12 at j = 2396: u = 7331 + 2396*8192 = 19635363, B = 11309969170, arrivals 105/124. -/
theorem cell12_arrivals :
    iter 105 11309969170 = 1 ∧ iter 124 101789722529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11309969170 ↔ P 101789722529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11309969170 ≠ iter k 101789722529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2396: u = 3235 + 2396*16384 = 39259299, B = 22613356306, arrivals 125/152. -/
theorem cell13_arrivals :
    iter 125 22613356306 = 1 ∧ iter 152 203520206753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22613356306 ↔ P 203520206753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22613356306 ≠ iter k 203520206753 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2396: u = 11427 + 2396*32768 = 78523555, B = 45229567762, arrivals 229/267. -/
theorem cell14_arrivals :
    iter 229 45229567762 = 1 ∧ iter 267 407066109857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45229567762 ↔ P 407066109857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 266, value 2. -/
theorem cell14_meet : iter 266 45229567762 = iter 266 407066109857 := by
  decide +kernel
/-- Cell 16 at j = 2396: u = 27811 + 2396*131072 = 314076323, B = 180907962130, arrivals 155/128. -/
theorem cell16_arrivals :
    iter 155 180907962130 = 1 ∧ iter 128 1628171659169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180907962130 ↔ P 1628171659169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 180907962130 ≠ iter k 1628171659169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2396: u = 224419 + 2396*262144 = 628321443, B = 361913151250, arrivals 232/159. -/
theorem cell17_arrivals :
    iter 232 361913151250 = 1 ∧ iter 159 3257218361249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361913151250 ↔ P 3257218361249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 361913151250 ≠ iter k 3257218361249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2396: u = 93347 + 2396*524288 = 1256287395, B = 723621539602, arrivals 279/160. -/
theorem cell18_arrivals :
    iter 279 723621539602 = 1 ∧ iter 160 6512593856417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723621539602 ↔ P 6512593856417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 723621539602 ≠ iter k 6512593856417 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2396: u = 409824419 + 2396*452984832 = 1085761481891, B = 625398613569298, arrivals 165/219. -/
theorem cell28_arrivals :
    iter 165 625398613569298 = 1 ∧ iter 219 5628587522123681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625398613569298 ↔ P 5628587522123681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 218, value 2. -/
theorem cell28_meet : iter 218 625398613569298 = iter 218 5628587522123681 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2396: [2, 3, 8, 12, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11044882 ≠ iter k 99403937 ∧
    iter k 22087954 ≠ iter k 198791585 ∧
    iter k 706850578 ≠ iter k 6361655201 ∧
    iter k 11309969170 ≠ iter k 101789722529 ∧
    iter k 22613356306 ≠ iter k 203520206753 ∧
    iter k 180907962130 ≠ iter k 1628171659169 ∧
    iter k 361913151250 ≠ iter k 3257218361249 ∧
    iter k 723621539602 ≠ iter k 6512593856417 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2396
