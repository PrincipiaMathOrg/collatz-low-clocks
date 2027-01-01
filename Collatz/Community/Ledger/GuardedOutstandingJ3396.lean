set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3396.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3396, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3396 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3396.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3396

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










/-- Cell 0 at j = 3396: u = 0 + 3396*2 = 6792, B = 3912274, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 3912274 = 1 ∧ iter 103 35210465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3912274 ↔ P 35210465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 88, value 38. -/
theorem cell0_meet : iter 88 3912274 = iter 88 35210465 := by
  decide +kernel
/-- Cell 1 at j = 3396: u = 1 + 3396*4 = 13585, B = 7825042, arrivals 66/161. -/
theorem cell1_arrivals :
    iter 66 7825042 = 1 ∧ iter 161 70425377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7825042 ↔ P 70425377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7825042 ≠ iter k 70425377 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3396: u = 7 + 3396*8 = 27175, B = 15652882, arrivals 105/105. -/
theorem cell2_arrivals :
    iter 105 15652882 = 1 ∧ iter 105 140875937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15652882 ↔ P 140875937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 64, value 4718. -/
theorem cell2_meet : iter 64 15652882 = iter 64 140875937 := by
  decide +kernel
/-- Cell 3 at j = 3396: u = 11 + 3396*16 = 54347, B = 31303954, arrivals 155/106. -/
theorem cell3_arrivals :
    iter 155 31303954 = 1 ∧ iter 106 281735585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31303954 ↔ P 281735585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31303954 ≠ iter k 281735585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3396: u = 19 + 3396*32 = 108691, B = 62606098, arrivals 145/107. -/
theorem cell4_arrivals :
    iter 145 62606098 = 1 ∧ iter 107 563454881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62606098 ↔ P 563454881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 62606098 = iter 144 563454881 := by
  decide +kernel
/-- Cell 5 at j = 3396: u = 3 + 3396*64 = 217347, B = 125191954, arrivals 173/157. -/
theorem cell5_arrivals :
    iter 173 125191954 = 1 ∧ iter 157 1126727585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125191954 ↔ P 1126727585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 125191954 = iter 172 1126727585 := by
  decide +kernel
/-- Cell 6 at j = 3396: u = 99 + 3396*128 = 434787, B = 250437394, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 250437394 = 1 ∧ iter 109 2253936545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250437394 ↔ P 2253936545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 7932944. -/
theorem cell6_meet : iter 24 250437394 = iter 24 2253936545 := by
  decide +kernel
/-- Cell 7 at j = 3396: u = 35 + 3396*256 = 869411, B = 500780818, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 500780818 = 1 ∧ iter 110 4507027361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500780818 ↔ P 4507027361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50134628. -/
theorem cell7_meet : iter 16 500780818 = iter 16 4507027361 := by
  decide +kernel
/-- Cell 8 at j = 3396: u = 419 + 3396*512 = 1739171, B = 1001762578, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 1001762578 = 1 ∧ iter 141 9015863201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001762578 ↔ P 9015863201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 2510066. -/
theorem cell8_meet : iter 34 1001762578 = iter 34 9015863201 := by
  decide +kernel
/-- Cell 9 at j = 3396: u = 675 + 3396*1024 = 3478179, B = 2003431186, arrivals 96/158. -/
theorem cell9_arrivals :
    iter 96 2003431186 = 1 ∧ iter 158 18030880673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2003431186 ↔ P 18030880673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 2003431186 = iter 157 18030880673 := by
  decide +kernel
/-- Cell 10 at j = 3396: u = 163 + 3396*2048 = 6955171, B = 4006178578, arrivals 113/151. -/
theorem cell10_arrivals :
    iter 113 4006178578 = 1 ∧ iter 151 36055607201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4006178578 ↔ P 36055607201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 4006178578 = iter 150 36055607201 := by
  decide +kernel
/-- Cell 11 at j = 3396: u = 1187 + 3396*4096 = 13911203, B = 8012853010, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 8012853010 = 1 ∧ iter 171 72115677089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8012853010 ↔ P 72115677089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 190363466. -/
theorem cell11_meet : iter 26 8012853010 = iter 26 72115677089 := by
  decide +kernel
/-- Cell 12 at j = 3396: u = 7331 + 3396*8192 = 27827363, B = 16028561170, arrivals 115/218. -/
theorem cell12_arrivals :
    iter 115 16028561170 = 1 ∧ iter 218 144257050529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16028561170 ↔ P 144257050529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16028561170 ≠ iter k 144257050529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3396: u = 3235 + 3396*16384 = 55643299, B = 32050540306, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 32050540306 = 1 ∧ iter 146 288454862753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32050540306 ↔ P 288454862753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 406556225. -/
theorem cell13_meet : iter 38 32050540306 = iter 38 288454862753 := by
  decide +kernel
/-- Cell 14 at j = 3396: u = 11427 + 3396*32768 = 111291555, B = 64103935762, arrivals 101/163. -/
theorem cell14_arrivals :
    iter 101 64103935762 = 1 ∧ iter 163 576935421857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64103935762 ↔ P 576935421857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 64103935762 = iter 162 576935421857 := by
  decide +kernel
/-- Cell 16 at j = 3396: u = 27811 + 3396*131072 = 445148323, B = 256405434130, arrivals 222/222. -/
theorem cell16_arrivals :
    iter 222 256405434130 = 1 ∧ iter 222 2307648907169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256405434130 ↔ P 2307648907169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 1219673963. -/
theorem cell16_meet : iter 41 256405434130 = iter 41 2307648907169 := by
  decide +kernel
/-- Cell 17 at j = 3396: u = 224419 + 3396*262144 = 890465443, B = 512908095250, arrivals 150/158. -/
theorem cell17_arrivals :
    iter 150 512908095250 = 1 ∧ iter 158 4616172857249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512908095250 ↔ P 4616172857249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 512908095250 = iter 157 4616172857249 := by
  decide +kernel
/-- Cell 18 at j = 3396: u = 93347 + 3396*524288 = 1780575395, B = 1025611427602, arrivals 151/167. -/
theorem cell18_arrivals :
    iter 151 1025611427602 = 1 ∧ iter 167 9230502848417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025611427602 ↔ P 9230502848417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1025611427602 = iter 166 9230502848417 := by
  decide +kernel
/-- Cell 28 at j = 3396: u = 409824419 + 3396*452984832 = 1538746313891, B = 886317876801298, arrivals 172/240. -/
theorem cell28_arrivals :
    iter 172 886317876801298 = 1 ∧ iter 240 7976860891211681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886317876801298 ↔ P 7976860891211681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 886317876801298 = iter 239 7976860891211681 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3396: [1, 3, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7825042 ≠ iter k 70425377 ∧
    iter k 31303954 ≠ iter k 281735585 ∧
    iter k 16028561170 ≠ iter k 144257050529 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3396
