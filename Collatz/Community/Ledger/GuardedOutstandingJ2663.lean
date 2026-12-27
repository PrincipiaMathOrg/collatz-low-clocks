set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2663.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2663, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2663 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2663.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2663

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










/-- Cell 0 at j = 2663: u = 0 + 2663*2 = 5326, B = 3067858, arrivals 147/147. -/
theorem cell0_arrivals :
    iter 147 3067858 = 1 ∧ iter 147 27610721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3067858 ↔ P 27610721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 20. -/
theorem cell0_meet : iter 141 3067858 = iter 141 27610721 := by
  decide +kernel
/-- Cell 1 at j = 2663: u = 1 + 2663*4 = 10653, B = 6136210, arrivals 129/148. -/
theorem cell1_arrivals :
    iter 129 6136210 = 1 ∧ iter 148 55225889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6136210 ↔ P 55225889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6136210 ≠ iter k 55225889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2663: u = 7 + 2663*8 = 21311, B = 12275218, arrivals 73/125. -/
theorem cell2_arrivals :
    iter 73 12275218 = 1 ∧ iter 125 110476961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12275218 ↔ P 110476961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 12275218 = iter 124 110476961 := by
  decide +kernel
/-- Cell 3 at j = 2663: u = 11 + 2663*16 = 42619, B = 24548626, arrivals 74/188. -/
theorem cell3_arrivals :
    iter 74 24548626 = 1 ∧ iter 188 220937633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24548626 ↔ P 220937633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 187, value 2. -/
theorem cell3_meet : iter 187 24548626 = iter 187 220937633 := by
  decide +kernel
/-- Cell 4 at j = 2663: u = 19 + 2663*32 = 85235, B = 49095442, arrivals 151/127. -/
theorem cell4_arrivals :
    iter 151 49095442 = 1 ∧ iter 127 441858977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49095442 ↔ P 441858977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 49095442 = iter 150 441858977 := by
  decide +kernel
/-- Cell 5 at j = 2663: u = 3 + 2663*64 = 170435, B = 98170642, arrivals 152/128. -/
theorem cell5_arrivals :
    iter 152 98170642 = 1 ∧ iter 128 883535777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98170642 ↔ P 883535777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 2. -/
theorem cell5_meet : iter 151 98170642 = iter 151 883535777 := by
  decide +kernel
/-- Cell 6 at j = 2663: u = 99 + 2663*128 = 340963, B = 196394770, arrivals 161/77. -/
theorem cell6_arrivals :
    iter 161 196394770 = 1 ∧ iter 77 1767552929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196394770 ↔ P 1767552929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 196394770 = iter 160 1767552929 := by
  decide +kernel
/-- Cell 7 at j = 2663: u = 35 + 2663*256 = 681763, B = 392695570, arrivals 108/154. -/
theorem cell7_arrivals :
    iter 108 392695570 = 1 ∧ iter 154 3534260129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392695570 ↔ P 3534260129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 392695570 = iter 153 3534260129 := by
  decide +kernel
/-- Cell 8 at j = 2663: u = 419 + 2663*512 = 1363875, B = 785592082, arrivals 155/117. -/
theorem cell8_arrivals :
    iter 155 785592082 = 1 ∧ iter 117 7070328737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785592082 ↔ P 7070328737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 154, value 2. -/
theorem cell8_meet : iter 154 785592082 = iter 154 7070328737 := by
  decide +kernel
/-- Cell 9 at j = 2663: u = 675 + 2663*1024 = 2727587, B = 1571090194, arrivals 83/110. -/
theorem cell9_arrivals :
    iter 83 1571090194 = 1 ∧ iter 110 14139811745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1571090194 ↔ P 14139811745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1571090194 ≠ iter k 14139811745 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2663: u = 163 + 2663*2048 = 5453987, B = 3141496594, arrivals 130/241. -/
theorem cell10_arrivals :
    iter 130 3141496594 = 1 ∧ iter 241 28273469345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3141496594 ↔ P 28273469345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3141496594 ≠ iter k 28273469345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2663: u = 1187 + 2663*4096 = 10908835, B = 6283489042, arrivals 150/112. -/
theorem cell11_arrivals :
    iter 150 6283489042 = 1 ∧ iter 112 56551401377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6283489042 ↔ P 56551401377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 2. -/
theorem cell11_meet : iter 149 6283489042 = iter 149 56551401377 := by
  decide +kernel
/-- Cell 12 at j = 2663: u = 7331 + 2663*8192 = 21822627, B = 12569833234, arrivals 121/113. -/
theorem cell12_arrivals :
    iter 121 12569833234 = 1 ∧ iter 113 113128499105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12569833234 ↔ P 113128499105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 120, value 2. -/
theorem cell12_meet : iter 120 12569833234 = iter 120 113128499105 := by
  decide +kernel
/-- Cell 13 at j = 2663: u = 3235 + 2663*16384 = 43633827, B = 25133084434, arrivals 206/114. -/
theorem cell13_arrivals :
    iter 206 25133084434 = 1 ∧ iter 114 226197759905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25133084434 ↔ P 226197759905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 25133084434 = iter 205 226197759905 := by
  decide +kernel
/-- Cell 14 at j = 2663: u = 11427 + 2663*32768 = 87272611, B = 50269024018, arrivals 172/199. -/
theorem cell14_arrivals :
    iter 172 50269024018 = 1 ∧ iter 199 452421216161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50269024018 ↔ P 452421216161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50269024018 ≠ iter k 452421216161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2663: u = 27811 + 2663*131072 = 349072547, B = 201065787154, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 201065787154 = 1 ∧ iter 163 1809592084385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201065787154 ↔ P 1809592084385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 157, value 20. -/
theorem cell16_meet : iter 157 201065787154 = iter 157 1809592084385 := by
  decide +kernel
/-- Cell 17 at j = 2663: u = 224419 + 2663*262144 = 698313891, B = 402228801298, arrivals 126/140. -/
theorem cell17_arrivals :
    iter 126 402228801298 = 1 ∧ iter 140 3620059211681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402228801298 ↔ P 3620059211681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 2. -/
theorem cell17_meet : iter 139 402228801298 = iter 139 3620059211681 := by
  decide +kernel
/-- Cell 18 at j = 2663: u = 93347 + 2663*524288 = 1396272291, B = 804252839698, arrivals 127/165. -/
theorem cell18_arrivals :
    iter 127 804252839698 = 1 ∧ iter 165 7238275557281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804252839698 ↔ P 7238275557281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 804252839698 = iter 164 7238275557281 := by
  decide +kernel
/-- Cell 28 at j = 2663: u = 409824419 + 2663*452984832 = 1206708432035, B = 695064056852242, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 695064056852242 = 1 ∧ iter 273 6255576511670177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695064056852242 ↔ P 6255576511670177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 11480184560. -/
theorem cell28_meet : iter 46 695064056852242 = iter 46 6255576511670177 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2663: [1, 9, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6136210 ≠ iter k 55225889 ∧
    iter k 1571090194 ≠ iter k 14139811745 ∧
    iter k 3141496594 ≠ iter k 28273469345 ∧
    iter k 50269024018 ≠ iter k 452421216161 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2663
