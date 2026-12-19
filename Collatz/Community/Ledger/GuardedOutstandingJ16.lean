set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 16.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 16, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 16 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 16.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ16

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







/-- Cell 0 at j = 16: u = 0 + 16*2 = 32, B = 18514, arrivals 165/119. -/
theorem cell0_arrivals :
    iter 165 18514 = 1 ∧ iter 119 166625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18514 ↔ P 166625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 18514 = iter 164 166625 := by
  decide +kernel
/-- Cell 1 at j = 16: u = 1 + 16*4 = 65, B = 37522, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 37522 = 1 ∧ iter 74 337697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37522 ↔ P 337697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 335. -/
theorem cell1_meet : iter 29 37522 = iter 29 337697 := by
  decide +kernel
/-- Cell 2 at j = 16: u = 7 + 16*8 = 135, B = 77842, arrivals 72/86. -/
theorem cell2_arrivals :
    iter 72 77842 = 1 ∧ iter 86 700577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77842 ↔ P 700577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 85, value 2. -/
theorem cell2_meet : iter 85 77842 = iter 85 700577 := by
  decide +kernel
/-- Cell 3 at j = 16: u = 11 + 16*16 = 267, B = 153874, arrivals 130/103. -/
theorem cell3_arrivals :
    iter 130 153874 = 1 ∧ iter 103 1384865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153874 ↔ P 1384865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 153874 ≠ iter k 1384865 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 16: u = 19 + 16*32 = 531, B = 305938, arrivals 74/66. -/
theorem cell4_arrivals :
    iter 74 305938 = 1 ∧ iter 66 2753441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305938 ↔ P 2753441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 73, value 2. -/
theorem cell4_meet : iter 73 305938 = iter 73 2753441 := by
  decide +kernel
/-- Cell 5 at j = 16: u = 3 + 16*64 = 1027, B = 591634, arrivals 67/151. -/
theorem cell5_arrivals :
    iter 67 591634 = 1 ∧ iter 151 5324705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591634 ↔ P 5324705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 591634 = iter 150 5324705 := by
  decide +kernel
/-- Cell 6 at j = 16: u = 99 + 16*128 = 2147, B = 1236754, arrivals 133/141. -/
theorem cell6_arrivals :
    iter 133 1236754 = 1 ∧ iter 141 11130785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236754 ↔ P 11130785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 1236754 = iter 140 11130785 := by
  decide +kernel
/-- Cell 7 at j = 16: u = 35 + 16*256 = 4131, B = 2379538, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 2379538 = 1 ∧ iter 134 21415841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2379538 ↔ P 21415841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 238223. -/
theorem cell7_meet : iter 16 2379538 = iter 16 21415841 := by
  decide +kernel
/-- Cell 8 at j = 16: u = 419 + 16*512 = 8611, B = 4960018, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 4960018 = 1 ∧ iter 116 44640161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4960018 ↔ P 44640161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 372422. -/
theorem cell8_meet : iter 18 4960018 = iter 18 44640161 := by
  decide +kernel
/-- Cell 9 at j = 16: u = 675 + 16*1024 = 17059, B = 9826066, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 9826066 = 1 ∧ iter 98 88434593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9826066 ↔ P 88434593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 147725. -/
theorem cell9_meet : iter 33 9826066 = iter 33 88434593 := by
  decide +kernel
/-- Cell 10 at j = 16: u = 163 + 16*2048 = 32931, B = 18968338, arrivals 102/175. -/
theorem cell10_arrivals :
    iter 102 18968338 = 1 ∧ iter 175 170715041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18968338 ↔ P 170715041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 18968338 ≠ iter k 170715041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 16: u = 1187 + 16*4096 = 66723, B = 38432530, arrivals 68/103. -/
theorem cell11_arrivals :
    iter 68 38432530 = 1 ∧ iter 103 345892769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38432530 ↔ P 345892769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 38432530 ≠ iter k 345892769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 16: u = 7331 + 16*8192 = 138403, B = 79720210, arrivals 82/177. -/
theorem cell12_arrivals :
    iter 82 79720210 = 1 ∧ iter 177 717481889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79720210 ↔ P 717481889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 79720210 ≠ iter k 717481889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 16: u = 3235 + 16*16384 = 265379, B = 152858386, arrivals 140/170. -/
theorem cell13_arrivals :
    iter 140 152858386 = 1 ∧ iter 170 1375725473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152858386 ↔ P 1375725473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 152858386 = iter 169 1375725473 := by
  decide +kernel
/-- Cell 14 at j = 16: u = 11427 + 16*32768 = 535715, B = 308571922, arrivals 103/141. -/
theorem cell14_arrivals :
    iter 103 308571922 = 1 ∧ iter 141 2777147297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308571922 ↔ P 2777147297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 140, value 2. -/
theorem cell14_meet : iter 140 308571922 = iter 140 2777147297 := by
  decide +kernel
/-- Cell 16 at j = 16: u = 27811 + 16*131072 = 2124963, B = 1223978770, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 1223978770 = 1 ∧ iter 124 11015808929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223978770 ↔ P 11015808929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 88, value 35054. -/
theorem cell16_meet : iter 88 1223978770 = iter 88 11015808929 := by
  decide +kernel
/-- Cell 17 at j = 16: u = 224419 + 16*262144 = 4418723, B = 2545184530, arrivals 125/125. -/
theorem cell17_arrivals :
    iter 125 2545184530 = 1 ∧ iter 125 22906660769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2545184530 ↔ P 22906660769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 79, value 5690. -/
theorem cell17_meet : iter 79 2545184530 = iter 79 22906660769 := by
  decide +kernel
/-- Cell 18 at j = 16: u = 93347 + 16*524288 = 8481955, B = 4885606162, arrivals 191/202. -/
theorem cell18_arrivals :
    iter 191 4885606162 = 1 ∧ iter 202 43970455457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4885606162 ↔ P 43970455457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 4885606162 ≠ iter k 43970455457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 16: u = 409824419 + 16*452984832 = 7657581731, B = 4410767077138, arrivals 191/207. -/
theorem cell28_arrivals :
    iter 191 4410767077138 = 1 ∧ iter 207 39696903694241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4410767077138 ↔ P 39696903694241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 4410767077138 = iter 206 39696903694241 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 16: [3, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 153874 ≠ iter k 1384865 ∧
    iter k 18968338 ≠ iter k 170715041 ∧
    iter k 38432530 ≠ iter k 345892769 ∧
    iter k 79720210 ≠ iter k 717481889 ∧
    iter k 4885606162 ≠ iter k 43970455457 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ16
