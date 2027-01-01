set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3560.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3560, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3560 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3560.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3560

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










/-- Cell 0 at j = 3560: u = 0 + 3560*2 = 7120, B = 4101202, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 4101202 = 1 ∧ iter 84 36910817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4101202 ↔ P 36910817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 60, value 2198. -/
theorem cell0_meet : iter 60 4101202 = iter 60 36910817 := by
  decide +kernel
/-- Cell 1 at j = 3560: u = 1 + 3560*4 = 14241, B = 8202898, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 8202898 = 1 ∧ iter 85 73826081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8202898 ↔ P 73826081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 194879. -/
theorem cell1_meet : iter 26 8202898 = iter 26 73826081 := by
  decide +kernel
/-- Cell 2 at j = 3560: u = 7 + 3560*8 = 28487, B = 16408594, arrivals 75/113. -/
theorem cell2_arrivals :
    iter 75 16408594 = 1 ∧ iter 113 147677345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16408594 ↔ P 147677345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 16408594 = iter 112 147677345 := by
  decide +kernel
/-- Cell 3 at j = 3560: u = 11 + 3560*16 = 56971, B = 32815378, arrivals 198/87. -/
theorem cell3_arrivals :
    iter 198 32815378 = 1 ∧ iter 87 295338401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32815378 ↔ P 295338401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32815378 ≠ iter k 295338401 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3560: u = 19 + 3560*32 = 113939, B = 65628946, arrivals 88/145. -/
theorem cell4_arrivals :
    iter 88 65628946 = 1 ∧ iter 145 590660513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65628946 ↔ P 590660513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65628946 ≠ iter k 590660513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3560: u = 3 + 3560*64 = 227843, B = 131237650, arrivals 219/127. -/
theorem cell5_arrivals :
    iter 219 131237650 = 1 ∧ iter 127 1181138849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131237650 ↔ P 1181138849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 218, value 2. -/
theorem cell5_meet : iter 218 131237650 = iter 218 1181138849 := by
  decide +kernel
/-- Cell 6 at j = 3560: u = 99 + 3560*128 = 455779, B = 262528786, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 262528786 = 1 ∧ iter 136 2362759073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262528786 ↔ P 2362759073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 61, value 290. -/
theorem cell6_meet : iter 61 262528786 = iter 61 2362759073 := by
  decide +kernel
/-- Cell 7 at j = 3560: u = 35 + 3560*256 = 911395, B = 524963602, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 524963602 = 1 ∧ iter 91 4724672417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524963602 ↔ P 4724672417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52555637. -/
theorem cell7_meet : iter 16 524963602 = iter 16 4724672417 := by
  decide +kernel
/-- Cell 8 at j = 3560: u = 419 + 3560*512 = 1823139, B = 1050128146, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1050128146 = 1 ∧ iter 119 9451153313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050128146 ↔ P 9451153313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 78848543. -/
theorem cell8_meet : iter 18 1050128146 = iter 18 9451153313 := by
  decide +kernel
/-- Cell 9 at j = 3560: u = 675 + 3560*1024 = 3646115, B = 2100162322, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2100162322 = 1 ∧ iter 120 18901460897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2100162322 ↔ P 18901460897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 66525482. -/
theorem cell9_meet : iter 24 2100162322 = iter 24 18901460897 := by
  decide +kernel
/-- Cell 10 at j = 3560: u = 163 + 3560*2048 = 7291043, B = 4199640850, arrivals 94/94. -/
theorem cell10_arrivals :
    iter 94 4199640850 = 1 ∧ iter 94 37796767649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4199640850 ↔ P 37796767649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 47, value 312140. -/
theorem cell10_meet : iter 47 4199640850 = iter 47 37796767649 := by
  decide +kernel
/-- Cell 11 at j = 3560: u = 1187 + 3560*4096 = 14582947, B = 8399777554, arrivals 225/225. -/
theorem cell11_arrivals :
    iter 225 8399777554 = 1 ∧ iter 225 75597997985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8399777554 ↔ P 75597997985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 37416701. -/
theorem cell11_meet : iter 30 8399777554 = iter 30 75597997985 := by
  decide +kernel
/-- Cell 12 at j = 3560: u = 7331 + 3560*8192 = 29170851, B = 16802410258, arrivals 123/123. -/
theorem cell12_arrivals :
    iter 123 16802410258 = 1 ∧ iter 123 151221692321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16802410258 ↔ P 151221692321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 79, value 337952. -/
theorem cell12_meet : iter 79 16802410258 = iter 79 151221692321 := by
  decide +kernel
/-- Cell 13 at j = 3560: u = 3235 + 3560*16384 = 58330275, B = 33598238482, arrivals 170/173. -/
theorem cell13_arrivals :
    iter 170 33598238482 = 1 ∧ iter 173 302384146337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33598238482 ↔ P 302384146337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33598238482 ≠ iter k 302384146337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3560: u = 11427 + 3560*32768 = 116665507, B = 67199332114, arrivals 228/139. -/
theorem cell14_arrivals :
    iter 228 67199332114 = 1 ∧ iter 139 604793989025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67199332114 ↔ P 604793989025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67199332114 ≠ iter k 604793989025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3560: u = 27811 + 3560*131072 = 466644131, B = 268787019538, arrivals 138/141. -/
theorem cell16_arrivals :
    iter 138 268787019538 = 1 ∧ iter 141 2419083175841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268787019538 ↔ P 2419083175841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 268787019538 ≠ iter k 2419083175841 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3560: u = 224419 + 3560*262144 = 933457059, B = 537671266066, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 537671266066 = 1 ∧ iter 158 4839041394593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537671266066 ↔ P 4839041394593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 129, value 911. -/
theorem cell17_meet : iter 129 537671266066 = iter 129 4839041394593 := by
  decide +kernel
/-- Cell 18 at j = 3560: u = 93347 + 3560*524288 = 1866558627, B = 1075137769234, arrivals 148/186. -/
theorem cell18_arrivals :
    iter 148 1075137769234 = 1 ∧ iter 186 9676239923105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1075137769234 ↔ P 9676239923105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 1075137769234 = iter 185 9676239923105 := by
  decide +kernel
/-- Cell 28 at j = 3560: u = 409824419 + 3560*452984832 = 1613035826339, B = 929108635971346, arrivals 237/229. -/
theorem cell28_arrivals :
    iter 237 929108635971346 = 1 ∧ iter 229 8361977723742113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929108635971346 ↔ P 8361977723742113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 929108635971346 = iter 236 8361977723742113 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3560: [3, 4, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32815378 ≠ iter k 295338401 ∧
    iter k 65628946 ≠ iter k 590660513 ∧
    iter k 33598238482 ≠ iter k 302384146337 ∧
    iter k 67199332114 ≠ iter k 604793989025 ∧
    iter k 268787019538 ≠ iter k 2419083175841 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3560
