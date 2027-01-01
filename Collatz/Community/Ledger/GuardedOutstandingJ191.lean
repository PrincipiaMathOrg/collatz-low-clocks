set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 191.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 191, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 191 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 191.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ191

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










/-- Cell 0 at j = 191: u = 0 + 191*2 = 382, B = 220114, arrivals 121/129. -/
theorem cell0_arrivals :
    iter 121 220114 = 1 ∧ iter 129 1981025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220114 ↔ P 1981025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 128, value 2. -/
theorem cell0_meet : iter 128 220114 = iter 128 1981025 := by
  decide +kernel
/-- Cell 1 at j = 191: u = 1 + 191*4 = 765, B = 440722, arrivals 103/122. -/
theorem cell1_arrivals :
    iter 103 440722 = 1 ∧ iter 122 3966497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440722 ↔ P 3966497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 440722 ≠ iter k 3966497 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 191: u = 7 + 191*8 = 1535, B = 884242, arrivals 50/112. -/
theorem cell2_arrivals :
    iter 50 884242 = 1 ∧ iter 112 7958177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884242 ↔ P 7958177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 884242 = iter 111 7958177 := by
  decide +kernel
/-- Cell 3 at j = 191: u = 11 + 191*16 = 3067, B = 1766674, arrivals 67/86. -/
theorem cell3_arrivals :
    iter 67 1766674 = 1 ∧ iter 86 15900065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1766674 ↔ P 15900065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1766674 ≠ iter k 15900065 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 191: u = 19 + 191*32 = 6131, B = 3531538, arrivals 90/90. -/
theorem cell4_arrivals :
    iter 90 3531538 = 1 ∧ iter 90 31783841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3531538 ↔ P 31783841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 95681. -/
theorem cell4_meet : iter 48 3531538 = iter 48 31783841 := by
  decide +kernel
/-- Cell 5 at j = 191: u = 3 + 191*64 = 12227, B = 7042834, arrivals 134/210. -/
theorem cell5_arrivals :
    iter 134 7042834 = 1 ∧ iter 210 63385505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7042834 ↔ P 63385505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 209, value 2. -/
theorem cell5_meet : iter 209 7042834 = iter 209 63385505 := by
  decide +kernel
/-- Cell 6 at j = 191: u = 99 + 191*128 = 24547, B = 14139154, arrivals 116/127. -/
theorem cell6_arrivals :
    iter 116 14139154 = 1 ∧ iter 127 127252385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14139154 ↔ P 127252385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 14139154 ≠ iter k 127252385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 191: u = 35 + 191*256 = 48931, B = 28184338, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 28184338 = 1 ∧ iter 90 253659041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28184338 ↔ P 253659041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 6348638. -/
theorem cell7_meet : iter 18 28184338 = iter 18 253659041 := by
  decide +kernel
/-- Cell 8 at j = 191: u = 419 + 191*512 = 98211, B = 56569618, arrivals 110/194. -/
theorem cell8_arrivals :
    iter 110 56569618 = 1 ∧ iter 194 509126561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56569618 ↔ P 509126561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 193, value 2. -/
theorem cell8_meet : iter 193 56569618 = iter 193 509126561 := by
  decide +kernel
/-- Cell 9 at j = 191: u = 675 + 191*1024 = 196259, B = 113045266, arrivals 92/130. -/
theorem cell9_arrivals :
    iter 92 113045266 = 1 ∧ iter 130 1017407393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113045266 ↔ P 1017407393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 129, value 2. -/
theorem cell9_meet : iter 129 113045266 = iter 129 1017407393 := by
  decide +kernel
/-- Cell 10 at j = 191: u = 163 + 191*2048 = 391331, B = 225406738, arrivals 139/139. -/
theorem cell10_arrivals :
    iter 139 225406738 = 1 ∧ iter 139 2028660641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225406738 ↔ P 2028660641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 48, value 2035550. -/
theorem cell10_meet : iter 48 225406738 = iter 48 2028660641 := by
  decide +kernel
/-- Cell 11 at j = 191: u = 1187 + 191*4096 = 783523, B = 451309330, arrivals 94/124. -/
theorem cell11_arrivals :
    iter 94 451309330 = 1 ∧ iter 124 4061783969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451309330 ↔ P 4061783969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 123, value 2. -/
theorem cell11_meet : iter 123 451309330 = iter 123 4061783969 := by
  decide +kernel
/-- Cell 12 at j = 191: u = 7331 + 191*8192 = 1572003, B = 905473810, arrivals 60/179. -/
theorem cell12_arrivals :
    iter 60 905473810 = 1 ∧ iter 179 8149264289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905473810 ↔ P 8149264289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 905473810 ≠ iter k 8149264289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 191: u = 3235 + 191*16384 = 3132579, B = 1804365586, arrivals 126/126. -/
theorem cell13_arrivals :
    iter 126 1804365586 = 1 ∧ iter 126 16239290273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1804365586 ↔ P 16239290273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 78, value 8066. -/
theorem cell13_meet : iter 78 1804365586 = iter 78 16239290273 := by
  decide +kernel
/-- Cell 14 at j = 191: u = 11427 + 191*32768 = 6270115, B = 3611586322, arrivals 127/146. -/
theorem cell14_arrivals :
    iter 127 3611586322 = 1 ∧ iter 146 32504276897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3611586322 ↔ P 32504276897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3611586322 ≠ iter k 32504276897 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 191: u = 27811 + 191*131072 = 25062563, B = 14436036370, arrivals 164/156. -/
theorem cell16_arrivals :
    iter 164 14436036370 = 1 ∧ iter 156 129924327329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14436036370 ↔ P 129924327329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 163, value 2. -/
theorem cell16_meet : iter 163 14436036370 = iter 163 129924327329 := by
  decide +kernel
/-- Cell 17 at j = 191: u = 224419 + 191*262144 = 50293923, B = 28969299730, arrivals 100/241. -/
theorem cell17_arrivals :
    iter 100 28969299730 = 1 ∧ iter 241 260723697569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28969299730 ↔ P 260723697569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 28969299730 ≠ iter k 260723697569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 191: u = 93347 + 191*524288 = 100232355, B = 57733836562, arrivals 185/147. -/
theorem cell18_arrivals :
    iter 185 57733836562 = 1 ∧ iter 147 519604529057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57733836562 ↔ P 519604529057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 2. -/
theorem cell18_meet : iter 184 57733836562 = iter 184 519604529057 := by
  decide +kernel
/-- Cell 28 at j = 191: u = 409824419 + 191*452984832 = 86929927331, B = 50071638142738, arrivals 171/255. -/
theorem cell28_arrivals :
    iter 171 50071638142738 = 1 ∧ iter 255 450644743284641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50071638142738 ↔ P 450644743284641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 254, value 2. -/
theorem cell28_meet : iter 254 50071638142738 = iter 254 450644743284641 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 191: [1, 3, 6, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 440722 ≠ iter k 3966497 ∧
    iter k 1766674 ≠ iter k 15900065 ∧
    iter k 14139154 ≠ iter k 127252385 ∧
    iter k 905473810 ≠ iter k 8149264289 ∧
    iter k 3611586322 ≠ iter k 32504276897 ∧
    iter k 28969299730 ≠ iter k 260723697569 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ191
