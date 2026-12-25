set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1783.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1783, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1783 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1783.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1783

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










/-- Cell 0 at j = 1783: u = 0 + 1783*2 = 3566, B = 2054098, arrivals 75/110. -/
theorem cell0_arrivals :
    iter 75 2054098 = 1 ∧ iter 110 18486881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2054098 ↔ P 18486881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2054098 ≠ iter k 18486881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1783: u = 1 + 1783*4 = 7133, B = 4108690, arrivals 130/187. -/
theorem cell1_arrivals :
    iter 130 4108690 = 1 ∧ iter 187 36978209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4108690 ↔ P 36978209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4108690 ≠ iter k 36978209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1783: u = 7 + 1783*8 = 14271, B = 8220178, arrivals 142/131. -/
theorem cell2_arrivals :
    iter 142 8220178 = 1 ∧ iter 131 73981601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8220178 ↔ P 73981601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8220178 ≠ iter k 73981601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1783: u = 11 + 1783*16 = 28539, B = 16438546, arrivals 75/75. -/
theorem cell3_arrivals :
    iter 75 16438546 = 1 ∧ iter 75 147946913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16438546 ↔ P 147946913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 585803. -/
theorem cell3_meet : iter 27 16438546 = iter 27 147946913 := by
  decide +kernel
/-- Cell 4 at j = 1783: u = 19 + 1783*32 = 57075, B = 32875282, arrivals 76/95. -/
theorem cell4_arrivals :
    iter 76 32875282 = 1 ∧ iter 95 295877537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32875282 ↔ P 295877537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32875282 ≠ iter k 295877537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1783: u = 3 + 1783*64 = 114115, B = 65730322, arrivals 153/80. -/
theorem cell5_arrivals :
    iter 153 65730322 = 1 ∧ iter 80 591572897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65730322 ↔ P 591572897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 65730322 ≠ iter k 591572897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1783: u = 99 + 1783*128 = 228323, B = 131514130, arrivals 116/116. -/
theorem cell6_arrivals :
    iter 116 131514130 = 1 ∧ iter 116 1183627169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131514130 ↔ P 1183627169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 2111366. -/
theorem cell6_meet : iter 44 131514130 = iter 44 1183627169 := by
  decide +kernel
/-- Cell 7 at j = 1783: u = 35 + 1783*256 = 456483, B = 262934290, arrivals 136/82. -/
theorem cell7_arrivals :
    iter 136 262934290 = 1 ∧ iter 82 2366408609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262934290 ↔ P 2366408609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 135, value 2. -/
theorem cell7_meet : iter 135 262934290 = iter 135 2366408609 := by
  decide +kernel
/-- Cell 8 at j = 1783: u = 419 + 1783*512 = 913315, B = 526069522, arrivals 221/148. -/
theorem cell8_arrivals :
    iter 221 526069522 = 1 ∧ iter 148 4734625697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526069522 ↔ P 4734625697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 526069522 ≠ iter k 4734625697 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1783: u = 675 + 1783*1024 = 1826467, B = 1052045074, arrivals 84/84. -/
theorem cell9_arrivals :
    iter 84 1052045074 = 1 ∧ iter 84 9468405665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052045074 ↔ P 9468405665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 16662476. -/
theorem cell9_meet : iter 25 1052045074 = iter 25 9468405665 := by
  decide +kernel
/-- Cell 10 at j = 1783: u = 163 + 1783*2048 = 3651747, B = 2103406354, arrivals 112/120. -/
theorem cell10_arrivals :
    iter 112 2103406354 = 1 ∧ iter 120 18930657185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2103406354 ↔ P 18930657185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 119, value 2. -/
theorem cell10_meet : iter 119 2103406354 = iter 119 18930657185 := by
  decide +kernel
/-- Cell 11 at j = 1783: u = 1187 + 1783*4096 = 7304355, B = 4207308562, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 4207308562 = 1 ∧ iter 159 37865777057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4207308562 ↔ P 37865777057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 47439173. -/
theorem cell11_meet : iter 35 4207308562 = iter 35 37865777057 := by
  decide +kernel
/-- Cell 12 at j = 1783: u = 7331 + 1783*8192 = 14613667, B = 8417472274, arrivals 233/198. -/
theorem cell12_arrivals :
    iter 233 8417472274 = 1 ∧ iter 198 75757250465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8417472274 ↔ P 75757250465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8417472274 ≠ iter k 75757250465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1783: u = 3235 + 1783*16384 = 29215907, B = 16828362514, arrivals 137/137. -/
theorem cell13_arrivals :
    iter 137 16828362514 = 1 ∧ iter 137 151455262625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16828362514 ↔ P 151455262625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 116, value 8588. -/
theorem cell13_meet : iter 116 16828362514 = iter 116 151455262625 := by
  decide +kernel
/-- Cell 14 at j = 1783: u = 11427 + 1783*32768 = 58436771, B = 33659580178, arrivals 138/138. -/
theorem cell14_arrivals :
    iter 138 33659580178 = 1 ∧ iter 138 302936221601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33659580178 ↔ P 302936221601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 68, value 1901918. -/
theorem cell14_meet : iter 68 33659580178 = iter 68 302936221601 := by
  decide +kernel
/-- Cell 16 at j = 1783: u = 27811 + 1783*131072 = 233729187, B = 134628011794, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 134628011794 = 1 ∧ iter 183 1211652106145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134628011794 ↔ P 1211652106145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 17788916. -/
theorem cell16_meet : iter 43 134628011794 = iter 43 1211652106145 := by
  decide +kernel
/-- Cell 17 at j = 1783: u = 224419 + 1783*262144 = 467627171, B = 269353250578, arrivals 157/241. -/
theorem cell17_arrivals :
    iter 157 269353250578 = 1 ∧ iter 241 2424179255201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269353250578 ↔ P 2424179255201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 240, value 2. -/
theorem cell17_meet : iter 240 269353250578 = iter 240 2424179255201 := by
  decide +kernel
/-- Cell 18 at j = 1783: u = 93347 + 1783*524288 = 934898851, B = 538501738258, arrivals 109/142. -/
theorem cell18_arrivals :
    iter 109 538501738258 = 1 ∧ iter 142 4846515644321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538501738258 ↔ P 4846515644321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 538501738258 ≠ iter k 4846515644321 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1783: u = 409824419 + 1783*452984832 = 808081779875, B = 465455105208082, arrivals 147/163. -/
theorem cell28_arrivals :
    iter 147 465455105208082 = 1 ∧ iter 163 4189095946872737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465455105208082 ↔ P 4189095946872737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 162, value 2. -/
theorem cell28_meet : iter 162 465455105208082 = iter 162 4189095946872737 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1783: [0, 1, 2, 4, 5, 8, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2054098 ≠ iter k 18486881 ∧
    iter k 4108690 ≠ iter k 36978209 ∧
    iter k 8220178 ≠ iter k 73981601 ∧
    iter k 32875282 ≠ iter k 295877537 ∧
    iter k 65730322 ≠ iter k 591572897 ∧
    iter k 526069522 ≠ iter k 4734625697 ∧
    iter k 8417472274 ≠ iter k 75757250465 ∧
    iter k 538501738258 ≠ iter k 4846515644321 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1783
