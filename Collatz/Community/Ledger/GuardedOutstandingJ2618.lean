set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2618.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2618, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2618 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2618.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2618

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










/-- Cell 0 at j = 2618: u = 0 + 2618*2 = 5236, B = 3016018, arrivals 174/93. -/
theorem cell0_arrivals :
    iter 174 3016018 = 1 ∧ iter 93 27144161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3016018 ↔ P 27144161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3016018 ≠ iter k 27144161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2618: u = 1 + 2618*4 = 10473, B = 6032530, arrivals 148/167. -/
theorem cell1_arrivals :
    iter 148 6032530 = 1 ∧ iter 167 54292769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6032530 ↔ P 54292769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6032530 ≠ iter k 54292769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2618: u = 7 + 2618*8 = 20951, B = 12067858, arrivals 79/149. -/
theorem cell2_arrivals :
    iter 79 12067858 = 1 ∧ iter 149 108610721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12067858 ↔ P 108610721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 12067858 = iter 148 108610721 := by
  decide +kernel
/-- Cell 3 at j = 2618: u = 11 + 2618*16 = 41899, B = 24133906, arrivals 80/115. -/
theorem cell3_arrivals :
    iter 80 24133906 = 1 ∧ iter 115 217205153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24133906 ↔ P 217205153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24133906 ≠ iter k 217205153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2618: u = 19 + 2618*32 = 83795, B = 48266002, arrivals 105/97. -/
theorem cell4_arrivals :
    iter 105 48266002 = 1 ∧ iter 97 434394017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48266002 ↔ P 434394017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 104, value 2. -/
theorem cell4_meet : iter 104 48266002 = iter 104 434394017 := by
  decide +kernel
/-- Cell 5 at j = 2618: u = 3 + 2618*64 = 167555, B = 96511762, arrivals 171/114. -/
theorem cell5_arrivals :
    iter 171 96511762 = 1 ∧ iter 114 868605857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96511762 ↔ P 868605857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96511762 ≠ iter k 868605857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2618: u = 99 + 2618*128 = 335203, B = 193077010, arrivals 107/83. -/
theorem cell6_arrivals :
    iter 107 193077010 = 1 ∧ iter 83 1737693089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193077010 ↔ P 1737693089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 2. -/
theorem cell6_meet : iter 106 193077010 = iter 106 1737693089 := by
  decide +kernel
/-- Cell 7 at j = 2618: u = 35 + 2618*256 = 670243, B = 386060050, arrivals 173/146. -/
theorem cell7_arrivals :
    iter 173 386060050 = 1 ∧ iter 146 3474540449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386060050 ↔ P 3474540449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 386060050 ≠ iter k 3474540449 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2618: u = 419 + 2618*512 = 1340835, B = 772321042, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 772321042 = 1 ∧ iter 120 6950889377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772321042 ↔ P 6950889377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 108, value 416. -/
theorem cell8_meet : iter 108 772321042 = iter 108 6950889377 := by
  decide +kernel
/-- Cell 9 at j = 2618: u = 675 + 2618*1024 = 2681507, B = 1544548114, arrivals 175/221. -/
theorem cell9_arrivals :
    iter 175 1544548114 = 1 ∧ iter 221 13900933025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1544548114 ↔ P 13900933025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 220, value 2. -/
theorem cell9_meet : iter 220 1544548114 = iter 220 13900933025 := by
  decide +kernel
/-- Cell 10 at j = 2618: u = 163 + 2618*2048 = 5361827, B = 3088412434, arrivals 184/176. -/
theorem cell10_arrivals :
    iter 184 3088412434 = 1 ∧ iter 176 27795711905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3088412434 ↔ P 27795711905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 3088412434 = iter 183 27795711905 := by
  decide +kernel
/-- Cell 11 at j = 2618: u = 1187 + 2618*4096 = 10724515, B = 6177320722, arrivals 177/104. -/
theorem cell11_arrivals :
    iter 177 6177320722 = 1 ∧ iter 104 55595886497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6177320722 ↔ P 55595886497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6177320722 ≠ iter k 55595886497 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2618: u = 7331 + 2618*8192 = 21453987, B = 12357496594, arrivals 159/159. -/
theorem cell12_arrivals :
    iter 159 12357496594 = 1 ∧ iter 159 111217469345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12357496594 ↔ P 111217469345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 33, value 20642366. -/
theorem cell12_meet : iter 33 12357496594 = iter 33 111217469345 := by
  decide +kernel
/-- Cell 13 at j = 2618: u = 3235 + 2618*16384 = 42896547, B = 24708411154, arrivals 95/125. -/
theorem cell13_arrivals :
    iter 95 24708411154 = 1 ∧ iter 125 222375700385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24708411154 ↔ P 222375700385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 124, value 2. -/
theorem cell13_meet : iter 124 24708411154 = iter 124 222375700385 := by
  decide +kernel
/-- Cell 14 at j = 2618: u = 11427 + 2618*32768 = 85798051, B = 49419677458, arrivals 126/126. -/
theorem cell14_arrivals :
    iter 126 49419677458 = 1 ∧ iter 126 444777097121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49419677458 ↔ P 444777097121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 62, value 245153. -/
theorem cell14_meet : iter 62 49419677458 = iter 62 444777097121 := by
  decide +kernel
/-- Cell 16 at j = 2618: u = 27811 + 2618*131072 = 343174307, B = 197668400914, arrivals 109/155. -/
theorem cell16_arrivals :
    iter 109 197668400914 = 1 ∧ iter 155 1779015608225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197668400914 ↔ P 1779015608225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 197668400914 = iter 154 1779015608225 := by
  decide +kernel
/-- Cell 17 at j = 2618: u = 224419 + 2618*262144 = 686517411, B = 395434028818, arrivals 191/202. -/
theorem cell17_arrivals :
    iter 191 395434028818 = 1 ∧ iter 202 3558906259361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395434028818 ↔ P 3558906259361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 395434028818 ≠ iter k 3558906259361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2618: u = 93347 + 2618*524288 = 1372679331, B = 790663294738, arrivals 165/146. -/
theorem cell18_arrivals :
    iter 165 790663294738 = 1 ∧ iter 146 7115969652641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790663294738 ↔ P 7115969652641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 790663294738 ≠ iter k 7115969652641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2618: u = 409824419 + 2618*452984832 = 1186324114595, B = 683322690006802, arrivals 254/403. -/
theorem cell28_arrivals :
    iter 254 683322690006802 = 1 ∧ iter 403 6149904210061217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683322690006802 ↔ P 6149904210061217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 683322690006802 ≠ iter k 6149904210061217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2618: [0, 1, 3, 5, 7, 11, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3016018 ≠ iter k 27144161 ∧
    iter k 6032530 ≠ iter k 54292769 ∧
    iter k 24133906 ≠ iter k 217205153 ∧
    iter k 96511762 ≠ iter k 868605857 ∧
    iter k 386060050 ≠ iter k 3474540449 ∧
    iter k 6177320722 ≠ iter k 55595886497 ∧
    iter k 395434028818 ≠ iter k 3558906259361 ∧
    iter k 790663294738 ≠ iter k 7115969652641 ∧
    iter k 683322690006802 ≠ iter k 6149904210061217 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2618
