set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3505.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3505, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3505 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3505.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3505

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










/-- Cell 0 at j = 3505: u = 0 + 3505*2 = 7010, B = 4037842, arrivals 149/149. -/
theorem cell0_arrivals :
    iter 149 4037842 = 1 ∧ iter 149 36340577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4037842 ↔ P 36340577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 136586. -/
theorem cell0_meet : iter 35 4037842 = iter 35 36340577 := by
  decide +kernel
/-- Cell 1 at j = 3505: u = 1 + 3505*4 = 14021, B = 8076178, arrivals 66/96. -/
theorem cell1_arrivals :
    iter 66 8076178 = 1 ∧ iter 96 72685601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8076178 ↔ P 72685601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 8076178 = iter 95 72685601 := by
  decide +kernel
/-- Cell 2 at j = 3505: u = 7 + 3505*8 = 28047, B = 16155154, arrivals 132/151. -/
theorem cell2_arrivals :
    iter 132 16155154 = 1 ∧ iter 151 145396385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16155154 ↔ P 145396385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16155154 ≠ iter k 145396385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3505: u = 11 + 3505*16 = 56091, B = 32308498, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 32308498 = 1 ∧ iter 95 290776481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32308498 ↔ P 290776481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 164117. -/
theorem cell3_meet : iter 52 32308498 = iter 52 290776481 := by
  decide +kernel
/-- Cell 4 at j = 3505: u = 19 + 3505*32 = 112179, B = 64615186, arrivals 172/99. -/
theorem cell4_arrivals :
    iter 172 64615186 = 1 ∧ iter 99 581536673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64615186 ↔ P 581536673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64615186 ≠ iter k 581536673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3505: u = 3 + 3505*64 = 224323, B = 129210130, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 129210130 = 1 ∧ iter 154 1162891169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129210130 ↔ P 1162891169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 16371623. -/
theorem cell5_meet : iter 22 129210130 = iter 22 1162891169 := by
  decide +kernel
/-- Cell 6 at j = 3505: u = 99 + 3505*128 = 448739, B = 258473746, arrivals 98/155. -/
theorem cell6_arrivals :
    iter 98 258473746 = 1 ∧ iter 155 2326263713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258473746 ↔ P 2326263713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 258473746 ≠ iter k 2326263713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3505: u = 35 + 3505*256 = 897315, B = 516853522, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 516853522 = 1 ∧ iter 175 4651681697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516853522 ↔ P 4651681697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 77615570. -/
theorem cell7_meet : iter 17 516853522 = iter 17 4651681697 := by
  decide +kernel
/-- Cell 8 at j = 3505: u = 419 + 3505*512 = 1794979, B = 1033907986, arrivals 214/214. -/
theorem cell8_arrivals :
    iter 214 1033907986 = 1 ∧ iter 214 9305171873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033907986 ↔ P 9305171873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 87334490. -/
theorem cell8_meet : iter 21 1033907986 = iter 21 9305171873 := by
  decide +kernel
/-- Cell 9 at j = 3505: u = 675 + 3505*1024 = 3589795, B = 2067722002, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 2067722002 = 1 ∧ iter 101 18609498017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2067722002 ↔ P 18609498017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 87330521. -/
theorem cell9_meet : iter 22 2067722002 = iter 22 18609498017 := by
  decide +kernel
/-- Cell 10 at j = 3505: u = 163 + 3505*2048 = 7178403, B = 4134760210, arrivals 178/140. -/
theorem cell10_arrivals :
    iter 178 4134760210 = 1 ∧ iter 140 37212841889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4134760210 ↔ P 37212841889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4134760210 = iter 177 37212841889 := by
  decide +kernel
/-- Cell 11 at j = 3505: u = 1187 + 3505*4096 = 14357667, B = 8270016274, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 8270016274 = 1 ∧ iter 106 74430146465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8270016274 ↔ P 74430146465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 26225975. -/
theorem cell11_meet : iter 40 8270016274 = iter 40 74430146465 := by
  decide +kernel
/-- Cell 12 at j = 3505: u = 7331 + 3505*8192 = 28720291, B = 16542887698, arrivals 161/218. -/
theorem cell12_arrivals :
    iter 161 16542887698 = 1 ∧ iter 218 148885989281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16542887698 ↔ P 148885989281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16542887698 ≠ iter k 148885989281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3505: u = 3235 + 3505*16384 = 57429155, B = 33079193362, arrivals 143/181. -/
theorem cell13_arrivals :
    iter 143 33079193362 = 1 ∧ iter 181 297712740257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33079193362 ↔ P 297712740257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 180, value 2. -/
theorem cell13_meet : iter 180 33079193362 = iter 180 297712740257 := by
  decide +kernel
/-- Cell 14 at j = 3505: u = 11427 + 3505*32768 = 114863267, B = 66161241874, arrivals 220/109. -/
theorem cell14_arrivals :
    iter 220 66161241874 = 1 ∧ iter 109 595451176865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66161241874 ↔ P 595451176865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66161241874 ≠ iter k 595451176865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3505: u = 27811 + 3505*131072 = 459435171, B = 264634658578, arrivals 160/192. -/
theorem cell16_arrivals :
    iter 160 264634658578 = 1 ∧ iter 192 2381711927201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264634658578 ↔ P 2381711927201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 264634658578 = iter 191 2381711927201 := by
  decide +kernel
/-- Cell 17 at j = 3505: u = 224419 + 3505*262144 = 919039139, B = 529366544146, arrivals 231/231. -/
theorem cell17_arrivals :
    iter 231 529366544146 = 1 ∧ iter 231 4764298897313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529366544146 ↔ P 4764298897313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 50, value 132790448. -/
theorem cell17_meet : iter 50 529366544146 = iter 50 4764298897313 := by
  decide +kernel
/-- Cell 18 at j = 3505: u = 93347 + 3505*524288 = 1837722787, B = 1058528325394, arrivals 232/186. -/
theorem cell18_arrivals :
    iter 232 1058528325394 = 1 ∧ iter 186 9526754928545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058528325394 ↔ P 9526754928545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 1058528325394 = iter 231 9526754928545 := by
  decide +kernel
/-- Cell 28 at j = 3505: u = 409824419 + 3505*452984832 = 1588121660579, B = 914758076493586, arrivals 256/191. -/
theorem cell28_arrivals :
    iter 256 914758076493586 = 1 ∧ iter 191 8232822688442273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914758076493586 ↔ P 8232822688442273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 914758076493586 ≠ iter k 8232822688442273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3505: [2, 4, 6, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16155154 ≠ iter k 145396385 ∧
    iter k 64615186 ≠ iter k 581536673 ∧
    iter k 258473746 ≠ iter k 2326263713 ∧
    iter k 16542887698 ≠ iter k 148885989281 ∧
    iter k 66161241874 ≠ iter k 595451176865 ∧
    iter k 914758076493586 ≠ iter k 8232822688442273 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3505
