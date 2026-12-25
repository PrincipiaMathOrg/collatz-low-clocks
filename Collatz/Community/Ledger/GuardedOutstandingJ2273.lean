set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2273.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2273, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2273 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2273.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2273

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










/-- Cell 0 at j = 2273: u = 0 + 2273*2 = 4546, B = 2618578, arrivals 85/123. -/
theorem cell0_arrivals :
    iter 85 2618578 = 1 ∧ iter 123 23567201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2618578 ↔ P 23567201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 2618578 = iter 122 23567201 := by
  decide +kernel
/-- Cell 1 at j = 2273: u = 1 + 2273*4 = 9093, B = 5237650, arrivals 59/124. -/
theorem cell1_arrivals :
    iter 59 5237650 = 1 ∧ iter 124 47138849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5237650 ↔ P 47138849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5237650 ≠ iter k 47138849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2273: u = 7 + 2273*8 = 18191, B = 10478098, arrivals 71/185. -/
theorem cell2_arrivals :
    iter 71 10478098 = 1 ∧ iter 185 94302881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10478098 ↔ P 94302881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 184, value 2. -/
theorem cell2_meet : iter 184 10478098 = iter 184 94302881 := by
  decide +kernel
/-- Cell 3 at j = 2273: u = 11 + 2273*16 = 36379, B = 20954386, arrivals 164/72. -/
theorem cell3_arrivals :
    iter 164 20954386 = 1 ∧ iter 72 188589473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20954386 ↔ P 188589473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 20954386 = iter 163 188589473 := by
  decide +kernel
/-- Cell 4 at j = 2273: u = 19 + 2273*32 = 72755, B = 41906962, arrivals 89/108. -/
theorem cell4_arrivals :
    iter 89 41906962 = 1 ∧ iter 108 377162657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41906962 ↔ P 377162657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41906962 ≠ iter k 377162657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2273: u = 3 + 2273*64 = 145475, B = 83793682, arrivals 166/258. -/
theorem cell5_arrivals :
    iter 166 83793682 = 1 ∧ iter 258 754143137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83793682 ↔ P 754143137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 257, value 2. -/
theorem cell5_meet : iter 257 83793682 = iter 257 754143137 := by
  decide +kernel
/-- Cell 6 at j = 2273: u = 99 + 2273*128 = 291043, B = 167640850, arrivals 75/189. -/
theorem cell6_arrivals :
    iter 75 167640850 = 1 ∧ iter 189 1508767649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167640850 ↔ P 1508767649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 188, value 2. -/
theorem cell6_meet : iter 188 167640850 = iter 188 1508767649 := by
  decide +kernel
/-- Cell 7 at j = 2273: u = 35 + 2273*256 = 581923, B = 335187730, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 335187730 = 1 ∧ iter 92 3016689569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335187730 ↔ P 3016689569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 50334932. -/
theorem cell7_meet : iter 17 335187730 = iter 17 3016689569 := by
  decide +kernel
/-- Cell 8 at j = 2273: u = 419 + 2273*512 = 1164195, B = 670576402, arrivals 169/131. -/
theorem cell8_arrivals :
    iter 169 670576402 = 1 ∧ iter 131 6035187617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670576402 ↔ P 6035187617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 168, value 2. -/
theorem cell8_meet : iter 168 670576402 = iter 168 6035187617 := by
  decide +kernel
/-- Cell 9 at j = 2273: u = 675 + 2273*1024 = 2328227, B = 1341058834, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 1341058834 = 1 ∧ iter 170 12069529505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1341058834 ↔ P 12069529505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 84959705. -/
theorem cell9_meet : iter 23 1341058834 = iter 23 12069529505 := by
  decide +kernel
/-- Cell 10 at j = 2273: u = 163 + 2273*2048 = 4655267, B = 2681433874, arrivals 133/133. -/
theorem cell10_arrivals :
    iter 133 2681433874 = 1 ∧ iter 133 24132904865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2681433874 ↔ P 24132904865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 5690. -/
theorem cell10_meet : iter 87 2681433874 = iter 87 24132904865 := by
  decide +kernel
/-- Cell 11 at j = 2273: u = 1187 + 2273*4096 = 9311395, B = 5363363602, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 5363363602 = 1 ∧ iter 145 48270272417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5363363602 ↔ P 48270272417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 50, value 12108494. -/
theorem cell11_meet : iter 50 5363363602 = iter 50 48270272417 := by
  decide +kernel
/-- Cell 12 at j = 2273: u = 7331 + 2273*8192 = 18627747, B = 10729582354, arrivals 81/219. -/
theorem cell12_arrivals :
    iter 81 10729582354 = 1 ∧ iter 219 96566241185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10729582354 ↔ P 96566241185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 10729582354 = iter 218 96566241185 := by
  decide +kernel
/-- Cell 13 at j = 2273: u = 3235 + 2273*16384 = 37244067, B = 21452582674, arrivals 117/201. -/
theorem cell13_arrivals :
    iter 117 21452582674 = 1 ∧ iter 201 193073244065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21452582674 ↔ P 193073244065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21452582674 = iter 200 193073244065 := by
  decide +kernel
/-- Cell 14 at j = 2273: u = 11427 + 2273*32768 = 74493091, B = 42908020498, arrivals 137/197. -/
theorem cell14_arrivals :
    iter 137 42908020498 = 1 ∧ iter 197 386172184481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42908020498 ↔ P 386172184481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 42908020498 = iter 196 386172184481 := by
  decide +kernel
/-- Cell 16 at j = 2273: u = 27811 + 2273*131072 = 297954467, B = 171621773074, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 171621773074 = 1 ∧ iter 150 1544595957665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171621773074 ↔ P 1544595957665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 12755837. -/
theorem cell16_meet : iter 47 171621773074 = iter 47 1544595957665 := by
  decide +kernel
/-- Cell 17 at j = 2273: u = 224419 + 2273*262144 = 596077731, B = 343340773138, arrivals 224/148. -/
theorem cell17_arrivals :
    iter 224 343340773138 = 1 ∧ iter 148 3090066958241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343340773138 ↔ P 3090066958241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 343340773138 = iter 223 3090066958241 := by
  decide +kernel
/-- Cell 18 at j = 2273: u = 93347 + 2273*524288 = 1191799971, B = 686476783378, arrivals 141/122. -/
theorem cell18_arrivals :
    iter 141 686476783378 = 1 ∧ iter 122 6178291050401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686476783378 ↔ P 6178291050401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 686476783378 ≠ iter k 6178291050401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2273: u = 409824419 + 2273*452984832 = 1030044347555, B = 593305544191762, arrivals 222/276. -/
theorem cell28_arrivals :
    iter 222 593305544191762 = 1 ∧ iter 276 5339749897725857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593305544191762 ↔ P 5339749897725857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 275, value 2. -/
theorem cell28_meet : iter 275 593305544191762 = iter 275 5339749897725857 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2273: [1, 4, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5237650 ≠ iter k 47138849 ∧
    iter k 41906962 ≠ iter k 377162657 ∧
    iter k 686476783378 ≠ iter k 6178291050401 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2273
