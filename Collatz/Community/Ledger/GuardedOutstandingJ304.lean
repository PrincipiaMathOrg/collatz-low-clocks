set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 304.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 304, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 304 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 304.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ304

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










/-- Cell 0 at j = 304: u = 0 + 304*2 = 608, B = 350290, arrivals 71/85. -/
theorem cell0_arrivals :
    iter 71 350290 = 1 ∧ iter 85 3152609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350290 ↔ P 3152609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 2. -/
theorem cell0_meet : iter 84 350290 = iter 84 3152609 := by
  decide +kernel
/-- Cell 1 at j = 304: u = 1 + 304*4 = 1217, B = 701074, arrivals 110/110. -/
theorem cell1_arrivals :
    iter 110 701074 = 1 ∧ iter 110 6309665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701074 ↔ P 6309665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 587. -/
theorem cell1_meet : iter 34 701074 = iter 34 6309665 := by
  decide +kernel
/-- Cell 2 at j = 304: u = 7 + 304*8 = 2439, B = 1404946, arrivals 103/92. -/
theorem cell2_arrivals :
    iter 103 1404946 = 1 ∧ iter 92 12644513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1404946 ↔ P 12644513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1404946 ≠ iter k 12644513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 304: u = 11 + 304*16 = 4875, B = 2808082, arrivals 131/196. -/
theorem cell3_arrivals :
    iter 131 2808082 = 1 ∧ iter 196 25272737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2808082 ↔ P 25272737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2808082 ≠ iter k 25272737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 304: u = 19 + 304*32 = 9747, B = 5614354, arrivals 132/89. -/
theorem cell4_arrivals :
    iter 132 5614354 = 1 ∧ iter 89 50529185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5614354 ↔ P 50529185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5614354 ≠ iter k 50529185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 304: u = 3 + 304*64 = 19459, B = 11208466, arrivals 160/160. -/
theorem cell5_arrivals :
    iter 160 11208466 = 1 ∧ iter 160 100876193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11208466 ↔ P 100876193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 1797410. -/
theorem cell5_meet : iter 28 11208466 = iter 28 100876193 := by
  decide +kernel
/-- Cell 6 at j = 304: u = 99 + 304*128 = 39011, B = 22470418, arrivals 91/91. -/
theorem cell6_arrivals :
    iter 91 22470418 = 1 ∧ iter 91 202233761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22470418 ↔ P 202233761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 1067672. -/
theorem cell6_meet : iter 25 22470418 = iter 25 202233761 := by
  decide +kernel
/-- Cell 7 at j = 304: u = 35 + 304*256 = 77859, B = 44846866, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 44846866 = 1 ∧ iter 162 403621793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44846866 ↔ P 403621793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4489751. -/
theorem cell7_meet : iter 16 44846866 = iter 16 403621793 := by
  decide +kernel
/-- Cell 8 at j = 304: u = 419 + 304*512 = 156067, B = 89894674, arrivals 109/109. -/
theorem cell8_arrivals :
    iter 109 89894674 = 1 ∧ iter 109 809052065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89894674 ↔ P 809052065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 6749714. -/
theorem cell8_meet : iter 18 89894674 = iter 18 809052065 := by
  decide +kernel
/-- Cell 9 at j = 304: u = 675 + 304*1024 = 311971, B = 179695378, arrivals 110/126. -/
theorem cell9_arrivals :
    iter 110 179695378 = 1 ∧ iter 126 1617258401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179695378 ↔ P 1617258401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 179695378 = iter 125 1617258401 := by
  decide +kernel
/-- Cell 10 at j = 304: u = 163 + 304*2048 = 622755, B = 358706962, arrivals 81/184. -/
theorem cell10_arrivals :
    iter 81 358706962 = 1 ∧ iter 184 3228362657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358706962 ↔ P 3228362657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 358706962 ≠ iter k 3228362657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 304: u = 1187 + 304*4096 = 1246371, B = 717909778, arrivals 120/177. -/
theorem cell11_arrivals :
    iter 120 717909778 = 1 ∧ iter 177 6461188001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717909778 ↔ P 6461188001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 717909778 ≠ iter k 6461188001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 304: u = 7331 + 304*8192 = 2497699, B = 1438674706, arrivals 83/167. -/
theorem cell12_arrivals :
    iter 83 1438674706 = 1 ∧ iter 167 12948072353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1438674706 ↔ P 12948072353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 166, value 2. -/
theorem cell12_meet : iter 166 1438674706 = iter 166 12948072353 := by
  decide +kernel
/-- Cell 13 at j = 304: u = 3235 + 304*16384 = 4983971, B = 2870767378, arrivals 141/98. -/
theorem cell13_arrivals :
    iter 141 2870767378 = 1 ∧ iter 98 25836906401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2870767378 ↔ P 25836906401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2870767378 ≠ iter k 25836906401 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 304: u = 11427 + 304*32768 = 9972899, B = 5744389906, arrivals 150/115. -/
theorem cell14_arrivals :
    iter 150 5744389906 = 1 ∧ iter 115 51699509153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5744389906 ↔ P 51699509153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5744389906 ≠ iter k 51699509153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 304: u = 27811 + 304*131072 = 39873699, B = 22967250706, arrivals 106/209. -/
theorem cell16_arrivals :
    iter 106 22967250706 = 1 ∧ iter 209 206705256353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22967250706 ↔ P 206705256353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 22967250706 ≠ iter k 206705256353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 304: u = 224419 + 304*262144 = 79916195, B = 46031728402, arrivals 102/102. -/
theorem cell17_arrivals :
    iter 102 46031728402 = 1 ∧ iter 102 414285555617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46031728402 ↔ P 414285555617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 77, value 1694. -/
theorem cell17_meet : iter 77 46031728402 = iter 77 414285555617 := by
  decide +kernel
/-- Cell 18 at j = 304: u = 93347 + 304*524288 = 159476899, B = 91858693906, arrivals 135/135. -/
theorem cell18_arrivals :
    iter 135 91858693906 = 1 ∧ iter 135 826728245153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91858693906 ↔ P 826728245153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 112, value 344. -/
theorem cell18_meet : iter 112 91858693906 = iter 112 826728245153 := by
  decide +kernel
/-- Cell 28 at j = 304: u = 409824419 + 304*452984832 = 138117213347, B = 79555514887954, arrivals 192/192. -/
theorem cell28_arrivals :
    iter 192 79555514887954 = 1 ∧ iter 192 715999633991585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79555514887954 ↔ P 715999633991585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 104, value 2815877. -/
theorem cell28_meet : iter 104 79555514887954 = iter 104 715999633991585 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 304: [2, 3, 4, 10, 11, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1404946 ≠ iter k 12644513 ∧
    iter k 2808082 ≠ iter k 25272737 ∧
    iter k 5614354 ≠ iter k 50529185 ∧
    iter k 358706962 ≠ iter k 3228362657 ∧
    iter k 717909778 ≠ iter k 6461188001 ∧
    iter k 2870767378 ≠ iter k 25836906401 ∧
    iter k 5744389906 ≠ iter k 51699509153 ∧
    iter k 22967250706 ≠ iter k 206705256353 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ304
