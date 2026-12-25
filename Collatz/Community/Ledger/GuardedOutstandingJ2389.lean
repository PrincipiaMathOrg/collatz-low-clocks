set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2389.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2389, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2389 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2389.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2389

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










/-- Cell 0 at j = 2389: u = 0 + 2389*2 = 4778, B = 2752210, arrivals 93/112. -/
theorem cell0_arrivals :
    iter 93 2752210 = 1 ∧ iter 112 24769889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2752210 ↔ P 24769889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2752210 ≠ iter k 24769889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2389: u = 1 + 2389*4 = 9557, B = 5504914, arrivals 113/132. -/
theorem cell1_arrivals :
    iter 113 5504914 = 1 ∧ iter 132 49544225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5504914 ↔ P 49544225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5504914 ≠ iter k 49544225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2389: u = 7 + 2389*8 = 19119, B = 11012626, arrivals 76/133. -/
theorem cell2_arrivals :
    iter 76 11012626 = 1 ∧ iter 133 99113633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11012626 ↔ P 99113633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11012626 ≠ iter k 99113633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2389: u = 11 + 2389*16 = 38235, B = 22023442, arrivals 172/172. -/
theorem cell3_arrivals :
    iter 172 22023442 = 1 ∧ iter 172 198210977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22023442 ↔ P 198210977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 55937. -/
theorem cell3_meet : iter 53 22023442 = iter 53 198210977 := by
  decide +kernel
/-- Cell 4 at j = 2389: u = 19 + 2389*32 = 76467, B = 44045074, arrivals 119/181. -/
theorem cell4_arrivals :
    iter 119 44045074 = 1 ∧ iter 181 396405665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44045074 ↔ P 396405665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 180, value 2. -/
theorem cell4_meet : iter 180 44045074 = iter 180 396405665 := by
  decide +kernel
/-- Cell 5 at j = 2389: u = 3 + 2389*64 = 152899, B = 88069906, arrivals 98/117. -/
theorem cell5_arrivals :
    iter 98 88069906 = 1 ∧ iter 117 792629153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88069906 ↔ P 792629153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 88069906 ≠ iter k 792629153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2389: u = 99 + 2389*128 = 305891, B = 176193298, arrivals 118/129. -/
theorem cell6_arrivals :
    iter 118 176193298 = 1 ∧ iter 129 1585739681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176193298 ↔ P 1585739681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 176193298 ≠ iter k 1585739681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2389: u = 35 + 2389*256 = 611619, B = 352292626, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 352292626 = 1 ∧ iter 100 3170633633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352292626 ↔ P 3170633633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 54, value 16571. -/
theorem cell7_meet : iter 54 352292626 = iter 54 3170633633 := by
  decide +kernel
/-- Cell 8 at j = 2389: u = 419 + 2389*512 = 1223587, B = 704786194, arrivals 177/120. -/
theorem cell8_arrivals :
    iter 177 704786194 = 1 ∧ iter 120 6343075745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704786194 ↔ P 6343075745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 704786194 ≠ iter k 6343075745 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2389: u = 675 + 2389*1024 = 2447011, B = 1409478418, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 1409478418 = 1 ∧ iter 178 12685305761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1409478418 ↔ P 12685305761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 29764757. -/
theorem cell9_meet : iter 23 1409478418 = iter 23 12685305761 := by
  decide +kernel
/-- Cell 10 at j = 2389: u = 163 + 2389*2048 = 4892835, B = 2818273042, arrivals 198/103. -/
theorem cell10_arrivals :
    iter 198 2818273042 = 1 ∧ iter 103 25364457377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2818273042 ↔ P 25364457377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2818273042 ≠ iter k 25364457377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2389: u = 1187 + 2389*4096 = 9786531, B = 5637041938, arrivals 199/199. -/
theorem cell11_arrivals :
    iter 199 5637041938 = 1 ∧ iter 199 50733377441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5637041938 ↔ P 50733377441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 63560018. -/
theorem cell11_meet : iter 35 5637041938 = iter 35 50733377441 := by
  decide +kernel
/-- Cell 12 at j = 2389: u = 7331 + 2389*8192 = 19578019, B = 11276939026, arrivals 124/200. -/
theorem cell12_arrivals :
    iter 124 11276939026 = 1 ∧ iter 200 101492451233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11276939026 ↔ P 101492451233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 11276939026 = iter 199 101492451233 := by
  decide +kernel
/-- Cell 13 at j = 2389: u = 3235 + 2389*16384 = 39144611, B = 22547296018, arrivals 155/155. -/
theorem cell13_arrivals :
    iter 155 22547296018 = 1 ∧ iter 155 202925664161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22547296018 ↔ P 202925664161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 96, value 1838744. -/
theorem cell13_meet : iter 96 22547296018 = iter 96 202925664161 := by
  decide +kernel
/-- Cell 14 at j = 2389: u = 11427 + 2389*32768 = 78294179, B = 45097447186, arrivals 202/202. -/
theorem cell14_arrivals :
    iter 202 45097447186 = 1 ∧ iter 202 405877024673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45097447186 ↔ P 405877024673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 1460. -/
theorem cell14_meet : iter 139 45097447186 = iter 139 405877024673 := by
  decide +kernel
/-- Cell 16 at j = 2389: u = 27811 + 2389*131072 = 313158819, B = 180379479826, arrivals 128/185. -/
theorem cell16_arrivals :
    iter 128 180379479826 = 1 ∧ iter 185 1623415318433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180379479826 ↔ P 1623415318433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 180379479826 ≠ iter k 1623415318433 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2389: u = 224419 + 2389*262144 = 626486435, B = 360856186642, arrivals 129/186. -/
theorem cell17_arrivals :
    iter 129 360856186642 = 1 ∧ iter 186 3247705679777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360856186642 ↔ P 3247705679777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 360856186642 ≠ iter k 3247705679777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2389: u = 93347 + 2389*524288 = 1252617379, B = 721507610386, arrivals 187/252. -/
theorem cell18_arrivals :
    iter 187 721507610386 = 1 ∧ iter 252 6493568493473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721507610386 ↔ P 6493568493473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 721507610386 ≠ iter k 6493568493473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2389: u = 409824419 + 2389*452984832 = 1082590588067, B = 623572178726674, arrivals 192/135. -/
theorem cell28_arrivals :
    iter 192 623572178726674 = 1 ∧ iter 135 5612149608540065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623572178726674 ↔ P 5612149608540065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 623572178726674 ≠ iter k 5612149608540065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2389: [0, 1, 2, 5, 6, 8, 10, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2752210 ≠ iter k 24769889 ∧
    iter k 5504914 ≠ iter k 49544225 ∧
    iter k 11012626 ≠ iter k 99113633 ∧
    iter k 88069906 ≠ iter k 792629153 ∧
    iter k 176193298 ≠ iter k 1585739681 ∧
    iter k 704786194 ≠ iter k 6343075745 ∧
    iter k 2818273042 ≠ iter k 25364457377 ∧
    iter k 180379479826 ≠ iter k 1623415318433 ∧
    iter k 360856186642 ≠ iter k 3247705679777 ∧
    iter k 721507610386 ≠ iter k 6493568493473 ∧
    iter k 623572178726674 ≠ iter k 5612149608540065 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2389
