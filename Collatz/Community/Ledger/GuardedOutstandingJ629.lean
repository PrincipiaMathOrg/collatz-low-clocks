set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 629.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 629, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 629 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 629.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ629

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










/-- Cell 0 at j = 629: u = 0 + 629*2 = 1258, B = 724690, arrivals 80/80. -/
theorem cell0_arrivals :
    iter 80 724690 = 1 ∧ iter 80 6522209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724690 ↔ P 6522209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 56, value 692. -/
theorem cell0_meet : iter 56 724690 = iter 56 6522209 := by
  decide +kernel
/-- Cell 1 at j = 629: u = 1 + 629*4 = 2517, B = 1449874, arrivals 100/119. -/
theorem cell1_arrivals :
    iter 100 1449874 = 1 ∧ iter 119 13048865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1449874 ↔ P 13048865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1449874 ≠ iter k 13048865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 629: u = 7 + 629*8 = 5039, B = 2902546, arrivals 82/82. -/
theorem cell2_arrivals :
    iter 82 2902546 = 1 ∧ iter 82 26122913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2902546 ↔ P 26122913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 98183. -/
theorem cell2_meet : iter 35 2902546 = iter 35 26122913 := by
  decide +kernel
/-- Cell 3 at j = 629: u = 11 + 629*16 = 10075, B = 5803282, arrivals 121/186. -/
theorem cell3_arrivals :
    iter 121 5803282 = 1 ∧ iter 186 52229537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5803282 ↔ P 52229537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5803282 ≠ iter k 52229537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 629: u = 19 + 629*32 = 20147, B = 11604754, arrivals 133/141. -/
theorem cell4_arrivals :
    iter 133 11604754 = 1 ∧ iter 141 104442785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11604754 ↔ P 104442785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 11604754 = iter 140 104442785 := by
  decide +kernel
/-- Cell 5 at j = 629: u = 3 + 629*64 = 40259, B = 23189266, arrivals 85/85. -/
theorem cell5_arrivals :
    iter 85 23189266 = 1 ∧ iter 85 208703393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23189266 ↔ P 208703393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 51, value 2909. -/
theorem cell5_meet : iter 51 23189266 = iter 51 208703393 := by
  decide +kernel
/-- Cell 6 at j = 629: u = 99 + 629*128 = 80611, B = 46432018, arrivals 143/143. -/
theorem cell6_arrivals :
    iter 143 46432018 = 1 ∧ iter 143 417888161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46432018 ↔ P 417888161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 6282488. -/
theorem cell6_meet : iter 33 46432018 = iter 33 417888161 := by
  decide +kernel
/-- Cell 7 at j = 629: u = 35 + 629*256 = 161059, B = 92770066, arrivals 106/125. -/
theorem cell7_arrivals :
    iter 106 92770066 = 1 ∧ iter 125 834930593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92770066 ↔ P 834930593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 92770066 ≠ iter k 834930593 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 629: u = 419 + 629*512 = 322467, B = 185741074, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 185741074 = 1 ∧ iter 126 1671669665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185741074 ↔ P 1671669665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 1490987. -/
theorem cell8_meet : iter 45 185741074 = iter 45 1671669665 := by
  decide +kernel
/-- Cell 9 at j = 629: u = 675 + 629*1024 = 644771, B = 371388178, arrivals 130/108. -/
theorem cell9_arrivals :
    iter 130 371388178 = 1 ∧ iter 108 3342493601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371388178 ↔ P 3342493601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 129, value 2. -/
theorem cell9_meet : iter 129 371388178 = iter 129 3342493601 := by
  decide +kernel
/-- Cell 10 at j = 629: u = 163 + 629*2048 = 1288355, B = 742092562, arrivals 90/128. -/
theorem cell10_arrivals :
    iter 90 742092562 = 1 ∧ iter 128 6678833057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742092562 ↔ P 6678833057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 742092562 = iter 127 6678833057 := by
  decide +kernel
/-- Cell 11 at j = 629: u = 1187 + 629*4096 = 2577571, B = 1484680978, arrivals 205/143. -/
theorem cell11_arrivals :
    iter 205 1484680978 = 1 ∧ iter 143 13362128801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1484680978 ↔ P 13362128801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 204, value 2. -/
theorem cell11_meet : iter 204 1484680978 = iter 204 13362128801 := by
  decide +kernel
/-- Cell 12 at j = 629: u = 7331 + 629*8192 = 5160099, B = 2972217106, arrivals 95/206. -/
theorem cell12_arrivals :
    iter 95 2972217106 = 1 ∧ iter 206 26749953953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2972217106 ↔ P 26749953953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2972217106 ≠ iter k 26749953953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 629: u = 3235 + 629*16384 = 10308771, B = 5937852178, arrivals 188/150. -/
theorem cell13_arrivals :
    iter 188 5937852178 = 1 ∧ iter 150 53440669601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5937852178 ↔ P 53440669601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 187, value 2. -/
theorem cell13_meet : iter 187 5937852178 = iter 187 53440669601 := by
  decide +kernel
/-- Cell 14 at j = 629: u = 11427 + 629*32768 = 20622499, B = 11878559506, arrivals 132/132. -/
theorem cell14_arrivals :
    iter 132 11878559506 = 1 ∧ iter 132 106907035553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11878559506 ↔ P 106907035553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 59527001. -/
theorem cell14_meet : iter 33 11878559506 = iter 33 106907035553 := by
  decide +kernel
/-- Cell 16 at j = 629: u = 27811 + 629*131072 = 82472099, B = 47503929106, arrivals 191/172. -/
theorem cell16_arrivals :
    iter 191 47503929106 = 1 ∧ iter 172 427535361953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47503929106 ↔ P 427535361953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 47503929106 ≠ iter k 427535361953 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 629: u = 224419 + 629*262144 = 165112995, B = 95105085202, arrivals 135/135. -/
theorem cell17_arrivals :
    iter 135 95105085202 = 1 ∧ iter 135 855945766817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95105085202 ↔ P 855945766817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 112, value 119. -/
theorem cell17_meet : iter 112 95105085202 = iter 112 855945766817 := by
  decide +kernel
/-- Cell 18 at j = 629: u = 93347 + 629*524288 = 329870499, B = 190005407506, arrivals 193/193. -/
theorem cell18_arrivals :
    iter 193 190005407506 = 1 ∧ iter 193 1710048667553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190005407506 ↔ P 1710048667553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 113, value 9578. -/
theorem cell18_meet : iter 113 190005407506 = iter 113 1710048667553 := by
  decide +kernel
/-- Cell 28 at j = 629: u = 409824419 + 629*452984832 = 285337283747, B = 164354275438354, arrivals 144/236. -/
theorem cell28_arrivals :
    iter 144 164354275438354 = 1 ∧ iter 236 1479188478945185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164354275438354 ↔ P 1479188478945185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 164354275438354 = iter 235 1479188478945185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 629: [1, 3, 7, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1449874 ≠ iter k 13048865 ∧
    iter k 5803282 ≠ iter k 52229537 ∧
    iter k 92770066 ≠ iter k 834930593 ∧
    iter k 2972217106 ≠ iter k 26749953953 ∧
    iter k 47503929106 ≠ iter k 427535361953 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ629
