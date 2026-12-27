set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3209.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3209, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3209 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3209.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3209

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










/-- Cell 0 at j = 3209: u = 0 + 3209*2 = 6418, B = 3696850, arrivals 106/160. -/
theorem cell0_arrivals :
    iter 106 3696850 = 1 ∧ iter 160 33271649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3696850 ↔ P 33271649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3696850 = iter 159 33271649 := by
  decide +kernel
/-- Cell 1 at j = 3209: u = 1 + 3209*4 = 12837, B = 7394194, arrivals 126/126. -/
theorem cell1_arrivals :
    iter 126 7394194 = 1 ∧ iter 126 66547745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7394194 ↔ P 66547745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 46, value 9893. -/
theorem cell1_meet : iter 46 7394194 = iter 46 66547745 := by
  decide +kernel
/-- Cell 2 at j = 3209: u = 7 + 3209*8 = 25679, B = 14791186, arrivals 62/146. -/
theorem cell2_arrivals :
    iter 62 14791186 = 1 ∧ iter 146 133120673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14791186 ↔ P 133120673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 14791186 = iter 145 133120673 := by
  decide +kernel
/-- Cell 3 at j = 3209: u = 11 + 3209*16 = 51355, B = 29580562, arrivals 128/128. -/
theorem cell3_arrivals :
    iter 128 29580562 = 1 ∧ iter 128 266225057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29580562 ↔ P 266225057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 4997357. -/
theorem cell3_meet : iter 20 29580562 = iter 20 266225057 := by
  decide +kernel
/-- Cell 4 at j = 3209: u = 19 + 3209*32 = 102707, B = 59159314, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 59159314 = 1 ∧ iter 148 532433825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59159314 ↔ P 532433825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 9127991. -/
theorem cell4_meet : iter 55 59159314 = iter 55 532433825 := by
  decide +kernel
/-- Cell 5 at j = 3209: u = 3 + 3209*64 = 205379, B = 118298386, arrivals 130/138. -/
theorem cell5_arrivals :
    iter 130 118298386 = 1 ∧ iter 138 1064685473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118298386 ↔ P 1064685473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 118298386 = iter 137 1064685473 := by
  decide +kernel
/-- Cell 6 at j = 3209: u = 99 + 3209*128 = 410851, B = 236650258, arrivals 74/112. -/
theorem cell6_arrivals :
    iter 74 236650258 = 1 ∧ iter 112 2129852321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236650258 ↔ P 2129852321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 111, value 2. -/
theorem cell6_meet : iter 111 236650258 = iter 111 2129852321 := by
  decide +kernel
/-- Cell 7 at j = 3209: u = 35 + 3209*256 = 821539, B = 473206546, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 473206546 = 1 ∧ iter 132 4258858913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473206546 ↔ P 4258858913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 71061131. -/
theorem cell7_meet : iter 17 473206546 = iter 17 4258858913 := by
  decide +kernel
/-- Cell 8 at j = 3209: u = 419 + 3209*512 = 1643427, B = 946614034, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 946614034 = 1 ∧ iter 103 8519526305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946614034 ↔ P 8519526305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 53307164. -/
theorem cell8_meet : iter 20 946614034 = iter 20 8519526305 := by
  decide +kernel
/-- Cell 9 at j = 3209: u = 675 + 3209*1024 = 3286691, B = 1893134098, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1893134098 = 1 ∧ iter 134 17038206881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1893134098 ↔ P 17038206881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 53304518. -/
theorem cell9_meet : iter 21 1893134098 = iter 21 17038206881 := by
  decide +kernel
/-- Cell 10 at j = 3209: u = 163 + 3209*2048 = 6572195, B = 3785584402, arrivals 135/119. -/
theorem cell10_arrivals :
    iter 135 3785584402 = 1 ∧ iter 119 34070259617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3785584402 ↔ P 34070259617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 3785584402 = iter 134 34070259617 := by
  decide +kernel
/-- Cell 11 at j = 3209: u = 1187 + 3209*4096 = 13145251, B = 7571664658, arrivals 120/106. -/
theorem cell11_arrivals :
    iter 120 7571664658 = 1 ∧ iter 106 68144981921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7571664658 ↔ P 68144981921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 119, value 2. -/
theorem cell11_meet : iter 119 7571664658 = iter 119 68144981921 := by
  decide +kernel
/-- Cell 12 at j = 3209: u = 7331 + 3209*8192 = 26295459, B = 15146184466, arrivals 145/153. -/
theorem cell12_arrivals :
    iter 145 15146184466 = 1 ∧ iter 153 136315660193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15146184466 ↔ P 136315660193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 15146184466 = iter 152 136315660193 := by
  decide +kernel
/-- Cell 13 at j = 3209: u = 3235 + 3209*16384 = 52579491, B = 30285786898, arrivals 176/176. -/
theorem cell13_arrivals :
    iter 176 30285786898 = 1 ∧ iter 176 272572082081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30285786898 ↔ P 272572082081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 497. -/
theorem cell13_meet : iter 159 30285786898 = iter 159 272572082081 := by
  decide +kernel
/-- Cell 14 at j = 3209: u = 11427 + 3209*32768 = 105163939, B = 60574428946, arrivals 250/212. -/
theorem cell14_arrivals :
    iter 250 60574428946 = 1 ∧ iter 212 545169860513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60574428946 ↔ P 545169860513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 249, value 2. -/
theorem cell14_meet : iter 249 60574428946 = iter 249 545169860513 := by
  decide +kernel
/-- Cell 16 at j = 3209: u = 27811 + 3209*131072 = 420637859, B = 242287406866, arrivals 111/179. -/
theorem cell16_arrivals :
    iter 111 242287406866 = 1 ∧ iter 179 2180586661793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242287406866 ↔ P 2180586661793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 242287406866 = iter 178 2180586661793 := by
  decide +kernel
/-- Cell 17 at j = 3209: u = 224419 + 3209*262144 = 841444515, B = 484672040722, arrivals 115/180. -/
theorem cell17_arrivals :
    iter 115 484672040722 = 1 ∧ iter 180 4362048366497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484672040722 ↔ P 4362048366497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 484672040722 ≠ iter k 4362048366497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3209: u = 93347 + 3209*524288 = 1682533539, B = 969139318546, arrivals 151/162. -/
theorem cell18_arrivals :
    iter 151 969139318546 = 1 ∧ iter 162 8722253866913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969139318546 ↔ P 8722253866913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 969139318546 ≠ iter k 8722253866913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3209: u = 409824419 + 3209*452984832 = 1454038150307, B = 837525974576914, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 837525974576914 = 1 ∧ iter 186 7537733771192225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837525974576914 ↔ P 7537733771192225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 393477388112. -/
theorem cell28_meet : iter 38 837525974576914 = iter 38 7537733771192225 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3209: [17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 484672040722 ≠ iter k 4362048366497 ∧
    iter k 969139318546 ≠ iter k 8722253866913 :=
  ⟨cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3209
