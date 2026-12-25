set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 209.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 209, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 209 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 209.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ209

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










/-- Cell 0 at j = 209: u = 0 + 209*2 = 418, B = 240850, arrivals 80/118. -/
theorem cell0_arrivals :
    iter 80 240850 = 1 ∧ iter 118 2167649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240850 ↔ P 2167649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 240850 = iter 117 2167649 := by
  decide +kernel
/-- Cell 1 at j = 209: u = 1 + 209*4 = 837, B = 482194, arrivals 138/119. -/
theorem cell1_arrivals :
    iter 138 482194 = 1 ∧ iter 119 4339745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482194 ↔ P 4339745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 482194 ≠ iter k 4339745 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 209: u = 7 + 209*8 = 1679, B = 967186, arrivals 120/185. -/
theorem cell2_arrivals :
    iter 120 967186 = 1 ∧ iter 185 8704673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967186 ↔ P 8704673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 967186 ≠ iter k 8704673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 209: u = 11 + 209*16 = 3355, B = 1932562, arrivals 51/102. -/
theorem cell3_arrivals :
    iter 51 1932562 = 1 ∧ iter 102 17393057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1932562 ↔ P 17393057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1932562 ≠ iter k 17393057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 209: u = 19 + 209*32 = 6707, B = 3863314, arrivals 160/149. -/
theorem cell4_arrivals :
    iter 160 3863314 = 1 ∧ iter 149 34769825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3863314 ↔ P 34769825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3863314 ≠ iter k 34769825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 209: u = 3 + 209*64 = 13379, B = 7706386, arrivals 123/69. -/
theorem cell5_arrivals :
    iter 123 7706386 = 1 ∧ iter 69 69357473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7706386 ↔ P 69357473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 122, value 2. -/
theorem cell5_meet : iter 122 7706386 = iter 122 69357473 := by
  decide +kernel
/-- Cell 6 at j = 209: u = 99 + 209*128 = 26851, B = 15466258, arrivals 143/143. -/
theorem cell6_arrivals :
    iter 143 15466258 = 1 ∧ iter 143 139196321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15466258 ↔ P 139196321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 1395110. -/
theorem cell6_meet : iter 32 15466258 = iter 32 139196321 := by
  decide +kernel
/-- Cell 7 at j = 209: u = 35 + 209*256 = 53539, B = 30838546, arrivals 220/220. -/
theorem cell7_arrivals :
    iter 220 30838546 = 1 ∧ iter 220 277546913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30838546 ↔ P 277546913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 4631006. -/
theorem cell7_meet : iter 17 30838546 = iter 17 277546913 := by
  decide +kernel
/-- Cell 8 at j = 209: u = 419 + 209*512 = 107427, B = 61878034, arrivals 126/88. -/
theorem cell8_arrivals :
    iter 126 61878034 = 1 ∧ iter 88 556902305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61878034 ↔ P 556902305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 125, value 2. -/
theorem cell8_meet : iter 125 61878034 = iter 125 556902305 := by
  decide +kernel
/-- Cell 9 at j = 209: u = 675 + 209*1024 = 214691, B = 123662098, arrivals 81/108. -/
theorem cell9_arrivals :
    iter 81 123662098 = 1 ∧ iter 108 1112958881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123662098 ↔ P 1112958881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 123662098 ≠ iter k 1112958881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 209: u = 163 + 209*2048 = 428195, B = 246640402, arrivals 90/109. -/
theorem cell10_arrivals :
    iter 90 246640402 = 1 ∧ iter 109 2219763617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246640402 ↔ P 2219763617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 246640402 ≠ iter k 2219763617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 209: u = 1187 + 209*4096 = 857251, B = 493776658, arrivals 129/232. -/
theorem cell11_arrivals :
    iter 129 493776658 = 1 ∧ iter 232 4443989921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493776658 ↔ P 4443989921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 493776658 ≠ iter k 4443989921 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 209: u = 7331 + 209*8192 = 1719459, B = 990408466, arrivals 149/195. -/
theorem cell12_arrivals :
    iter 149 990408466 = 1 ∧ iter 195 8913676193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990408466 ↔ P 8913676193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 990408466 = iter 194 8913676193 := by
  decide +kernel
/-- Cell 13 at j = 209: u = 3235 + 209*16384 = 3427491, B = 1974234898, arrivals 93/177. -/
theorem cell13_arrivals :
    iter 93 1974234898 = 1 ∧ iter 177 17768114081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1974234898 ↔ P 17768114081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 1974234898 = iter 176 17768114081 := by
  decide +kernel
/-- Cell 14 at j = 209: u = 11427 + 209*32768 = 6859939, B = 3951324946, arrivals 159/189. -/
theorem cell14_arrivals :
    iter 159 3951324946 = 1 ∧ iter 189 35561924513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3951324946 ↔ P 35561924513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 3951324946 = iter 188 35561924513 := by
  decide +kernel
/-- Cell 16 at j = 209: u = 27811 + 209*131072 = 27421859, B = 15794990866, arrivals 161/115. -/
theorem cell16_arrivals :
    iter 161 15794990866 = 1 ∧ iter 115 142154917793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15794990866 ↔ P 142154917793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 160, value 2. -/
theorem cell16_meet : iter 160 15794990866 = iter 160 142154917793 := by
  decide +kernel
/-- Cell 17 at j = 209: u = 224419 + 209*262144 = 55012515, B = 31687208722, arrivals 89/89. -/
theorem cell17_arrivals :
    iter 89 31687208722 = 1 ∧ iter 89 285184878497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31687208722 ↔ P 285184878497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 44, value 697826. -/
theorem cell17_meet : iter 44 31687208722 = iter 44 285184878497 := by
  decide +kernel
/-- Cell 18 at j = 209: u = 93347 + 209*524288 = 109669539, B = 63169654546, arrivals 120/174. -/
theorem cell18_arrivals :
    iter 120 63169654546 = 1 ∧ iter 174 568526890913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63169654546 ↔ P 568526890913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 63169654546 = iter 173 568526890913 := by
  decide +kernel
/-- Cell 28 at j = 209: u = 409824419 + 209*452984832 = 95083654307, B = 54768184880914, arrivals 206/244. -/
theorem cell28_arrivals :
    iter 206 54768184880914 = 1 ∧ iter 244 492913663928225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54768184880914 ↔ P 492913663928225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 54768184880914 = iter 243 492913663928225 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 209: [1, 2, 3, 4, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 482194 ≠ iter k 4339745 ∧
    iter k 967186 ≠ iter k 8704673 ∧
    iter k 1932562 ≠ iter k 17393057 ∧
    iter k 3863314 ≠ iter k 34769825 ∧
    iter k 123662098 ≠ iter k 1112958881 ∧
    iter k 246640402 ≠ iter k 2219763617 ∧
    iter k 493776658 ≠ iter k 4443989921 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ209
