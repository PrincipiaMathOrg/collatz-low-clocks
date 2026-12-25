set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2314.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2314, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2314 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2314.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2314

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










/-- Cell 0 at j = 2314: u = 0 + 2314*2 = 4628, B = 2665810, arrivals 80/169. -/
theorem cell0_arrivals :
    iter 80 2665810 = 1 ∧ iter 169 23992289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2665810 ↔ P 23992289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2665810 ≠ iter k 23992289 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2314: u = 1 + 2314*4 = 9257, B = 5332114, arrivals 170/124. -/
theorem cell1_arrivals :
    iter 170 5332114 = 1 ∧ iter 124 47989025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5332114 ↔ P 47989025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 5332114 = iter 169 47989025 := by
  decide +kernel
/-- Cell 2 at j = 2314: u = 7 + 2314*8 = 18519, B = 10667026, arrivals 106/171. -/
theorem cell2_arrivals :
    iter 106 10667026 = 1 ∧ iter 171 96003233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10667026 ↔ P 96003233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10667026 ≠ iter k 96003233 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2314: u = 11 + 2314*16 = 37035, B = 21332242, arrivals 99/172. -/
theorem cell3_arrivals :
    iter 99 21332242 = 1 ∧ iter 172 191990177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21332242 ↔ P 191990177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21332242 ≠ iter k 191990177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2314: u = 19 + 2314*32 = 74067, B = 42662674, arrivals 108/154. -/
theorem cell4_arrivals :
    iter 108 42662674 = 1 ∧ iter 154 383964065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42662674 ↔ P 383964065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 42662674 = iter 153 383964065 := by
  decide +kernel
/-- Cell 5 at j = 2314: u = 3 + 2314*64 = 148099, B = 85305106, arrivals 85/101. -/
theorem cell5_arrivals :
    iter 85 85305106 = 1 ∧ iter 101 767745953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85305106 ↔ P 767745953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 100, value 2. -/
theorem cell5_meet : iter 100 85305106 = iter 100 767745953 := by
  decide +kernel
/-- Cell 6 at j = 2314: u = 99 + 2314*128 = 296291, B = 170663698, arrivals 86/156. -/
theorem cell6_arrivals :
    iter 86 170663698 = 1 ∧ iter 156 1535973281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170663698 ↔ P 1535973281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 155, value 2. -/
theorem cell6_meet : iter 155 170663698 = iter 155 1535973281 := by
  decide +kernel
/-- Cell 7 at j = 2314: u = 35 + 2314*256 = 592419, B = 341233426, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 341233426 = 1 ∧ iter 87 3071100833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341233426 ↔ P 3071100833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 16213547. -/
theorem cell7_meet : iter 25 341233426 = iter 25 3071100833 := by
  decide +kernel
/-- Cell 8 at j = 2314: u = 419 + 2314*512 = 1185187, B = 682667794, arrivals 120/177. -/
theorem cell8_arrivals :
    iter 120 682667794 = 1 ∧ iter 177 6144010145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682667794 ↔ P 6144010145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 682667794 ≠ iter k 6144010145 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2314: u = 675 + 2314*1024 = 2370211, B = 1365241618, arrivals 105/105. -/
theorem cell9_arrivals :
    iter 105 1365241618 = 1 ∧ iter 105 12287174561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1365241618 ↔ P 12287174561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 2164736. -/
theorem cell9_meet : iter 41 1365241618 = iter 41 12287174561 := by
  decide +kernel
/-- Cell 10 at j = 2314: u = 163 + 2314*2048 = 4739235, B = 2729799442, arrivals 122/141. -/
theorem cell10_arrivals :
    iter 122 2729799442 = 1 ∧ iter 141 24568194977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2729799442 ↔ P 24568194977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2729799442 ≠ iter k 24568194977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2314: u = 1187 + 2314*4096 = 9479331, B = 5460094738, arrivals 199/175. -/
theorem cell11_arrivals :
    iter 199 5460094738 = 1 ∧ iter 175 49140852641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5460094738 ↔ P 49140852641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 5460094738 = iter 198 49140852641 := by
  decide +kernel
/-- Cell 12 at j = 2314: u = 7331 + 2314*8192 = 18963619, B = 10923044626, arrivals 181/303. -/
theorem cell12_arrivals :
    iter 181 10923044626 = 1 ∧ iter 303 98307401633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10923044626 ↔ P 98307401633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 302, value 2. -/
theorem cell12_meet : iter 302 10923044626 = iter 302 98307401633 := by
  decide +kernel
/-- Cell 13 at j = 2314: u = 3235 + 2314*16384 = 37915811, B = 21839507218, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 21839507218 = 1 ∧ iter 163 196555564961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21839507218 ↔ P 196555564961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 11. -/
theorem cell13_meet : iter 153 21839507218 = iter 153 196555564961 := by
  decide +kernel
/-- Cell 14 at j = 2314: u = 11427 + 2314*32768 = 75836579, B = 43681869586, arrivals 183/183. -/
theorem cell14_arrivals :
    iter 183 43681869586 = 1 ∧ iter 183 393136826273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43681869586 ↔ P 393136826273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 20. -/
theorem cell14_meet : iter 177 43681869586 = iter 177 393136826273 := by
  decide +kernel
/-- Cell 16 at j = 2314: u = 27811 + 2314*131072 = 303328419, B = 174717169426, arrivals 166/269. -/
theorem cell16_arrivals :
    iter 166 174717169426 = 1 ∧ iter 269 1572454524833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174717169426 ↔ P 1572454524833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 174717169426 ≠ iter k 1572454524833 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2314: u = 224419 + 2314*262144 = 606825635, B = 349531565842, arrivals 113/186. -/
theorem cell17_arrivals :
    iter 113 349531565842 = 1 ∧ iter 186 3145784092577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349531565842 ↔ P 3145784092577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 349531565842 ≠ iter k 3145784092577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2314: u = 93347 + 2314*524288 = 1213295779, B = 698858368786, arrivals 206/206. -/
theorem cell18_arrivals :
    iter 206 698858368786 = 1 ∧ iter 206 6289725319073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698858368786 ↔ P 6289725319073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 65, value 35101010. -/
theorem cell18_meet : iter 65 698858368786 = iter 65 6289725319073 := by
  decide +kernel
/-- Cell 28 at j = 2314: u = 409824419 + 2314*452984832 = 1048616725667, B = 604003233984274, arrivals 203/203. -/
theorem cell28_arrivals :
    iter 203 604003233984274 = 1 ∧ iter 203 5436029105858465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604003233984274 ↔ P 5436029105858465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 113, value 1127396. -/
theorem cell28_meet : iter 113 604003233984274 = iter 113 5436029105858465 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2314: [0, 2, 3, 8, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2665810 ≠ iter k 23992289 ∧
    iter k 10667026 ≠ iter k 96003233 ∧
    iter k 21332242 ≠ iter k 191990177 ∧
    iter k 682667794 ≠ iter k 6144010145 ∧
    iter k 2729799442 ≠ iter k 24568194977 ∧
    iter k 174717169426 ≠ iter k 1572454524833 ∧
    iter k 349531565842 ≠ iter k 3145784092577 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2314
