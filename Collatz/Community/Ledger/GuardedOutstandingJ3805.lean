set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3805.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3805, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3805 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3805.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3805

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










/-- Cell 0 at j = 3805: u = 0 + 3805*2 = 7610, B = 4383442, arrivals 62/146. -/
theorem cell0_arrivals :
    iter 62 4383442 = 1 ∧ iter 146 39450977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4383442 ↔ P 39450977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4383442 = iter 145 39450977 := by
  decide +kernel
/-- Cell 1 at j = 3805: u = 1 + 3805*4 = 15221, B = 8767378, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 8767378 = 1 ∧ iter 101 78906401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8767378 ↔ P 78906401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 69, value 6689. -/
theorem cell1_meet : iter 69 8767378 = iter 69 78906401 := by
  decide +kernel
/-- Cell 2 at j = 3805: u = 7 + 3805*8 = 30447, B = 17537554, arrivals 167/197. -/
theorem cell2_arrivals :
    iter 167 17537554 = 1 ∧ iter 197 157837985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17537554 ↔ P 157837985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 17537554 = iter 196 157837985 := by
  decide +kernel
/-- Cell 3 at j = 3805: u = 11 + 3805*16 = 60891, B = 35073298, arrivals 103/117. -/
theorem cell3_arrivals :
    iter 103 35073298 = 1 ∧ iter 117 315659681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35073298 ↔ P 315659681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 35073298 = iter 116 315659681 := by
  decide +kernel
/-- Cell 4 at j = 3805: u = 19 + 3805*32 = 121779, B = 70144786, arrivals 150/207. -/
theorem cell4_arrivals :
    iter 150 70144786 = 1 ∧ iter 207 631303073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70144786 ↔ P 631303073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70144786 ≠ iter k 631303073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3805: u = 3 + 3805*64 = 243523, B = 140269330, arrivals 208/235. -/
theorem cell5_arrivals :
    iter 208 140269330 = 1 ∧ iter 235 1262423969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140269330 ↔ P 1262423969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140269330 ≠ iter k 1262423969 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3805: u = 99 + 3805*128 = 487139, B = 280592146, arrivals 120/106. -/
theorem cell6_arrivals :
    iter 120 280592146 = 1 ∧ iter 106 2525329313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280592146 ↔ P 2525329313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 119, value 2. -/
theorem cell6_meet : iter 119 280592146 = iter 119 2525329313 := by
  decide +kernel
/-- Cell 7 at j = 3805: u = 35 + 3805*256 = 974115, B = 561090322, arrivals 110/126. -/
theorem cell7_arrivals :
    iter 110 561090322 = 1 ∧ iter 126 5049812897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561090322 ↔ P 5049812897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 125, value 2. -/
theorem cell7_meet : iter 125 561090322 = iter 125 5049812897 := by
  decide +kernel
/-- Cell 8 at j = 3805: u = 419 + 3805*512 = 1948579, B = 1122381586, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1122381586 = 1 ∧ iter 154 10101434273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122381586 ↔ P 10101434273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 333686. -/
theorem cell8_meet : iter 45 1122381586 = iter 45 10101434273 := by
  decide +kernel
/-- Cell 9 at j = 3805: u = 675 + 3805*1024 = 3896995, B = 2244669202, arrivals 155/139. -/
theorem cell9_arrivals :
    iter 155 2244669202 = 1 ∧ iter 139 20202022817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2244669202 ↔ P 20202022817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2244669202 = iter 154 20202022817 := by
  decide +kernel
/-- Cell 10 at j = 3805: u = 163 + 3805*2048 = 7792803, B = 4488654610, arrivals 213/213. -/
theorem cell10_arrivals :
    iter 213 4488654610 = 1 ∧ iter 213 40397891489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4488654610 ↔ P 40397891489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 56, value 475019. -/
theorem cell10_meet : iter 56 4488654610 = iter 56 40397891489 := by
  decide +kernel
/-- Cell 11 at j = 3805: u = 1187 + 3805*4096 = 15586467, B = 8977805074, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 8977805074 = 1 ∧ iter 157 80800245665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8977805074 ↔ P 80800245665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 341646275. -/
theorem cell11_meet : iter 38 8977805074 = iter 38 80800245665 := by
  decide +kernel
/-- Cell 12 at j = 3805: u = 7331 + 3805*8192 = 31177891, B = 17958465298, arrivals 177/158. -/
theorem cell12_arrivals :
    iter 177 17958465298 = 1 ∧ iter 158 161626187681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17958465298 ↔ P 161626187681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17958465298 ≠ iter k 161626187681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3805: u = 3235 + 3805*16384 = 62344355, B = 35910348562, arrivals 216/113. -/
theorem cell13_arrivals :
    iter 216 35910348562 = 1 ∧ iter 113 323193137057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35910348562 ↔ P 323193137057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35910348562 ≠ iter k 323193137057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3805: u = 11427 + 3805*32768 = 124693667, B = 71823552274, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 71823552274 = 1 ∧ iter 182 646411970465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71823552274 ↔ P 646411970465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 809840735. -/
theorem cell14_meet : iter 35 71823552274 = iter 35 646411970465 := by
  decide +kernel
/-- Cell 16 at j = 3805: u = 27811 + 3805*131072 = 498756771, B = 287283900178, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 287283900178 = 1 ∧ iter 116 2585555101601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287283900178 ↔ P 2585555101601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 14996513. -/
theorem cell16_meet : iter 38 287283900178 = iter 38 2585555101601 := by
  decide +kernel
/-- Cell 17 at j = 3805: u = 224419 + 3805*262144 = 997682339, B = 574665027346, arrivals 131/247. -/
theorem cell17_arrivals :
    iter 131 574665027346 = 1 ∧ iter 247 5171985246113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574665027346 ↔ P 5171985246113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 246, value 2. -/
theorem cell17_meet : iter 246 574665027346 = iter 246 5171985246113 := by
  decide +kernel
/-- Cell 18 at j = 3805: u = 93347 + 3805*524288 = 1995009187, B = 1149125291794, arrivals 148/240. -/
theorem cell18_arrivals :
    iter 148 1149125291794 = 1 ∧ iter 240 10342127626145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149125291794 ↔ P 10342127626145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 239, value 2. -/
theorem cell18_meet : iter 239 1149125291794 = iter 239 10342127626145 := by
  decide +kernel
/-- Cell 28 at j = 3805: u = 409824419 + 3805*452984832 = 1724017110179, B = 993033855463186, arrivals 188/169. -/
theorem cell28_arrivals :
    iter 188 993033855463186 = 1 ∧ iter 169 8937304699168673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993033855463186 ↔ P 8937304699168673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 993033855463186 ≠ iter k 8937304699168673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3805: [4, 5, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 70144786 ≠ iter k 631303073 ∧
    iter k 140269330 ≠ iter k 1262423969 ∧
    iter k 17958465298 ≠ iter k 161626187681 ∧
    iter k 35910348562 ≠ iter k 323193137057 ∧
    iter k 993033855463186 ≠ iter k 8937304699168673 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3805
