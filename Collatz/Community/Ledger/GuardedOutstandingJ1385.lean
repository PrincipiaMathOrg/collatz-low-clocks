set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1385.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1385, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1385 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1385.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1385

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










/-- Cell 0 at j = 1385: u = 0 + 1385*2 = 2770, B = 1595602, arrivals 100/173. -/
theorem cell0_arrivals :
    iter 100 1595602 = 1 ∧ iter 173 14360417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1595602 ↔ P 14360417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1595602 ≠ iter k 14360417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1385: u = 1 + 1385*4 = 5541, B = 3191698, arrivals 71/155. -/
theorem cell1_arrivals :
    iter 71 3191698 = 1 ∧ iter 155 28725281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3191698 ↔ P 28725281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 3191698 = iter 154 28725281 := by
  decide +kernel
/-- Cell 2 at j = 1385: u = 7 + 1385*8 = 11087, B = 6386194, arrivals 213/175. -/
theorem cell2_arrivals :
    iter 213 6386194 = 1 ∧ iter 175 57475745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6386194 ↔ P 57475745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 6386194 = iter 212 57475745 := by
  decide +kernel
/-- Cell 3 at j = 1385: u = 11 + 1385*16 = 22171, B = 12770578, arrivals 195/195. -/
theorem cell3_arrivals :
    iter 195 12770578 = 1 ∧ iter 195 114935201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12770578 ↔ P 114935201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 106, value 2225. -/
theorem cell3_meet : iter 106 12770578 = iter 106 114935201 := by
  decide +kernel
/-- Cell 4 at j = 1385: u = 19 + 1385*32 = 44339, B = 25539346, arrivals 158/158. -/
theorem cell4_arrivals :
    iter 158 25539346 = 1 ∧ iter 158 229854113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25539346 ↔ P 229854113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 45, value 22781. -/
theorem cell4_meet : iter 45 25539346 = iter 45 229854113 := by
  decide +kernel
/-- Cell 5 at j = 1385: u = 3 + 1385*64 = 88643, B = 51058450, arrivals 216/216. -/
theorem cell5_arrivals :
    iter 216 51058450 = 1 ∧ iter 216 459526049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51058450 ↔ P 459526049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 10917083. -/
theorem cell5_meet : iter 26 51058450 = iter 26 459526049 := by
  decide +kernel
/-- Cell 6 at j = 1385: u = 99 + 1385*128 = 177379, B = 102170386, arrivals 179/76. -/
theorem cell6_arrivals :
    iter 179 102170386 = 1 ∧ iter 76 919533473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102170386 ↔ P 919533473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 102170386 ≠ iter k 919533473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1385: u = 35 + 1385*256 = 354595, B = 204246802, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 204246802 = 1 ∧ iter 161 1838221217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204246802 ↔ P 1838221217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 30671615. -/
theorem cell7_meet : iter 17 204246802 = iter 17 1838221217 := by
  decide +kernel
/-- Cell 8 at j = 1385: u = 419 + 1385*512 = 709539, B = 408694546, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 408694546 = 1 ∧ iter 181 3678250913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408694546 ↔ P 3678250913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 23015027. -/
theorem cell8_meet : iter 20 408694546 = iter 20 3678250913 := by
  decide +kernel
/-- Cell 9 at j = 1385: u = 675 + 1385*1024 = 1418915, B = 817295122, arrivals 106/106. -/
theorem cell9_arrivals :
    iter 106 817295122 = 1 ∧ iter 106 7355656097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817295122 ↔ P 7355656097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 23012381. -/
theorem cell9_meet : iter 21 817295122 = iter 21 7355656097 := by
  decide +kernel
/-- Cell 10 at j = 1385: u = 163 + 1385*2048 = 2836643, B = 1633906450, arrivals 110/110. -/
theorem cell10_arrivals :
    iter 110 1633906450 = 1 ∧ iter 110 14705158049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1633906450 ↔ P 14705158049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 56, value 57638. -/
theorem cell10_meet : iter 56 1633906450 = iter 56 14705158049 := by
  decide +kernel
/-- Cell 11 at j = 1385: u = 1187 + 1385*4096 = 5674147, B = 3268308754, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 3268308754 = 1 ∧ iter 184 29414778785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3268308754 ↔ P 29414778785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 55277336. -/
theorem cell11_meet : iter 36 3268308754 = iter 36 29414778785 := by
  decide +kernel
/-- Cell 12 at j = 1385: u = 7331 + 1385*8192 = 11353251, B = 6539472658, arrivals 112/185. -/
theorem cell12_arrivals :
    iter 112 6539472658 = 1 ∧ iter 185 58855253921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6539472658 ↔ P 58855253921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6539472658 ≠ iter k 58855253921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1385: u = 3235 + 1385*16384 = 22695075, B = 13072363282, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 13072363282 = 1 ∧ iter 186 117651269537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13072363282 ↔ P 117651269537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 5181905. -/
theorem cell13_meet : iter 43 13072363282 = iter 43 117651269537 := by
  decide +kernel
/-- Cell 14 at j = 1385: u = 11427 + 1385*32768 = 45395107, B = 26147581714, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 26147581714 = 1 ∧ iter 187 235328235425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26147581714 ↔ P 235328235425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 20. -/
theorem cell14_meet : iter 181 26147581714 = iter 181 235328235425 := by
  decide +kernel
/-- Cell 16 at j = 1385: u = 27811 + 1385*131072 = 181562531, B = 104580017938, arrivals 124/170. -/
theorem cell16_arrivals :
    iter 124 104580017938 = 1 ∧ iter 170 941220161441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104580017938 ↔ P 941220161441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 104580017938 = iter 169 941220161441 := by
  decide +kernel
/-- Cell 17 at j = 1385: u = 224419 + 1385*262144 = 363293859, B = 209257262866, arrivals 209/209. -/
theorem cell17_arrivals :
    iter 209 209257262866 = 1 ∧ iter 209 1883315365793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209257262866 ↔ P 1883315365793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 127, value 470. -/
theorem cell17_meet : iter 127 209257262866 = iter 127 1883315365793 := by
  decide +kernel
/-- Cell 18 at j = 1385: u = 93347 + 1385*524288 = 726232227, B = 418309762834, arrivals 172/199. -/
theorem cell18_arrivals :
    iter 172 418309762834 = 1 ∧ iter 199 3764787865505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418309762834 ↔ P 3764787865505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 418309762834 ≠ iter k 3764787865505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1385: u = 409824419 + 1385*452984832 = 627793816739, B = 361609238441746, arrivals 204/256. -/
theorem cell28_arrivals :
    iter 204 361609238441746 = 1 ∧ iter 256 3254483145975713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361609238441746 ↔ P 3254483145975713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 255, value 2. -/
theorem cell28_meet : iter 255 361609238441746 = iter 255 3254483145975713 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1385: [0, 6, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1595602 ≠ iter k 14360417 ∧
    iter k 102170386 ≠ iter k 919533473 ∧
    iter k 6539472658 ≠ iter k 58855253921 ∧
    iter k 418309762834 ≠ iter k 3764787865505 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1385
