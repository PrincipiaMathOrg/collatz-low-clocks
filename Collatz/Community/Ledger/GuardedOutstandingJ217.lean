set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 217.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 217, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 217 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 217.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ217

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










/-- Cell 0 at j = 217: u = 0 + 217*2 = 434, B = 250066, arrivals 61/75. -/
theorem cell0_arrivals :
    iter 61 250066 = 1 ∧ iter 75 2250593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250066 ↔ P 2250593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 2. -/
theorem cell0_meet : iter 74 250066 = iter 74 2250593 := by
  decide +kernel
/-- Cell 1 at j = 217: u = 1 + 217*4 = 869, B = 500626, arrivals 119/62. -/
theorem cell1_arrivals :
    iter 119 500626 = 1 ∧ iter 62 4505633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500626 ↔ P 4505633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 500626 ≠ iter k 4505633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 217: u = 7 + 217*8 = 1743, B = 1004050, arrivals 101/109. -/
theorem cell2_arrivals :
    iter 101 1004050 = 1 ∧ iter 109 9036449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004050 ↔ P 9036449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 1004050 = iter 108 9036449 := by
  decide +kernel
/-- Cell 3 at j = 217: u = 11 + 217*16 = 3483, B = 2006290, arrivals 102/205. -/
theorem cell3_arrivals :
    iter 102 2006290 = 1 ∧ iter 205 18056609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2006290 ↔ P 18056609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2006290 ≠ iter k 18056609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 217: u = 19 + 217*32 = 6963, B = 4010770, arrivals 79/79. -/
theorem cell4_arrivals :
    iter 79 4010770 = 1 ∧ iter 79 36096929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4010770 ↔ P 36096929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 45, value 289757. -/
theorem cell4_meet : iter 45 4010770 = iter 45 36096929 := by
  decide +kernel
/-- Cell 5 at j = 217: u = 3 + 217*64 = 13891, B = 8001298, arrivals 169/85. -/
theorem cell5_arrivals :
    iter 169 8001298 = 1 ∧ iter 85 72011681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8001298 ↔ P 72011681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 168, value 2. -/
theorem cell5_meet : iter 168 8001298 = iter 168 72011681 := by
  decide +kernel
/-- Cell 6 at j = 217: u = 99 + 217*128 = 27875, B = 16056082, arrivals 113/189. -/
theorem cell6_arrivals :
    iter 113 16056082 = 1 ∧ iter 189 144504737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16056082 ↔ P 144504737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 188, value 2. -/
theorem cell6_meet : iter 188 16056082 = iter 188 144504737 := by
  decide +kernel
/-- Cell 7 at j = 217: u = 35 + 217*256 = 55587, B = 32018194, arrivals 71/71. -/
theorem cell7_arrivals :
    iter 71 32018194 = 1 ∧ iter 71 288163745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32018194 ↔ P 288163745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 4808153. -/
theorem cell7_meet : iter 17 32018194 = iter 17 288163745 := by
  decide +kernel
/-- Cell 8 at j = 217: u = 419 + 217*512 = 111523, B = 64237330, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 64237330 = 1 ∧ iter 115 578135969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64237330 ↔ P 578135969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 321914. -/
theorem cell8_meet : iter 33 64237330 = iter 33 578135969 := by
  decide +kernel
/-- Cell 9 at j = 217: u = 675 + 217*1024 = 222883, B = 128380690, arrivals 108/127. -/
theorem cell9_arrivals :
    iter 108 128380690 = 1 ∧ iter 127 1155426209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128380690 ↔ P 1155426209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 128380690 ≠ iter k 1155426209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 217: u = 163 + 217*2048 = 444579, B = 256077586, arrivals 90/120. -/
theorem cell10_arrivals :
    iter 90 256077586 = 1 ∧ iter 120 2304698273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256077586 ↔ P 2304698273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 119, value 2. -/
theorem cell10_meet : iter 119 256077586 = iter 119 2304698273 := by
  decide +kernel
/-- Cell 11 at j = 217: u = 1187 + 217*4096 = 890019, B = 512651026, arrivals 137/194. -/
theorem cell11_arrivals :
    iter 137 512651026 = 1 ∧ iter 194 4613859233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512651026 ↔ P 4613859233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 512651026 ≠ iter k 4613859233 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 217: u = 7331 + 217*8192 = 1784995, B = 1028157202, arrivals 92/92. -/
theorem cell12_arrivals :
    iter 92 1028157202 = 1 ∧ iter 92 9253414817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028157202 ↔ P 9253414817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 67, value 4304. -/
theorem cell12_meet : iter 67 1028157202 = iter 67 9253414817 := by
  decide +kernel
/-- Cell 13 at j = 217: u = 3235 + 217*16384 = 3558563, B = 2049732370, arrivals 74/177. -/
theorem cell13_arrivals :
    iter 74 2049732370 = 1 ∧ iter 177 18447591329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2049732370 ↔ P 18447591329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2049732370 ≠ iter k 18447591329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 217: u = 11427 + 217*32768 = 7122083, B = 4102319890, arrivals 216/186. -/
theorem cell14_arrivals :
    iter 216 4102319890 = 1 ∧ iter 186 36920879009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4102319890 ↔ P 36920879009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 215, value 2. -/
theorem cell14_meet : iter 215 4102319890 = iter 215 36920879009 := by
  decide +kernel
/-- Cell 16 at j = 217: u = 27811 + 217*131072 = 28470435, B = 16398970642, arrivals 199/264. -/
theorem cell16_arrivals :
    iter 199 16398970642 = 1 ∧ iter 264 147590735777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16398970642 ↔ P 147590735777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 16398970642 ≠ iter k 147590735777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 217: u = 224419 + 217*262144 = 57109667, B = 32895168274, arrivals 143/246. -/
theorem cell17_arrivals :
    iter 143 32895168274 = 1 ∧ iter 246 296056514465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32895168274 ↔ P 296056514465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 32895168274 ≠ iter k 296056514465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 217: u = 93347 + 217*524288 = 113863843, B = 65585573650, arrivals 125/147. -/
theorem cell18_arrivals :
    iter 125 65585573650 = 1 ∧ iter 147 590270162849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65585573650 ↔ P 590270162849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 146, value 2. -/
theorem cell18_meet : iter 146 65585573650 = iter 146 590270162849 := by
  decide +kernel
/-- Cell 28 at j = 217: u = 409824419 + 217*452984832 = 98707532963, B = 56855538986770, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 56855538986770 = 1 ∧ iter 206 511699850880929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56855538986770 ↔ P 511699850880929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 11871668414. -/
theorem cell28_meet : iter 36 56855538986770 = iter 36 511699850880929 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 217: [1, 3, 9, 11, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 500626 ≠ iter k 4505633 ∧
    iter k 2006290 ≠ iter k 18056609 ∧
    iter k 128380690 ≠ iter k 1155426209 ∧
    iter k 512651026 ≠ iter k 4613859233 ∧
    iter k 2049732370 ≠ iter k 18447591329 ∧
    iter k 16398970642 ≠ iter k 147590735777 ∧
    iter k 32895168274 ≠ iter k 296056514465 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ217
