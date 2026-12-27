set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2996.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2996, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2996 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2996.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2996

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










/-- Cell 0 at j = 2996: u = 0 + 2996*2 = 5992, B = 3451474, arrivals 144/98. -/
theorem cell0_arrivals :
    iter 144 3451474 = 1 ∧ iter 98 31063265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3451474 ↔ P 31063265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3451474 = iter 143 31063265 := by
  decide +kernel
/-- Cell 1 at j = 2996: u = 1 + 2996*4 = 11985, B = 6903442, arrivals 69/107. -/
theorem cell1_arrivals :
    iter 69 6903442 = 1 ∧ iter 107 62130977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6903442 ↔ P 62130977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 6903442 = iter 106 62130977 := by
  decide +kernel
/-- Cell 2 at j = 2996: u = 7 + 2996*8 = 23975, B = 13809682, arrivals 122/100. -/
theorem cell2_arrivals :
    iter 122 13809682 = 1 ∧ iter 100 124287137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13809682 ↔ P 124287137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 13809682 = iter 121 124287137 := by
  decide +kernel
/-- Cell 3 at j = 2996: u = 11 + 2996*16 = 47947, B = 27617554, arrivals 185/101. -/
theorem cell3_arrivals :
    iter 185 27617554 = 1 ∧ iter 101 248557985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27617554 ↔ P 248557985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 184, value 2. -/
theorem cell3_meet : iter 184 27617554 = iter 184 248557985 := by
  decide +kernel
/-- Cell 4 at j = 2996: u = 19 + 2996*32 = 95891, B = 55233298, arrivals 102/102. -/
theorem cell4_arrivals :
    iter 102 55233298 = 1 ∧ iter 102 497099681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55233298 ↔ P 497099681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 591158. -/
theorem cell4_meet : iter 43 55233298 = iter 43 497099681 := by
  decide +kernel
/-- Cell 5 at j = 2996: u = 3 + 2996*64 = 191747, B = 110446354, arrivals 76/214. -/
theorem cell5_arrivals :
    iter 76 110446354 = 1 ∧ iter 214 994017185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110446354 ↔ P 994017185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 213, value 2. -/
theorem cell5_meet : iter 213 110446354 = iter 213 994017185 := by
  decide +kernel
/-- Cell 6 at j = 2996: u = 99 + 2996*128 = 383587, B = 220946194, arrivals 104/126. -/
theorem cell6_arrivals :
    iter 104 220946194 = 1 ∧ iter 126 1988515745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220946194 ↔ P 1988515745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 125, value 2. -/
theorem cell6_meet : iter 125 220946194 = iter 125 1988515745 := by
  decide +kernel
/-- Cell 7 at j = 2996: u = 35 + 2996*256 = 767011, B = 441798418, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 441798418 = 1 ∧ iter 75 3976185761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441798418 ↔ P 3976185761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44229728. -/
theorem cell7_meet : iter 16 441798418 = iter 16 3976185761 := by
  decide +kernel
/-- Cell 8 at j = 2996: u = 419 + 2996*512 = 1534371, B = 883797778, arrivals 114/79. -/
theorem cell8_arrivals :
    iter 114 883797778 = 1 ∧ iter 79 7954180001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883797778 ↔ P 7954180001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 883797778 ≠ iter k 7954180001 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2996: u = 675 + 2996*1024 = 3068579, B = 1767501586, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1767501586 = 1 ∧ iter 129 15907514273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1767501586 ↔ P 15907514273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 117, value 452. -/
theorem cell9_meet : iter 117 1767501586 = iter 117 15907514273 := by
  decide +kernel
/-- Cell 10 at j = 2996: u = 163 + 2996*2048 = 6135971, B = 3534319378, arrivals 116/165. -/
theorem cell10_arrivals :
    iter 116 3534319378 = 1 ∧ iter 165 31808874401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3534319378 ↔ P 31808874401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3534319378 ≠ iter k 31808874401 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2996: u = 1187 + 2996*4096 = 12272803, B = 7069134610, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 7069134610 = 1 ∧ iter 147 63622211489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7069134610 ↔ P 63622211489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 74641466. -/
theorem cell11_meet : iter 24 7069134610 = iter 24 63622211489 := by
  decide +kernel
/-- Cell 12 at j = 2996: u = 7331 + 2996*8192 = 24550563, B = 14141124370, arrivals 137/240. -/
theorem cell12_arrivals :
    iter 137 14141124370 = 1 ∧ iter 240 127270119329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14141124370 ↔ P 127270119329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14141124370 ≠ iter k 127270119329 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2996: u = 3235 + 2996*16384 = 49089699, B = 28275666706, arrivals 111/214. -/
theorem cell13_arrivals :
    iter 111 28275666706 = 1 ∧ iter 214 254481000353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28275666706 ↔ P 254481000353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28275666706 ≠ iter k 254481000353 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2996: u = 11427 + 2996*32768 = 98184355, B = 56554188562, arrivals 234/150. -/
theorem cell14_arrivals :
    iter 234 56554188562 = 1 ∧ iter 150 508987697057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56554188562 ↔ P 508987697057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 56554188562 = iter 233 508987697057 := by
  decide +kernel
/-- Cell 16 at j = 2996: u = 27811 + 2996*131072 = 392719523, B = 226206445330, arrivals 290/217. -/
theorem cell16_arrivals :
    iter 290 226206445330 = 1 ∧ iter 217 2035858007969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226206445330 ↔ P 2035858007969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 226206445330 ≠ iter k 2035858007969 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2996: u = 224419 + 2996*262144 = 785607843, B = 452510117650, arrivals 153/161. -/
theorem cell17_arrivals :
    iter 153 452510117650 = 1 ∧ iter 161 4072591058849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452510117650 ↔ P 4072591058849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 160, value 2. -/
theorem cell17_meet : iter 160 452510117650 = iter 160 4072591058849 := by
  decide +kernel
/-- Cell 18 at j = 2996: u = 93347 + 2996*524288 = 1570860195, B = 904815472402, arrivals 138/124. -/
theorem cell18_arrivals :
    iter 138 904815472402 = 1 ∧ iter 124 8143339251617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904815472402 ↔ P 8143339251617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 137, value 2. -/
theorem cell18_meet : iter 137 904815472402 = iter 137 8143339251617 := by
  decide +kernel
/-- Cell 28 at j = 2996: u = 409824419 + 2996*452984832 = 1357552381091, B = 781950171508498, arrivals 270/270. -/
theorem cell28_arrivals :
    iter 270 781950171508498 = 1 ∧ iter 270 7037551543576481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781950171508498 ↔ P 7037551543576481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 348711991811. -/
theorem cell28_meet : iter 46 781950171508498 = iter 46 7037551543576481 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2996: [8, 10, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 883797778 ≠ iter k 7954180001 ∧
    iter k 3534319378 ≠ iter k 31808874401 ∧
    iter k 14141124370 ≠ iter k 127270119329 ∧
    iter k 28275666706 ≠ iter k 254481000353 ∧
    iter k 226206445330 ≠ iter k 2035858007969 :=
  ⟨cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2996
