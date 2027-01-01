set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3273.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3273, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3273 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3273.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3273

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










/-- Cell 0 at j = 3273: u = 0 + 3273*2 = 6546, B = 3770578, arrivals 76/76. -/
theorem cell0_arrivals :
    iter 76 3770578 = 1 ∧ iter 76 33935201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3770578 ↔ P 33935201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 6299. -/
theorem cell0_meet : iter 33 3770578 = iter 33 33935201 := by
  decide +kernel
/-- Cell 1 at j = 3273: u = 1 + 3273*4 = 13093, B = 7541650, arrivals 77/180. -/
theorem cell1_arrivals :
    iter 77 7541650 = 1 ∧ iter 180 67874849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7541650 ↔ P 67874849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7541650 ≠ iter k 67874849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3273: u = 7 + 3273*8 = 26191, B = 15086098, arrivals 81/116. -/
theorem cell2_arrivals :
    iter 81 15086098 = 1 ∧ iter 116 135774881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15086098 ↔ P 135774881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15086098 ≠ iter k 135774881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3273: u = 11 + 3273*16 = 52379, B = 30170386, arrivals 117/82. -/
theorem cell3_arrivals :
    iter 117 30170386 = 1 ∧ iter 82 271533473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30170386 ↔ P 271533473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30170386 ≠ iter k 271533473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3273: u = 19 + 3273*32 = 104755, B = 60338962, arrivals 240/145. -/
theorem cell4_arrivals :
    iter 240 60338962 = 1 ∧ iter 145 543050657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60338962 ↔ P 543050657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60338962 ≠ iter k 543050657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3273: u = 3 + 3273*64 = 209475, B = 120657682, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 120657682 = 1 ∧ iter 157 1085919137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120657682 ↔ P 1085919137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 30575963. -/
theorem cell5_meet : iter 21 120657682 = iter 21 1085919137 := by
  decide +kernel
/-- Cell 6 at j = 3273: u = 99 + 3273*128 = 419043, B = 241368850, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 241368850 = 1 ∧ iter 120 2172319649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241368850 ↔ P 2172319649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 40776986. -/
theorem cell6_meet : iter 20 241368850 = iter 20 2172319649 := by
  decide +kernel
/-- Cell 7 at j = 3273: u = 35 + 3273*256 = 837923, B = 482643730, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 482643730 = 1 ∧ iter 140 4343793569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482643730 ↔ P 4343793569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 72478307. -/
theorem cell7_meet : iter 17 482643730 = iter 17 4343793569 := by
  decide +kernel
/-- Cell 8 at j = 3273: u = 419 + 3273*512 = 1676195, B = 965488402, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 965488402 = 1 ∧ iter 87 8689395617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965488402 ↔ P 8689395617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 54370046. -/
theorem cell8_meet : iter 20 965488402 = iter 20 8689395617 := by
  decide +kernel
/-- Cell 9 at j = 3273: u = 675 + 3273*1024 = 3352227, B = 1930882834, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 1930882834 = 1 ∧ iter 123 17377945505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1930882834 ↔ P 17377945505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 54367400. -/
theorem cell9_meet : iter 21 1930882834 = iter 21 17377945505 := by
  decide +kernel
/-- Cell 10 at j = 3273: u = 163 + 3273*2048 = 6703267, B = 3861081874, arrivals 254/86. -/
theorem cell10_arrivals :
    iter 254 3861081874 = 1 ∧ iter 86 34749736865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3861081874 ↔ P 34749736865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 253, value 2. -/
theorem cell10_meet : iter 253 3861081874 = iter 253 34749736865 := by
  decide +kernel
/-- Cell 11 at j = 3273: u = 1187 + 3273*4096 = 13407395, B = 7722659602, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 7722659602 = 1 ∧ iter 190 69503936417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7722659602 ↔ P 69503936417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 139, value 6743. -/
theorem cell11_meet : iter 139 7722659602 = iter 139 69503936417 := by
  decide +kernel
/-- Cell 12 at j = 3273: u = 7331 + 3273*8192 = 26819747, B = 15448174354, arrivals 153/126. -/
theorem cell12_arrivals :
    iter 153 15448174354 = 1 ∧ iter 126 139033569185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15448174354 ↔ P 139033569185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15448174354 ≠ iter k 139033569185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3273: u = 3235 + 3273*16384 = 53628067, B = 30889766674, arrivals 192/192. -/
theorem cell13_arrivals :
    iter 192 30889766674 = 1 ∧ iter 192 278007900065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30889766674 ↔ P 278007900065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 58841165. -/
theorem cell13_meet : iter 55 30889766674 = iter 55 278007900065 := by
  decide +kernel
/-- Cell 14 at j = 3273: u = 11427 + 3273*32768 = 107261091, B = 61782388498, arrivals 212/253. -/
theorem cell14_arrivals :
    iter 212 61782388498 = 1 ∧ iter 253 556041496481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61782388498 ↔ P 556041496481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61782388498 ≠ iter k 556041496481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3273: u = 27811 + 3273*131072 = 429026467, B = 247119245074, arrivals 260/122. -/
theorem cell16_arrivals :
    iter 260 247119245074 = 1 ∧ iter 122 2224073205665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247119245074 ↔ P 2224073205665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 259, value 2. -/
theorem cell16_meet : iter 259 247119245074 = iter 259 2224073205665 := by
  decide +kernel
/-- Cell 17 at j = 3273: u = 224419 + 3273*262144 = 858221731, B = 494335717138, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 494335717138 = 1 ∧ iter 158 4449021454241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494335717138 ↔ P 4449021454241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 12629. -/
theorem cell17_meet : iter 133 494335717138 = iter 133 4449021454241 := by
  decide +kernel
/-- Cell 18 at j = 3273: u = 93347 + 3273*524288 = 1716087971, B = 988466671378, arrivals 143/208. -/
theorem cell18_arrivals :
    iter 143 988466671378 = 1 ∧ iter 208 8896200042401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988466671378 ↔ P 8896200042401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 988466671378 ≠ iter k 8896200042401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3273: u = 409824419 + 3273*452984832 = 1483029179555, B = 854224807423762, arrivals 137/137. -/
theorem cell28_arrivals :
    iter 137 854224807423762 = 1 ∧ iter 137 7688023266813857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854224807423762 ↔ P 7688023266813857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 60266370998. -/
theorem cell28_meet : iter 55 854224807423762 = iter 55 7688023266813857 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3273: [1, 2, 3, 4, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7541650 ≠ iter k 67874849 ∧
    iter k 15086098 ≠ iter k 135774881 ∧
    iter k 30170386 ≠ iter k 271533473 ∧
    iter k 60338962 ≠ iter k 543050657 ∧
    iter k 15448174354 ≠ iter k 139033569185 ∧
    iter k 61782388498 ≠ iter k 556041496481 ∧
    iter k 988466671378 ≠ iter k 8896200042401 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3273
