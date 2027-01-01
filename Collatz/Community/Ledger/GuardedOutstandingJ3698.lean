set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3698.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3698, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3698 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3698.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3698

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










/-- Cell 0 at j = 3698: u = 0 + 3698*2 = 7396, B = 4260178, arrivals 176/103. -/
theorem cell0_arrivals :
    iter 176 4260178 = 1 ∧ iter 103 38341601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4260178 ↔ P 38341601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4260178 ≠ iter k 38341601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3698: u = 1 + 3698*4 = 14793, B = 8520850, arrivals 131/93. -/
theorem cell1_arrivals :
    iter 131 8520850 = 1 ∧ iter 93 76687649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8520850 ↔ P 76687649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8520850 = iter 130 76687649 := by
  decide +kernel
/-- Cell 2 at j = 3698: u = 7 + 3698*8 = 29591, B = 17044498, arrivals 70/102. -/
theorem cell2_arrivals :
    iter 70 17044498 = 1 ∧ iter 102 153400481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17044498 ↔ P 153400481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 17044498 = iter 101 153400481 := by
  decide +kernel
/-- Cell 3 at j = 3698: u = 11 + 3698*16 = 59179, B = 34087186, arrivals 155/87. -/
theorem cell3_arrivals :
    iter 155 34087186 = 1 ∧ iter 87 306784673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34087186 ↔ P 306784673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 34087186 = iter 154 306784673 := by
  decide +kernel
/-- Cell 4 at j = 3698: u = 19 + 3698*32 = 118355, B = 68172562, arrivals 172/153. -/
theorem cell4_arrivals :
    iter 172 68172562 = 1 ∧ iter 153 613553057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68172562 ↔ P 613553057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68172562 ≠ iter k 613553057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3698: u = 3 + 3698*64 = 236675, B = 136324882, arrivals 173/78. -/
theorem cell5_arrivals :
    iter 173 136324882 = 1 ∧ iter 78 1226923937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136324882 ↔ P 1226923937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136324882 ≠ iter k 1226923937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3698: u = 99 + 3698*128 = 473443, B = 272703250, arrivals 74/247. -/
theorem cell6_arrivals :
    iter 74 272703250 = 1 ∧ iter 247 2454329249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272703250 ↔ P 2454329249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 272703250 ≠ iter k 2454329249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3698: u = 35 + 3698*256 = 946723, B = 545312530, arrivals 80/183. -/
theorem cell7_arrivals :
    iter 80 545312530 = 1 ∧ iter 183 4907812769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545312530 ↔ P 4907812769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 545312530 ≠ iter k 4907812769 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3698: u = 419 + 3698*512 = 1893795, B = 1090826002, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 1090826002 = 1 ∧ iter 76 9817434017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090826002 ↔ P 9817434017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 184284740. -/
theorem cell8_meet : iter 20 1090826002 = iter 20 9817434017 := by
  decide +kernel
/-- Cell 9 at j = 3698: u = 675 + 3698*1024 = 3787427, B = 2181558034, arrivals 161/101. -/
theorem cell9_arrivals :
    iter 161 2181558034 = 1 ∧ iter 101 19634022305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2181558034 ↔ P 19634022305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 2181558034 = iter 160 19634022305 := by
  decide +kernel
/-- Cell 10 at j = 3698: u = 163 + 3698*2048 = 7573667, B = 4362432274, arrivals 113/186. -/
theorem cell10_arrivals :
    iter 113 4362432274 = 1 ∧ iter 186 39261890465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4362432274 ↔ P 39261890465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4362432274 ≠ iter k 39261890465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3698: u = 1187 + 3698*4096 = 15148195, B = 8725360402, arrivals 206/271. -/
theorem cell11_arrivals :
    iter 206 8725360402 = 1 ∧ iter 271 78528243617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8725360402 ↔ P 78528243617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8725360402 ≠ iter k 78528243617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3698: u = 7331 + 3698*8192 = 30301347, B = 17453575954, arrivals 215/207. -/
theorem cell12_arrivals :
    iter 215 17453575954 = 1 ∧ iter 207 157082183585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17453575954 ↔ P 157082183585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 17453575954 = iter 214 157082183585 := by
  decide +kernel
/-- Cell 13 at j = 3698: u = 3235 + 3698*16384 = 60591267, B = 34900569874, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 34900569874 = 1 ∧ iter 189 314105128865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34900569874 ↔ P 314105128865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 31, value 233196203. -/
theorem cell13_meet : iter 31 34900569874 = iter 31 314105128865 := by
  decide +kernel
/-- Cell 14 at j = 3698: u = 11427 + 3698*32768 = 121187491, B = 69803994898, arrivals 117/182. -/
theorem cell14_arrivals :
    iter 117 69803994898 = 1 ∧ iter 182 628235954081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69803994898 ↔ P 628235954081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69803994898 ≠ iter k 628235954081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3698: u = 27811 + 3698*131072 = 484732067, B = 279205670674, arrivals 100/100. -/
theorem cell16_arrivals :
    iter 100 279205670674 = 1 ∧ iter 100 2512851036065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279205670674 ↔ P 2512851036065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 116598566. -/
theorem cell16_meet : iter 35 279205670674 = iter 35 2512851036065 := by
  decide +kernel
/-- Cell 17 at j = 3698: u = 224419 + 3698*262144 = 969632931, B = 558508568338, arrivals 174/269. -/
theorem cell17_arrivals :
    iter 174 558508568338 = 1 ∧ iter 269 5026577115041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558508568338 ↔ P 5026577115041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 558508568338 ≠ iter k 5026577115041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3698: u = 93347 + 3698*524288 = 1938910371, B = 1116812373778, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 1116812373778 = 1 ∧ iter 194 10051311364001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116812373778 ↔ P 10051311364001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 96, value 41645. -/
theorem cell18_meet : iter 96 1116812373778 = iter 96 10051311364001 := by
  decide +kernel
/-- Cell 28 at j = 3698: u = 409824419 + 3698*452984832 = 1675547733155, B = 965115494297362, arrivals 283/259. -/
theorem cell28_arrivals :
    iter 283 965115494297362 = 1 ∧ iter 259 8686039448676257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965115494297362 ↔ P 8686039448676257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 282, value 2. -/
theorem cell28_meet : iter 282 965115494297362 = iter 282 8686039448676257 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3698: [0, 4, 5, 6, 7, 10, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4260178 ≠ iter k 38341601 ∧
    iter k 68172562 ≠ iter k 613553057 ∧
    iter k 136324882 ≠ iter k 1226923937 ∧
    iter k 272703250 ≠ iter k 2454329249 ∧
    iter k 545312530 ≠ iter k 4907812769 ∧
    iter k 4362432274 ≠ iter k 39261890465 ∧
    iter k 8725360402 ≠ iter k 78528243617 ∧
    iter k 69803994898 ≠ iter k 628235954081 ∧
    iter k 558508568338 ≠ iter k 5026577115041 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3698
