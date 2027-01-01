set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3340.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3340, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3340 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3340.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3340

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










/-- Cell 0 at j = 3340: u = 0 + 3340*2 = 6680, B = 3847762, arrivals 103/122. -/
theorem cell0_arrivals :
    iter 103 3847762 = 1 ∧ iter 122 34629857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3847762 ↔ P 34629857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3847762 ≠ iter k 34629857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3340: u = 1 + 3340*4 = 13361, B = 7696018, arrivals 123/88. -/
theorem cell1_arrivals :
    iter 123 7696018 = 1 ∧ iter 88 69264161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7696018 ↔ P 69264161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7696018 ≠ iter k 69264161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3340: u = 7 + 3340*8 = 26727, B = 15394834, arrivals 143/86. -/
theorem cell2_arrivals :
    iter 143 15394834 = 1 ∧ iter 86 138553505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15394834 ↔ P 138553505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15394834 ≠ iter k 138553505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3340: u = 11 + 3340*16 = 53451, B = 30787858, arrivals 155/125. -/
theorem cell3_arrivals :
    iter 155 30787858 = 1 ∧ iter 125 277090721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30787858 ↔ P 277090721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 30787858 = iter 154 277090721 := by
  decide +kernel
/-- Cell 4 at j = 3340: u = 19 + 3340*32 = 106899, B = 61573906, arrivals 126/156. -/
theorem cell4_arrivals :
    iter 126 61573906 = 1 ∧ iter 156 554165153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61573906 ↔ P 554165153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 61573906 = iter 155 554165153 := by
  decide +kernel
/-- Cell 5 at j = 3340: u = 3 + 3340*64 = 213763, B = 123127570, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 123127570 = 1 ∧ iter 141 1108148129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123127570 ↔ P 1108148129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 173540. -/
theorem cell5_meet : iter 38 123127570 = iter 38 1108148129 := by
  decide +kernel
/-- Cell 6 at j = 3340: u = 99 + 3340*128 = 427619, B = 246308626, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 246308626 = 1 ∧ iter 90 2216777633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246308626 ↔ P 2216777633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 13870505. -/
theorem cell6_meet : iter 20 246308626 = iter 20 2216777633 := by
  decide +kernel
/-- Cell 7 at j = 3340: u = 35 + 3340*256 = 855075, B = 492523282, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 492523282 = 1 ∧ iter 91 4432709537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492523282 ↔ P 4432709537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49307942. -/
theorem cell7_meet : iter 16 492523282 = iter 16 4432709537 := by
  decide +kernel
/-- Cell 8 at j = 3340: u = 419 + 3340*512 = 1710499, B = 985247506, arrivals 160/92. -/
theorem cell8_arrivals :
    iter 160 985247506 = 1 ∧ iter 92 8867227553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985247506 ↔ P 8867227553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 985247506 = iter 159 8867227553 := by
  decide +kernel
/-- Cell 9 at j = 3340: u = 675 + 3340*1024 = 3420835, B = 1970401042, arrivals 131/93. -/
theorem cell9_arrivals :
    iter 131 1970401042 = 1 ∧ iter 93 17733609377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1970401042 ↔ P 17733609377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 1970401042 = iter 130 17733609377 := by
  decide +kernel
/-- Cell 10 at j = 3340: u = 163 + 3340*2048 = 6840483, B = 3940118290, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 3940118290 = 1 ∧ iter 113 35461064609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3940118290 ↔ P 35461064609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 97, value 74. -/
theorem cell10_meet : iter 97 3940118290 = iter 97 35461064609 := by
  decide +kernel
/-- Cell 11 at j = 3340: u = 1187 + 3340*4096 = 13681827, B = 7880732434, arrivals 133/147. -/
theorem cell11_arrivals :
    iter 133 7880732434 = 1 ∧ iter 147 70926591905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7880732434 ↔ P 70926591905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 2. -/
theorem cell11_meet : iter 146 7880732434 = iter 146 70926591905 := by
  decide +kernel
/-- Cell 12 at j = 3340: u = 7331 + 3340*8192 = 27368611, B = 15764320018, arrivals 115/248. -/
theorem cell12_arrivals :
    iter 115 15764320018 = 1 ∧ iter 248 141878880161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15764320018 ↔ P 141878880161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15764320018 ≠ iter k 141878880161 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3340: u = 3235 + 3340*16384 = 54725795, B = 31522058002, arrivals 135/149. -/
theorem cell13_arrivals :
    iter 135 31522058002 = 1 ∧ iter 149 283698522017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31522058002 ↔ P 283698522017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 31522058002 = iter 148 283698522017 := by
  decide +kernel
/-- Cell 14 at j = 3340: u = 11427 + 3340*32768 = 109456547, B = 63046971154, arrivals 212/258. -/
theorem cell14_arrivals :
    iter 212 63046971154 = 1 ∧ iter 258 567422740385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63046971154 ↔ P 567422740385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 257, value 2. -/
theorem cell14_meet : iter 257 63046971154 = iter 257 567422740385 := by
  decide +kernel
/-- Cell 16 at j = 3340: u = 27811 + 3340*131072 = 437808291, B = 252177575698, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 252177575698 = 1 ∧ iter 119 2269598181281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252177575698 ↔ P 2269598181281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 103, value 74. -/
theorem cell16_meet : iter 103 252177575698 = iter 103 2269598181281 := by
  decide +kernel
/-- Cell 17 at j = 3340: u = 224419 + 3340*262144 = 875785379, B = 504452378386, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 504452378386 = 1 ∧ iter 139 4540071405473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504452378386 ↔ P 4540071405473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 94, value 75242. -/
theorem cell17_meet : iter 94 504452378386 = iter 94 4540071405473 := by
  decide +kernel
/-- Cell 18 at j = 3340: u = 93347 + 3340*524288 = 1751215267, B = 1008699993874, arrivals 154/154. -/
theorem cell18_arrivals :
    iter 154 1008699993874 = 1 ∧ iter 154 9078299944865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008699993874 ↔ P 9078299944865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 74971910. -/
theorem cell18_meet : iter 47 1008699993874 = iter 47 9078299944865 := by
  decide +kernel
/-- Cell 28 at j = 3340: u = 409824419 + 3340*452984832 = 1513379163299, B = 871706398060306, arrivals 248/256. -/
theorem cell28_arrivals :
    iter 248 871706398060306 = 1 ∧ iter 256 7845357582542753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871706398060306 ↔ P 7845357582542753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 255, value 2. -/
theorem cell28_meet : iter 255 871706398060306 = iter 255 7845357582542753 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3340: [0, 1, 2, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3847762 ≠ iter k 34629857 ∧
    iter k 7696018 ≠ iter k 69264161 ∧
    iter k 15394834 ≠ iter k 138553505 ∧
    iter k 15764320018 ≠ iter k 141878880161 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3340
