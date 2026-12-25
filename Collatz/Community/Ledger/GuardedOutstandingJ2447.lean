set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2447.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2447, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2447 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2447.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2447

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










/-- Cell 0 at j = 2447: u = 0 + 2447*2 = 4894, B = 2819026, arrivals 177/196. -/
theorem cell0_arrivals :
    iter 177 2819026 = 1 ∧ iter 196 25371233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2819026 ↔ P 25371233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2819026 ≠ iter k 25371233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2447: u = 1 + 2447*4 = 9789, B = 5638546, arrivals 75/102. -/
theorem cell1_arrivals :
    iter 75 5638546 = 1 ∧ iter 102 50746913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5638546 ↔ P 50746913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5638546 ≠ iter k 50746913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2447: u = 7 + 2447*8 = 19583, B = 11279890, arrivals 95/95. -/
theorem cell2_arrivals :
    iter 95 11279890 = 1 ∧ iter 95 101519009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11279890 ↔ P 101519009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 37, value 858503. -/
theorem cell2_meet : iter 37 11279890 = iter 37 101519009 := by
  decide +kernel
/-- Cell 3 at j = 2447: u = 11 + 2447*16 = 39163, B = 22557970, arrivals 123/77. -/
theorem cell3_arrivals :
    iter 123 22557970 = 1 ∧ iter 77 203021729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22557970 ↔ P 203021729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 22557970 = iter 122 203021729 := by
  decide +kernel
/-- Cell 4 at j = 2447: u = 19 + 2447*32 = 78323, B = 45114130, arrivals 143/135. -/
theorem cell4_arrivals :
    iter 143 45114130 = 1 ∧ iter 135 406027169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45114130 ↔ P 406027169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 45114130 = iter 142 406027169 := by
  decide +kernel
/-- Cell 5 at j = 2447: u = 3 + 2447*64 = 156611, B = 90208018, arrivals 182/182. -/
theorem cell5_arrivals :
    iter 182 90208018 = 1 ∧ iter 182 811872161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90208018 ↔ P 811872161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 58, value 579944. -/
theorem cell5_meet : iter 58 90208018 = iter 58 811872161 := by
  decide +kernel
/-- Cell 6 at j = 2447: u = 99 + 2447*128 = 313315, B = 180469522, arrivals 99/80. -/
theorem cell6_arrivals :
    iter 99 180469522 = 1 ∧ iter 80 1624225697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180469522 ↔ P 1624225697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 180469522 ≠ iter k 1624225697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2447: u = 35 + 2447*256 = 626467, B = 360845074, arrivals 222/222. -/
theorem cell7_arrivals :
    iter 222 360845074 = 1 ∧ iter 222 3247605665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360845074 ↔ P 3247605665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 81281819. -/
theorem cell7_meet : iter 18 360845074 = iter 18 3247605665 := by
  decide +kernel
/-- Cell 8 at j = 2447: u = 419 + 2447*512 = 1253283, B = 721891090, arrivals 185/177. -/
theorem cell8_arrivals :
    iter 185 721891090 = 1 ∧ iter 177 6497019809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721891090 ↔ P 6497019809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 721891090 = iter 184 6497019809 := by
  decide +kernel
/-- Cell 9 at j = 2447: u = 675 + 2447*1024 = 2506403, B = 1443688210, arrivals 110/113. -/
theorem cell9_arrivals :
    iter 110 1443688210 = 1 ∧ iter 113 12993193889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1443688210 ↔ P 12993193889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1443688210 ≠ iter k 12993193889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2447: u = 163 + 2447*2048 = 5011619, B = 2886692626, arrivals 206/225. -/
theorem cell10_arrivals :
    iter 206 2886692626 = 1 ∧ iter 225 25980233633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2886692626 ↔ P 25980233633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2886692626 ≠ iter k 25980233633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2447: u = 1187 + 2447*4096 = 10024099, B = 5773881106, arrivals 188/291. -/
theorem cell11_arrivals :
    iter 188 5773881106 = 1 ∧ iter 291 51964929953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5773881106 ↔ P 51964929953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5773881106 ≠ iter k 51964929953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2447: u = 7331 + 2447*8192 = 20053155, B = 11550617362, arrivals 151/105. -/
theorem cell12_arrivals :
    iter 151 11550617362 = 1 ∧ iter 105 103955556257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11550617362 ↔ P 103955556257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 11550617362 = iter 150 103955556257 := by
  decide +kernel
/-- Cell 13 at j = 2447: u = 3235 + 2447*16384 = 40094883, B = 23094652690, arrivals 117/198. -/
theorem cell13_arrivals :
    iter 117 23094652690 = 1 ∧ iter 198 207851874209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23094652690 ↔ P 207851874209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23094652690 ≠ iter k 207851874209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2447: u = 11427 + 2447*32768 = 80194723, B = 46192160530, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 46192160530 = 1 ∧ iter 164 415729444769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46192160530 ↔ P 415729444769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 96, value 5168. -/
theorem cell14_meet : iter 96 46192160530 = iter 96 415729444769 := by
  decide +kernel
/-- Cell 16 at j = 2447: u = 27811 + 2447*131072 = 320760995, B = 184758333202, arrivals 174/128. -/
theorem cell16_arrivals :
    iter 174 184758333202 = 1 ∧ iter 128 1662824998817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184758333202 ↔ P 1662824998817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 184758333202 = iter 173 1662824998817 := by
  decide +kernel
/-- Cell 17 at j = 2447: u = 224419 + 2447*262144 = 641690787, B = 369613893394, arrivals 175/175. -/
theorem cell17_arrivals :
    iter 175 369613893394 = 1 ∧ iter 175 3326525040545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369613893394 ↔ P 3326525040545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 50, value 278150519. -/
theorem cell17_meet : iter 50 369613893394 = iter 50 3326525040545 := by
  decide +kernel
/-- Cell 18 at j = 2447: u = 93347 + 2447*524288 = 1283026083, B = 739023023890, arrivals 195/287. -/
theorem cell18_arrivals :
    iter 195 739023023890 = 1 ∧ iter 287 6651207215009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739023023890 ↔ P 6651207215009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 286, value 2. -/
theorem cell18_meet : iter 286 739023023890 = iter 286 6651207215009 := by
  decide +kernel
/-- Cell 28 at j = 2447: u = 409824419 + 2447*452984832 = 1108863708323, B = 638705495994130, arrivals 181/181. -/
theorem cell28_arrivals :
    iter 181 638705495994130 = 1 ∧ iter 181 5748349463947169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638705495994130 ↔ P 5748349463947169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 83, value 21678287222. -/
theorem cell28_meet : iter 83 638705495994130 = iter 83 5748349463947169 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2447: [0, 1, 6, 9, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2819026 ≠ iter k 25371233 ∧
    iter k 5638546 ≠ iter k 50746913 ∧
    iter k 180469522 ≠ iter k 1624225697 ∧
    iter k 1443688210 ≠ iter k 12993193889 ∧
    iter k 2886692626 ≠ iter k 25980233633 ∧
    iter k 5773881106 ≠ iter k 51964929953 ∧
    iter k 23094652690 ≠ iter k 207851874209 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2447
