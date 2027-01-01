set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4117.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4117, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4117 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4117.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4117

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










/-- Cell 0 at j = 4117: u = 0 + 4117*2 = 8234, B = 4742866, arrivals 70/168. -/
theorem cell0_arrivals :
    iter 70 4742866 = 1 ∧ iter 168 42685793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4742866 ↔ P 42685793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4742866 = iter 167 42685793 := by
  decide +kernel
/-- Cell 1 at j = 4117: u = 1 + 4117*4 = 16469, B = 9486226, arrivals 71/101. -/
theorem cell1_arrivals :
    iter 71 9486226 = 1 ∧ iter 101 85376033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9486226 ↔ P 85376033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 9486226 = iter 100 85376033 := by
  decide +kernel
/-- Cell 2 at j = 4117: u = 7 + 4117*8 = 32943, B = 18975250, arrivals 118/118. -/
theorem cell2_arrivals :
    iter 118 18975250 = 1 ∧ iter 118 170777249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18975250 ↔ P 170777249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 69, value 4826. -/
theorem cell2_meet : iter 69 18975250 = iter 69 170777249 := by
  decide +kernel
/-- Cell 3 at j = 4117: u = 11 + 4117*16 = 65883, B = 37948690, arrivals 119/76. -/
theorem cell3_arrivals :
    iter 119 37948690 = 1 ∧ iter 76 341538209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37948690 ↔ P 341538209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37948690 ≠ iter k 341538209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4117: u = 19 + 4117*32 = 131763, B = 75895570, arrivals 77/196. -/
theorem cell4_arrivals :
    iter 77 75895570 = 1 ∧ iter 196 683060129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75895570 ↔ P 683060129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75895570 ≠ iter k 683060129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4117: u = 3 + 4117*64 = 263491, B = 151770898, arrivals 143/89. -/
theorem cell5_arrivals :
    iter 143 151770898 = 1 ∧ iter 89 1365938081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151770898 ↔ P 1365938081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 151770898 = iter 142 1365938081 := by
  decide +kernel
/-- Cell 6 at j = 4117: u = 99 + 4117*128 = 527075, B = 303595282, arrivals 141/114. -/
theorem cell6_arrivals :
    iter 141 303595282 = 1 ∧ iter 114 2732357537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303595282 ↔ P 2732357537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 303595282 ≠ iter k 2732357537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4117: u = 35 + 4117*256 = 1053987, B = 607096594, arrivals 180/91. -/
theorem cell7_arrivals :
    iter 180 607096594 = 1 ∧ iter 91 5463869345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607096594 ↔ P 5463869345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 607096594 ≠ iter k 5463869345 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4117: u = 419 + 4117*512 = 2108323, B = 1214394130, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 1214394130 = 1 ∧ iter 124 10929547169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1214394130 ↔ P 10929547169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 51290102. -/
theorem cell8_meet : iter 22 1214394130 = iter 22 10929547169 := by
  decide +kernel
/-- Cell 9 at j = 4117: u = 675 + 4117*1024 = 4216483, B = 2428694290, arrivals 209/209. -/
theorem cell9_arrivals :
    iter 209 2428694290 = 1 ∧ iter 209 21858248609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2428694290 ↔ P 21858248609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 88, value 23186. -/
theorem cell9_meet : iter 88 2428694290 = iter 88 21858248609 := by
  decide +kernel
/-- Cell 10 at j = 4117: u = 163 + 4117*2048 = 8431779, B = 4856704786, arrivals 178/148. -/
theorem cell10_arrivals :
    iter 178 4856704786 = 1 ∧ iter 148 43710343073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4856704786 ↔ P 43710343073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4856704786 = iter 177 43710343073 := by
  decide +kernel
/-- Cell 11 at j = 4117: u = 1187 + 4117*4096 = 16864419, B = 9713905426, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 9713905426 = 1 ∧ iter 111 87425148833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9713905426 ↔ P 87425148833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 2567072. -/
theorem cell11_meet : iter 42 9713905426 = iter 42 87425148833 := by
  decide +kernel
/-- Cell 12 at j = 4117: u = 7331 + 4117*8192 = 33733795, B = 19430666002, arrivals 128/120. -/
theorem cell12_arrivals :
    iter 128 19430666002 = 1 ∧ iter 120 174875994017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19430666002 ↔ P 174875994017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 127, value 2. -/
theorem cell12_meet : iter 127 19430666002 = iter 127 174875994017 := by
  decide +kernel
/-- Cell 13 at j = 4117: u = 3235 + 4117*16384 = 67456163, B = 38854749970, arrivals 113/151. -/
theorem cell13_arrivals :
    iter 113 38854749970 = 1 ∧ iter 151 349692749729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38854749970 ↔ P 349692749729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 38854749970 = iter 150 349692749729 := by
  decide +kernel
/-- Cell 14 at j = 4117: u = 11427 + 4117*32768 = 134917283, B = 77712355090, arrivals 168/168. -/
theorem cell14_arrivals :
    iter 168 77712355090 = 1 ∧ iter 168 699411195809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77712355090 ↔ P 699411195809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 246442349. -/
theorem cell14_meet : iter 40 77712355090 = iter 40 699411195809 := by
  decide +kernel
/-- Cell 16 at j = 4117: u = 27811 + 4117*131072 = 539651235, B = 310839111442, arrivals 162/151. -/
theorem cell16_arrivals :
    iter 162 310839111442 = 1 ∧ iter 151 2797552002977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310839111442 ↔ P 2797552002977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 310839111442 ≠ iter k 2797552002977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4117: u = 224419 + 4117*262144 = 1079471267, B = 621775449874, arrivals 125/133. -/
theorem cell17_arrivals :
    iter 125 621775449874 = 1 ∧ iter 133 5595979048865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621775449874 ↔ P 5595979048865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 132, value 2. -/
theorem cell17_meet : iter 132 621775449874 = iter 132 5595979048865 := by
  decide +kernel
/-- Cell 18 at j = 4117: u = 93347 + 4117*524288 = 2158587043, B = 1243346136850, arrivals 229/359. -/
theorem cell18_arrivals :
    iter 229 1243346136850 = 1 ∧ iter 359 11190115231649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1243346136850 ↔ P 11190115231649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 358, value 2. -/
theorem cell18_meet : iter 358 1243346136850 = iter 358 11190115231649 := by
  decide +kernel
/-- Cell 28 at j = 4117: u = 409824419 + 4117*452984832 = 1865348377763, B = 1074440665591570, arrivals 223/288. -/
theorem cell28_arrivals :
    iter 223 1074440665591570 = 1 ∧ iter 288 9669965990324129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074440665591570 ↔ P 9669965990324129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1074440665591570 ≠ iter k 9669965990324129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 4117: [3, 4, 6, 7, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37948690 ≠ iter k 341538209 ∧
    iter k 75895570 ≠ iter k 683060129 ∧
    iter k 303595282 ≠ iter k 2732357537 ∧
    iter k 607096594 ≠ iter k 5463869345 ∧
    iter k 310839111442 ≠ iter k 2797552002977 ∧
    iter k 1074440665591570 ≠ iter k 9669965990324129 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4117
