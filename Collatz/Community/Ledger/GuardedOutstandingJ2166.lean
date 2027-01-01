set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2166.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2166, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2166 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2166.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2166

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










/-- Cell 0 at j = 2166: u = 0 + 2166*2 = 4332, B = 2495314, arrivals 107/107. -/
theorem cell0_arrivals :
    iter 107 2495314 = 1 ∧ iter 107 22457825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2495314 ↔ P 22457825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 20. -/
theorem cell0_meet : iter 101 2495314 = iter 101 22457825 := by
  decide +kernel
/-- Cell 1 at j = 2166: u = 1 + 2166*4 = 8665, B = 4991122, arrivals 135/135. -/
theorem cell1_arrivals :
    iter 135 4991122 = 1 ∧ iter 135 44920097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4991122 ↔ P 44920097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 2639. -/
theorem cell1_meet : iter 41 4991122 = iter 41 44920097 := by
  decide +kernel
/-- Cell 2 at j = 2166: u = 7 + 2166*8 = 17335, B = 9985042, arrivals 136/182. -/
theorem cell2_arrivals :
    iter 136 9985042 = 1 ∧ iter 182 89865377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9985042 ↔ P 89865377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 181, value 2. -/
theorem cell2_meet : iter 181 9985042 = iter 181 89865377 := by
  decide +kernel
/-- Cell 3 at j = 2166: u = 11 + 2166*16 = 34667, B = 19968274, arrivals 137/110. -/
theorem cell3_arrivals :
    iter 137 19968274 = 1 ∧ iter 110 179714465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19968274 ↔ P 179714465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19968274 ≠ iter k 179714465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2166: u = 19 + 2166*32 = 69331, B = 39934738, arrivals 138/95. -/
theorem cell4_arrivals :
    iter 138 39934738 = 1 ∧ iter 95 359412641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39934738 ↔ P 359412641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39934738 ≠ iter k 359412641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2166: u = 3 + 2166*64 = 138627, B = 79849234, arrivals 112/96. -/
theorem cell5_arrivals :
    iter 112 79849234 = 1 ∧ iter 96 718643105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79849234 ↔ P 718643105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 111, value 2. -/
theorem cell5_meet : iter 111 79849234 = iter 111 718643105 := by
  decide +kernel
/-- Cell 6 at j = 2166: u = 99 + 2166*128 = 277347, B = 159751954, arrivals 97/97. -/
theorem cell6_arrivals :
    iter 97 159751954 = 1 ∧ iter 97 1437767585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159751954 ↔ P 1437767585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 1519823. -/
theorem cell6_meet : iter 40 159751954 = iter 40 1437767585 := by
  decide +kernel
/-- Cell 7 at j = 2166: u = 35 + 2166*256 = 554531, B = 319409938, arrivals 114/141. -/
theorem cell7_arrivals :
    iter 114 319409938 = 1 ∧ iter 141 2874689441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319409938 ↔ P 2874689441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 319409938 ≠ iter k 2874689441 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2166: u = 419 + 2166*512 = 1109411, B = 639020818, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 639020818 = 1 ∧ iter 142 5751187361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639020818 ↔ P 5751187361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 2134883. -/
theorem cell8_meet : iter 32 639020818 = iter 32 5751187361 := by
  decide +kernel
/-- Cell 9 at j = 2166: u = 675 + 2166*1024 = 2218659, B = 1277947666, arrivals 170/216. -/
theorem cell9_arrivals :
    iter 170 1277947666 = 1 ∧ iter 216 11501528993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1277947666 ↔ P 11501528993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 215, value 2. -/
theorem cell9_meet : iter 215 1277947666 = iter 215 11501528993 := by
  decide +kernel
/-- Cell 10 at j = 2166: u = 163 + 2166*2048 = 4436131, B = 2555211538, arrivals 117/171. -/
theorem cell10_arrivals :
    iter 117 2555211538 = 1 ∧ iter 171 22996903841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2555211538 ↔ P 22996903841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2555211538 = iter 170 22996903841 := by
  decide +kernel
/-- Cell 11 at j = 2166: u = 1187 + 2166*4096 = 8873123, B = 5110918930, arrivals 153/218. -/
theorem cell11_arrivals :
    iter 153 5110918930 = 1 ∧ iter 218 45998270369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5110918930 ↔ P 45998270369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5110918930 ≠ iter k 45998270369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2166: u = 7331 + 2166*8192 = 17751203, B = 10224693010, arrivals 192/103. -/
theorem cell12_arrivals :
    iter 192 10224693010 = 1 ∧ iter 103 92022237089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10224693010 ↔ P 92022237089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10224693010 ≠ iter k 92022237089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2166: u = 3235 + 2166*16384 = 35490979, B = 20442803986, arrivals 166/174. -/
theorem cell13_arrivals :
    iter 166 20442803986 = 1 ∧ iter 174 183985235873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20442803986 ↔ P 183985235873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 173, value 2. -/
theorem cell13_meet : iter 173 20442803986 = iter 173 183985235873 := by
  decide +kernel
/-- Cell 14 at j = 2166: u = 11427 + 2166*32768 = 70986915, B = 40888463122, arrivals 105/156. -/
theorem cell14_arrivals :
    iter 105 40888463122 = 1 ∧ iter 156 367996168097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40888463122 ↔ P 367996168097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40888463122 ≠ iter k 367996168097 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2166: u = 27811 + 2166*131072 = 283929763, B = 163543543570, arrivals 107/142. -/
theorem cell16_arrivals :
    iter 107 163543543570 = 1 ∧ iter 142 1471891892129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163543543570 ↔ P 1471891892129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 163543543570 ≠ iter k 1471891892129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2166: u = 224419 + 2166*262144 = 568028323, B = 327184314130, arrivals 108/197. -/
theorem cell17_arrivals :
    iter 108 327184314130 = 1 ∧ iter 197 2944658827169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327184314130 ↔ P 2944658827169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 327184314130 ≠ iter k 2944658827169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2166: u = 93347 + 2166*524288 = 1135701155, B = 654163865362, arrivals 171/179. -/
theorem cell18_arrivals :
    iter 171 654163865362 = 1 ∧ iter 179 5887474788257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654163865362 ↔ P 5887474788257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 178, value 2. -/
theorem cell18_meet : iter 178 654163865362 = iter 178 5887474788257 := by
  decide +kernel
/-- Cell 28 at j = 2166: u = 409824419 + 2166*452984832 = 981574970531, B = 565387183025938, arrivals 198/149. -/
theorem cell28_arrivals :
    iter 198 565387183025938 = 1 ∧ iter 149 5088484647233441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565387183025938 ↔ P 5088484647233441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 565387183025938 ≠ iter k 5088484647233441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2166: [3, 4, 7, 11, 12, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19968274 ≠ iter k 179714465 ∧
    iter k 39934738 ≠ iter k 359412641 ∧
    iter k 319409938 ≠ iter k 2874689441 ∧
    iter k 5110918930 ≠ iter k 45998270369 ∧
    iter k 10224693010 ≠ iter k 92022237089 ∧
    iter k 40888463122 ≠ iter k 367996168097 ∧
    iter k 163543543570 ≠ iter k 1471891892129 ∧
    iter k 327184314130 ≠ iter k 2944658827169 ∧
    iter k 565387183025938 ≠ iter k 5088484647233441 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2166
