set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4051.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4051, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4051 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4051.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4051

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










/-- Cell 0 at j = 4051: u = 0 + 4051*2 = 8102, B = 4666834, arrivals 135/108. -/
theorem cell0_arrivals :
    iter 135 4666834 = 1 ∧ iter 108 42001505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4666834 ↔ P 42001505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4666834 ≠ iter k 42001505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4051: u = 1 + 4051*4 = 16205, B = 9334162, arrivals 90/109. -/
theorem cell1_arrivals :
    iter 90 9334162 = 1 ∧ iter 109 84007457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9334162 ↔ P 84007457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9334162 ≠ iter k 84007457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4051: u = 7 + 4051*8 = 32415, B = 18671122, arrivals 129/129. -/
theorem cell2_arrivals :
    iter 129 18671122 = 1 ∧ iter 129 168040097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18671122 ↔ P 168040097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 20. -/
theorem cell2_meet : iter 123 18671122 = iter 123 168040097 := by
  decide +kernel
/-- Cell 3 at j = 4051: u = 11 + 4051*16 = 64827, B = 37340434, arrivals 176/106. -/
theorem cell3_arrivals :
    iter 176 37340434 = 1 ∧ iter 106 336063905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37340434 ↔ P 336063905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 37340434 = iter 175 336063905 := by
  decide +kernel
/-- Cell 4 at j = 4051: u = 19 + 4051*32 = 129651, B = 74679058, arrivals 93/107. -/
theorem cell4_arrivals :
    iter 93 74679058 = 1 ∧ iter 107 672111521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74679058 ↔ P 672111521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 74679058 = iter 106 672111521 := by
  decide +kernel
/-- Cell 5 at j = 4051: u = 3 + 4051*64 = 259267, B = 149337874, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 149337874 = 1 ∧ iter 140 1344040865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149337874 ↔ P 1344040865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 94, value 146144. -/
theorem cell5_meet : iter 94 149337874 = iter 94 1344040865 := by
  decide +kernel
/-- Cell 6 at j = 4051: u = 99 + 4051*128 = 518627, B = 298729234, arrivals 125/109. -/
theorem cell6_arrivals :
    iter 125 298729234 = 1 ∧ iter 109 2688563105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298729234 ↔ P 2688563105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 298729234 = iter 124 2688563105 := by
  decide +kernel
/-- Cell 7 at j = 4051: u = 35 + 4051*256 = 1037091, B = 597364498, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 597364498 = 1 ∧ iter 142 5376280481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597364498 ↔ P 5376280481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 201838169. -/
theorem cell7_meet : iter 19 597364498 = iter 19 5376280481 := by
  decide +kernel
/-- Cell 8 at j = 4051: u = 419 + 4051*512 = 2074531, B = 1194929938, arrivals 97/181. -/
theorem cell8_arrivals :
    iter 97 1194929938 = 1 ∧ iter 181 10754369441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1194929938 ↔ P 10754369441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 1194929938 = iter 180 10754369441 := by
  decide +kernel
/-- Cell 9 at j = 4051: u = 675 + 4051*1024 = 4148899, B = 2389765906, arrivals 98/128. -/
theorem cell9_arrivals :
    iter 98 2389765906 = 1 ∧ iter 128 21507893153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2389765906 ↔ P 21507893153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 2389765906 = iter 127 21507893153 := by
  decide +kernel
/-- Cell 10 at j = 4051: u = 163 + 4051*2048 = 8296611, B = 4778848018, arrivals 91/129. -/
theorem cell10_arrivals :
    iter 91 4778848018 = 1 ∧ iter 129 43009632161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4778848018 ↔ P 43009632161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 128, value 2. -/
theorem cell10_meet : iter 128 4778848018 = iter 128 43009632161 := by
  decide +kernel
/-- Cell 11 at j = 4051: u = 1187 + 4051*4096 = 16594083, B = 9558191890, arrivals 114/119. -/
theorem cell11_arrivals :
    iter 114 9558191890 = 1 ∧ iter 119 86023727009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9558191890 ↔ P 86023727009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9558191890 ≠ iter k 86023727009 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4051: u = 7331 + 4051*8192 = 33193123, B = 19119238930, arrivals 185/288. -/
theorem cell12_arrivals :
    iter 185 19119238930 = 1 ∧ iter 288 172073150369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19119238930 ↔ P 172073150369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19119238930 ≠ iter k 172073150369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4051: u = 3235 + 4051*16384 = 66374819, B = 38231895826, arrivals 216/148. -/
theorem cell13_arrivals :
    iter 216 38231895826 = 1 ∧ iter 148 344087062433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38231895826 ↔ P 344087062433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 38231895826 = iter 215 344087062433 := by
  decide +kernel
/-- Cell 14 at j = 4051: u = 11427 + 4051*32768 = 132754595, B = 76466646802, arrivals 149/149. -/
theorem cell14_arrivals :
    iter 149 76466646802 = 1 ∧ iter 149 688199821217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76466646802 ↔ P 688199821217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 8525108. -/
theorem cell14_meet : iter 48 76466646802 = iter 48 688199821217 := by
  decide +kernel
/-- Cell 16 at j = 4051: u = 27811 + 4051*131072 = 531000483, B = 305856278290, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 305856278290 = 1 ∧ iter 181 2752706504609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305856278290 ↔ P 2752706504609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 1362432818. -/
theorem cell16_meet : iter 30 305856278290 = iter 30 2752706504609 := by
  decide +kernel
/-- Cell 17 at j = 4051: u = 224419 + 4051*262144 = 1062169763, B = 611809783570, arrivals 136/220. -/
theorem cell17_arrivals :
    iter 136 611809783570 = 1 ∧ iter 220 5506288052129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611809783570 ↔ P 5506288052129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 611809783570 = iter 219 5506288052129 := by
  decide +kernel
/-- Cell 18 at j = 4051: u = 93347 + 4051*524288 = 2123984035, B = 1223414804242, arrivals 164/153. -/
theorem cell18_arrivals :
    iter 164 1223414804242 = 1 ∧ iter 153 11010733238177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223414804242 ↔ P 11010733238177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1223414804242 ≠ iter k 11010733238177 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4051: u = 409824419 + 4051*452984832 = 1835451378851, B = 1057219994218258, arrivals 299/226. -/
theorem cell28_arrivals :
    iter 299 1057219994218258 = 1 ∧ iter 226 9514979947964321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057219994218258 ↔ P 9514979947964321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1057219994218258 ≠ iter k 9514979947964321 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 4051: [0, 1, 11, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4666834 ≠ iter k 42001505 ∧
    iter k 9334162 ≠ iter k 84007457 ∧
    iter k 9558191890 ≠ iter k 86023727009 ∧
    iter k 19119238930 ≠ iter k 172073150369 ∧
    iter k 1223414804242 ≠ iter k 11010733238177 ∧
    iter k 1057219994218258 ≠ iter k 9514979947964321 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4051
