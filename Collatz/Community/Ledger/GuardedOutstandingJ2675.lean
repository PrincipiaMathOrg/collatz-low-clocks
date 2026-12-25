set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2675.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2675, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2675 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2675.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2675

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










/-- Cell 0 at j = 2675: u = 0 + 2675*2 = 5350, B = 3081682, arrivals 109/90. -/
theorem cell0_arrivals :
    iter 109 3081682 = 1 ∧ iter 90 27735137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3081682 ↔ P 27735137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3081682 ≠ iter k 27735137 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2675: u = 1 + 2675*4 = 10701, B = 6163858, arrivals 110/156. -/
theorem cell1_arrivals :
    iter 110 6163858 = 1 ∧ iter 156 55474721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6163858 ↔ P 55474721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6163858 = iter 155 55474721 := by
  decide +kernel
/-- Cell 2 at j = 2675: u = 7 + 2675*8 = 21407, B = 12330514, arrivals 141/149. -/
theorem cell2_arrivals :
    iter 141 12330514 = 1 ∧ iter 149 110974625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12330514 ↔ P 110974625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 12330514 = iter 148 110974625 := by
  decide +kernel
/-- Cell 3 at j = 2675: u = 11 + 2675*16 = 42811, B = 24659218, arrivals 131/126. -/
theorem cell3_arrivals :
    iter 131 24659218 = 1 ∧ iter 126 221932961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24659218 ↔ P 221932961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24659218 ≠ iter k 221932961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2675: u = 19 + 2675*32 = 85619, B = 49316626, arrivals 151/235. -/
theorem cell4_arrivals :
    iter 151 49316626 = 1 ∧ iter 235 443849633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49316626 ↔ P 443849633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 234, value 2. -/
theorem cell4_meet : iter 234 49316626 = iter 234 443849633 := by
  decide +kernel
/-- Cell 5 at j = 2675: u = 3 + 2675*64 = 171203, B = 98613010, arrivals 236/128. -/
theorem cell5_arrivals :
    iter 236 98613010 = 1 ∧ iter 128 887517089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98613010 ↔ P 887517089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 235, value 2. -/
theorem cell5_meet : iter 235 98613010 = iter 235 887517089 := by
  decide +kernel
/-- Cell 6 at j = 2675: u = 99 + 2675*128 = 342499, B = 197279506, arrivals 145/115. -/
theorem cell6_arrivals :
    iter 145 197279506 = 1 ∧ iter 115 1775515553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197279506 ↔ P 1775515553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 197279506 = iter 144 1775515553 := by
  decide +kernel
/-- Cell 7 at j = 2675: u = 35 + 2675*256 = 684835, B = 394465042, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 394465042 = 1 ∧ iter 116 3550185377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394465042 ↔ P 3550185377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 133282280. -/
theorem cell7_meet : iter 19 394465042 = iter 19 3550185377 := by
  decide +kernel
/-- Cell 8 at j = 2675: u = 419 + 2675*512 = 1370019, B = 789131026, arrivals 147/304. -/
theorem cell8_arrivals :
    iter 147 789131026 = 1 ∧ iter 304 7102179233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 789131026 ↔ P 7102179233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 789131026 ≠ iter k 7102179233 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2675: u = 675 + 2675*1024 = 2739875, B = 1578168082, arrivals 137/164. -/
theorem cell9_arrivals :
    iter 137 1578168082 = 1 ∧ iter 164 14203512737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1578168082 ↔ P 14203512737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1578168082 ≠ iter k 14203512737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2675: u = 163 + 2675*2048 = 5478563, B = 3155652370, arrivals 119/133. -/
theorem cell10_arrivals :
    iter 119 3155652370 = 1 ∧ iter 133 28400871329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3155652370 ↔ P 28400871329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 3155652370 = iter 132 28400871329 := by
  decide +kernel
/-- Cell 11 at j = 2675: u = 1187 + 2675*4096 = 10957987, B = 6311800594, arrivals 242/150. -/
theorem cell11_arrivals :
    iter 242 6311800594 = 1 ∧ iter 150 56806205345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6311800594 ↔ P 56806205345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 241, value 2. -/
theorem cell11_meet : iter 241 6311800594 = iter 241 56806205345 := by
  decide +kernel
/-- Cell 12 at j = 2675: u = 7331 + 2675*8192 = 21920931, B = 12626456338, arrivals 224/151. -/
theorem cell12_arrivals :
    iter 224 12626456338 = 1 ∧ iter 151 113638107041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12626456338 ↔ P 113638107041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12626456338 ≠ iter k 113638107041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2675: u = 3235 + 2675*16384 = 43830435, B = 25246330642, arrivals 136/160. -/
theorem cell13_arrivals :
    iter 136 25246330642 = 1 ∧ iter 160 227216975777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25246330642 ↔ P 227216975777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 25246330642 = iter 159 227216975777 := by
  decide +kernel
/-- Cell 14 at j = 2675: u = 11427 + 2675*32768 = 87665827, B = 50495516434, arrivals 169/253. -/
theorem cell14_arrivals :
    iter 169 50495516434 = 1 ∧ iter 253 454459647905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50495516434 ↔ P 454459647905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 252, value 2. -/
theorem cell14_meet : iter 252 50495516434 = iter 252 454459647905 := by
  decide +kernel
/-- Cell 16 at j = 2675: u = 27811 + 2675*131072 = 350645411, B = 201971756818, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 201971756818 = 1 ∧ iter 155 1817745811361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201971756818 ↔ P 1817745811361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 1349520851. -/
theorem cell16_meet : iter 31 201971756818 = iter 31 1817745811361 := by
  decide +kernel
/-- Cell 17 at j = 2675: u = 224419 + 2675*262144 = 701459619, B = 404040740626, arrivals 156/156. -/
theorem cell17_arrivals :
    iter 156 404040740626 = 1 ∧ iter 156 3636366665633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404040740626 ↔ P 3636366665633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 59, value 16034321. -/
theorem cell17_meet : iter 59 404040740626 = iter 59 3636366665633 := by
  decide +kernel
/-- Cell 18 at j = 2675: u = 93347 + 2675*524288 = 1402563747, B = 807876718354, arrivals 230/238. -/
theorem cell18_arrivals :
    iter 230 807876718354 = 1 ∧ iter 238 7270890465185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807876718354 ↔ P 7270890465185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 237, value 2. -/
theorem cell18_meet : iter 237 807876718354 = iter 237 7270890465185 := by
  decide +kernel
/-- Cell 28 at j = 2675: u = 409824419 + 2675*452984832 = 1212144250019, B = 698195088011026, arrivals 162/235. -/
theorem cell28_arrivals :
    iter 162 698195088011026 = 1 ∧ iter 235 6283755792099233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698195088011026 ↔ P 6283755792099233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 698195088011026 ≠ iter k 6283755792099233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2675: [0, 3, 8, 9, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3081682 ≠ iter k 27735137 ∧
    iter k 24659218 ≠ iter k 221932961 ∧
    iter k 789131026 ≠ iter k 7102179233 ∧
    iter k 1578168082 ≠ iter k 14203512737 ∧
    iter k 12626456338 ≠ iter k 113638107041 ∧
    iter k 698195088011026 ≠ iter k 6283755792099233 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2675
