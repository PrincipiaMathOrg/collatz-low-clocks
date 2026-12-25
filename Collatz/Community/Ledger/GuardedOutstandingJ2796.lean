set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2796.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2796, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2796 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2796.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2796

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










/-- Cell 0 at j = 2796: u = 0 + 2796*2 = 5592, B = 3221074, arrivals 79/155. -/
theorem cell0_arrivals :
    iter 79 3221074 = 1 ∧ iter 155 28989665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3221074 ↔ P 28989665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3221074 = iter 154 28989665 := by
  decide +kernel
/-- Cell 1 at j = 2796: u = 1 + 2796*4 = 11185, B = 6442642, arrivals 137/99. -/
theorem cell1_arrivals :
    iter 137 6442642 = 1 ∧ iter 99 57983777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6442642 ↔ P 57983777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 6442642 = iter 136 57983777 := by
  decide +kernel
/-- Cell 2 at j = 2796: u = 7 + 2796*8 = 22375, B = 12888082, arrivals 84/165. -/
theorem cell2_arrivals :
    iter 84 12888082 = 1 ∧ iter 165 115992737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12888082 ↔ P 115992737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12888082 ≠ iter k 115992737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2796: u = 11 + 2796*16 = 44747, B = 25774354, arrivals 69/158. -/
theorem cell3_arrivals :
    iter 69 25774354 = 1 ∧ iter 158 231969185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25774354 ↔ P 231969185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25774354 ≠ iter k 231969185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2796: u = 19 + 2796*32 = 89491, B = 51546898, arrivals 105/178. -/
theorem cell4_arrivals :
    iter 105 51546898 = 1 ∧ iter 178 463922081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51546898 ↔ P 463922081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51546898 ≠ iter k 463922081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2796: u = 3 + 2796*64 = 178947, B = 103073554, arrivals 160/106. -/
theorem cell5_arrivals :
    iter 160 103073554 = 1 ∧ iter 106 927661985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103073554 ↔ P 927661985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 103073554 = iter 159 927661985 := by
  decide +kernel
/-- Cell 6 at j = 2796: u = 99 + 2796*128 = 357987, B = 206200594, arrivals 107/107. -/
theorem cell6_arrivals :
    iter 107 206200594 = 1 ∧ iter 107 1855805345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206200594 ↔ P 1855805345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 26126732. -/
theorem cell6_meet : iter 22 206200594 = iter 22 1855805345 := by
  decide +kernel
/-- Cell 7 at j = 2796: u = 35 + 2796*256 = 715811, B = 412307218, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 412307218 = 1 ∧ iter 143 3710764961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412307218 ↔ P 3710764961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41277278. -/
theorem cell7_meet : iter 16 412307218 = iter 16 3710764961 := by
  decide +kernel
/-- Cell 8 at j = 2796: u = 419 + 2796*512 = 1431971, B = 824815378, arrivals 163/182. -/
theorem cell8_arrivals :
    iter 163 824815378 = 1 ∧ iter 182 7423338401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824815378 ↔ P 7423338401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 824815378 ≠ iter k 7423338401 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2796: u = 675 + 2796*1024 = 2863779, B = 1649536786, arrivals 107/110. -/
theorem cell9_arrivals :
    iter 107 1649536786 = 1 ∧ iter 110 14845831073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1649536786 ↔ P 14845831073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1649536786 ≠ iter k 14845831073 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2796: u = 163 + 2796*2048 = 5726371, B = 3298389778, arrivals 165/111. -/
theorem cell10_arrivals :
    iter 165 3298389778 = 1 ∧ iter 111 29685508001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3298389778 ↔ P 29685508001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3298389778 = iter 164 29685508001 := by
  decide +kernel
/-- Cell 11 at j = 2796: u = 1187 + 2796*4096 = 11453603, B = 6597275410, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 6597275410 = 1 ∧ iter 166 59375478689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6597275410 ↔ P 59375478689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 66, value 497036. -/
theorem cell11_meet : iter 66 6597275410 = iter 66 59375478689 := by
  decide +kernel
/-- Cell 12 at j = 2796: u = 7331 + 2796*8192 = 22912163, B = 13197405970, arrivals 175/113. -/
theorem cell12_arrivals :
    iter 175 13197405970 = 1 ∧ iter 113 118776653729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13197405970 ↔ P 118776653729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 13197405970 = iter 174 118776653729 := by
  decide +kernel
/-- Cell 13 at j = 2796: u = 3235 + 2796*16384 = 45812899, B = 26388229906, arrivals 149/176. -/
theorem cell13_arrivals :
    iter 149 26388229906 = 1 ∧ iter 176 237494069153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26388229906 ↔ P 237494069153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26388229906 ≠ iter k 237494069153 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2796: u = 11427 + 2796*32768 = 91630755, B = 52779314962, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 52779314962 = 1 ∧ iter 169 475013834657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52779314962 ↔ P 475013834657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 5585447. -/
theorem cell14_meet : iter 56 52779314962 = iter 56 475013834657 := by
  decide +kernel
/-- Cell 16 at j = 2796: u = 27811 + 2796*131072 = 366505123, B = 211106950930, arrivals 117/228. -/
theorem cell16_arrivals :
    iter 117 211106950930 = 1 ∧ iter 228 1899962558369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211106950930 ↔ P 1899962558369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 211106950930 ≠ iter k 1899962558369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2796: u = 224419 + 2796*262144 = 733179043, B = 422311128850, arrivals 153/191. -/
theorem cell17_arrivals :
    iter 153 422311128850 = 1 ∧ iter 191 3800800159649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422311128850 ↔ P 3800800159649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 422311128850 = iter 190 3800800159649 := by
  decide +kernel
/-- Cell 18 at j = 2796: u = 93347 + 2796*524288 = 1466002595, B = 844417494802, arrivals 230/219. -/
theorem cell18_arrivals :
    iter 230 844417494802 = 1 ∧ iter 219 7599757453217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844417494802 ↔ P 7599757453217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 844417494802 ≠ iter k 7599757453217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2796: u = 409824419 + 2796*452984832 = 1266955414691, B = 729766318862098, arrivals 300/262. -/
theorem cell28_arrivals :
    iter 300 729766318862098 = 1 ∧ iter 262 6567896869758881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729766318862098 ↔ P 6567896869758881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 299, value 2. -/
theorem cell28_meet : iter 299 729766318862098 = iter 299 6567896869758881 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2796: [2, 3, 4, 8, 9, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12888082 ≠ iter k 115992737 ∧
    iter k 25774354 ≠ iter k 231969185 ∧
    iter k 51546898 ≠ iter k 463922081 ∧
    iter k 824815378 ≠ iter k 7423338401 ∧
    iter k 1649536786 ≠ iter k 14845831073 ∧
    iter k 26388229906 ≠ iter k 237494069153 ∧
    iter k 211106950930 ≠ iter k 1899962558369 ∧
    iter k 844417494802 ≠ iter k 7599757453217 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2796
