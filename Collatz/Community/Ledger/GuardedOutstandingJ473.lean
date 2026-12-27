set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 473.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 473, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 473 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 473.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ473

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










/-- Cell 0 at j = 473: u = 0 + 473*2 = 946, B = 544978, arrivals 108/97. -/
theorem cell0_arrivals :
    iter 108 544978 = 1 ∧ iter 97 4904801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544978 ↔ P 4904801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 544978 ≠ iter k 4904801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 473: u = 1 + 473*4 = 1893, B = 1090450, arrivals 109/136. -/
theorem cell1_arrivals :
    iter 109 1090450 = 1 ∧ iter 136 9814049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090450 ↔ P 9814049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1090450 ≠ iter k 9814049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 473: u = 7 + 473*8 = 3791, B = 2183698, arrivals 129/137. -/
theorem cell2_arrivals :
    iter 129 2183698 = 1 ∧ iter 137 19653281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2183698 ↔ P 19653281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 2183698 = iter 136 19653281 := by
  decide +kernel
/-- Cell 3 at j = 473: u = 11 + 473*16 = 7579, B = 4365586, arrivals 195/73. -/
theorem cell3_arrivals :
    iter 195 4365586 = 1 ∧ iter 73 39290273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4365586 ↔ P 39290273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 4365586 = iter 194 39290273 := by
  decide +kernel
/-- Cell 4 at j = 473: u = 19 + 473*32 = 15155, B = 8729362, arrivals 177/261. -/
theorem cell4_arrivals :
    iter 177 8729362 = 1 ∧ iter 261 78564257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8729362 ↔ P 78564257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 260, value 2. -/
theorem cell4_meet : iter 260 8729362 = iter 260 78564257 := by
  decide +kernel
/-- Cell 5 at j = 473: u = 3 + 473*64 = 30275, B = 17438482, arrivals 159/113. -/
theorem cell5_arrivals :
    iter 159 17438482 = 1 ∧ iter 113 156946337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17438482 ↔ P 156946337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 17438482 = iter 158 156946337 := by
  decide +kernel
/-- Cell 6 at j = 473: u = 99 + 473*128 = 60643, B = 34930450, arrivals 84/122. -/
theorem cell6_arrivals :
    iter 84 34930450 = 1 ∧ iter 122 314374049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34930450 ↔ P 314374049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 121, value 2. -/
theorem cell6_meet : iter 121 34930450 = iter 121 314374049 := by
  decide +kernel
/-- Cell 7 at j = 473: u = 35 + 473*256 = 121123, B = 69766930, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 69766930 = 1 ∧ iter 104 627902369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69766930 ↔ P 627902369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 10476857. -/
theorem cell7_meet : iter 17 69766930 = iter 17 627902369 := by
  decide +kernel
/-- Cell 8 at j = 473: u = 419 + 473*512 = 242595, B = 139734802, arrivals 86/86. -/
theorem cell8_arrivals :
    iter 86 139734802 = 1 ∧ iter 86 1257613217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139734802 ↔ P 1257613217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 59, value 5546. -/
theorem cell8_meet : iter 59 139734802 = iter 59 1257613217 := by
  decide +kernel
/-- Cell 9 at j = 473: u = 675 + 473*1024 = 485027, B = 279375634, arrivals 144/98. -/
theorem cell9_arrivals :
    iter 144 279375634 = 1 ∧ iter 98 2514380705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279375634 ↔ P 2514380705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 143, value 2. -/
theorem cell9_meet : iter 143 279375634 = iter 143 2514380705 := by
  decide +kernel
/-- Cell 10 at j = 473: u = 163 + 473*2048 = 968867, B = 558067474, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 558067474 = 1 ∧ iter 145 5022607265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558067474 ↔ P 5022607265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 83, value 56825. -/
theorem cell10_meet : iter 83 558067474 = iter 83 5022607265 := by
  decide +kernel
/-- Cell 11 at j = 473: u = 1187 + 473*4096 = 1938595, B = 1116630802, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 1116630802 = 1 ∧ iter 184 10049677217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116630802 ↔ P 10049677217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 89532317. -/
theorem cell11_meet : iter 29 1116630802 = iter 29 10049677217 := by
  decide +kernel
/-- Cell 12 at j = 473: u = 7331 + 473*8192 = 3882147, B = 2236116754, arrivals 185/101. -/
theorem cell12_arrivals :
    iter 185 2236116754 = 1 ∧ iter 101 20125050785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2236116754 ↔ P 20125050785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 2236116754 = iter 184 20125050785 := by
  decide +kernel
/-- Cell 13 at j = 473: u = 3235 + 473*16384 = 7752867, B = 4465651474, arrivals 110/213. -/
theorem cell13_arrivals :
    iter 110 4465651474 = 1 ∧ iter 213 40190863265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4465651474 ↔ P 40190863265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4465651474 ≠ iter k 40190863265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 473: u = 11427 + 473*32768 = 15510691, B = 8934158098, arrivals 160/130. -/
theorem cell14_arrivals :
    iter 160 8934158098 = 1 ∧ iter 130 80407422881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8934158098 ↔ P 80407422881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 8934158098 = iter 159 80407422881 := by
  decide +kernel
/-- Cell 16 at j = 473: u = 27811 + 473*131072 = 62024867, B = 35726323474, arrivals 235/235. -/
theorem cell16_arrivals :
    iter 235 35726323474 = 1 ∧ iter 235 321536911265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35726323474 ↔ P 321536911265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 2987291. -/
theorem cell16_meet : iter 50 35726323474 = iter 50 321536911265 := by
  decide +kernel
/-- Cell 17 at j = 473: u = 224419 + 473*262144 = 124218531, B = 71549873938, arrivals 198/190. -/
theorem cell17_arrivals :
    iter 198 71549873938 = 1 ∧ iter 190 643948865441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71549873938 ↔ P 643948865441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 71549873938 = iter 197 643948865441 := by
  decide +kernel
/-- Cell 18 at j = 473: u = 93347 + 473*524288 = 248081571, B = 142894984978, arrivals 191/191. -/
theorem cell18_arrivals :
    iter 191 142894984978 = 1 ∧ iter 191 1286054864801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142894984978 ↔ P 1286054864801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 1680230. -/
theorem cell18_meet : iter 56 142894984978 = iter 56 1286054864801 := by
  decide +kernel
/-- Cell 28 at j = 473: u = 409824419 + 473*452984832 = 214671649955, B = 123650870374162, arrivals 134/134. -/
theorem cell28_arrivals :
    iter 134 123650870374162 = 1 ∧ iter 134 1112857833367457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123650870374162 ↔ P 1112857833367457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 25818806018. -/
theorem cell28_meet : iter 36 123650870374162 = iter 36 1112857833367457 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 473: [0, 1, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 544978 ≠ iter k 4904801 ∧
    iter k 1090450 ≠ iter k 9814049 ∧
    iter k 4465651474 ≠ iter k 40190863265 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ473
