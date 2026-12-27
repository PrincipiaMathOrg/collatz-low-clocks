set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1227.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1227, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1227 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1227.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1227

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










/-- Cell 0 at j = 1227: u = 0 + 1227*2 = 2454, B = 1413586, arrivals 73/149. -/
theorem cell0_arrivals :
    iter 73 1413586 = 1 ∧ iter 149 12722273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1413586 ↔ P 12722273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 1413586 = iter 148 12722273 := by
  decide +kernel
/-- Cell 1 at j = 1227: u = 1 + 1227*4 = 4909, B = 2827666, arrivals 74/185. -/
theorem cell1_arrivals :
    iter 74 2827666 = 1 ∧ iter 185 25448993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2827666 ↔ P 25448993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2827666 ≠ iter k 25448993 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1227: u = 7 + 1227*8 = 9823, B = 5658130, arrivals 132/113. -/
theorem cell2_arrivals :
    iter 132 5658130 = 1 ∧ iter 113 50923169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5658130 ↔ P 50923169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5658130 ≠ iter k 50923169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1227: u = 11 + 1227*16 = 19643, B = 11314450, arrivals 76/152. -/
theorem cell3_arrivals :
    iter 76 11314450 = 1 ∧ iter 152 101830049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11314450 ↔ P 101830049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 11314450 = iter 151 101830049 := by
  decide +kernel
/-- Cell 4 at j = 1227: u = 19 + 1227*32 = 39283, B = 22627090, arrivals 142/161. -/
theorem cell4_arrivals :
    iter 142 22627090 = 1 ∧ iter 161 203643809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22627090 ↔ P 203643809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22627090 ≠ iter k 203643809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1227: u = 3 + 1227*64 = 78531, B = 45233938, arrivals 78/78. -/
theorem cell5_arrivals :
    iter 78 45233938 = 1 ∧ iter 78 407105441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45233938 ↔ P 407105441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 59, value 200. -/
theorem cell5_meet : iter 59 45233938 = iter 59 407105441 := by
  decide +kernel
/-- Cell 6 at j = 1227: u = 99 + 1227*128 = 157155, B = 90521362, arrivals 82/82. -/
theorem cell6_arrivals :
    iter 82 90521362 = 1 ∧ iter 82 814692257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90521362 ↔ P 814692257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 3062000. -/
theorem cell6_meet : iter 35 90521362 = iter 35 814692257 := by
  decide +kernel
/-- Cell 7 at j = 1227: u = 35 + 1227*256 = 314147, B = 180948754, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 180948754 = 1 ∧ iter 126 1628538785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180948754 ↔ P 1628538785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 12896543. -/
theorem cell7_meet : iter 26 180948754 = iter 26 1628538785 := by
  decide +kernel
/-- Cell 8 at j = 1227: u = 419 + 1227*512 = 628643, B = 362098450, arrivals 222/184. -/
theorem cell8_arrivals :
    iter 222 362098450 = 1 ∧ iter 184 3258886049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362098450 ↔ P 3258886049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 221, value 2. -/
theorem cell8_meet : iter 221 362098450 = iter 221 3258886049 := by
  decide +kernel
/-- Cell 9 at j = 1227: u = 675 + 1227*1024 = 1257123, B = 724102930, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 724102930 = 1 ∧ iter 147 6516926369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724102930 ↔ P 6516926369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 120, value 209. -/
theorem cell9_meet : iter 120 724102930 = iter 120 6516926369 := by
  decide +kernel
/-- Cell 10 at j = 1227: u = 163 + 1227*2048 = 2513059, B = 1447522066, arrivals 159/132. -/
theorem cell10_arrivals :
    iter 159 1447522066 = 1 ∧ iter 132 13027698593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1447522066 ↔ P 13027698593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1447522066 ≠ iter k 13027698593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1227: u = 1187 + 1227*4096 = 5026979, B = 2895539986, arrivals 187/195. -/
theorem cell11_arrivals :
    iter 187 2895539986 = 1 ∧ iter 195 26059859873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2895539986 ↔ P 26059859873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 2895539986 = iter 194 26059859873 := by
  decide +kernel
/-- Cell 12 at j = 1227: u = 7331 + 1227*8192 = 10058915, B = 5793935122, arrivals 150/123. -/
theorem cell12_arrivals :
    iter 150 5793935122 = 1 ∧ iter 123 52145416097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5793935122 ↔ P 52145416097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5793935122 ≠ iter k 52145416097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1227: u = 3235 + 1227*16384 = 20106403, B = 11581288210, arrivals 254/170. -/
theorem cell13_arrivals :
    iter 254 11581288210 = 1 ∧ iter 170 104231593889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11581288210 ↔ P 104231593889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 253, value 2. -/
theorem cell13_meet : iter 253 11581288210 = iter 253 104231593889 := by
  decide +kernel
/-- Cell 14 at j = 1227: u = 11427 + 1227*32768 = 40217763, B = 23165431570, arrivals 163/198. -/
theorem cell14_arrivals :
    iter 163 23165431570 = 1 ∧ iter 198 208488884129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23165431570 ↔ P 208488884129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23165431570 ≠ iter k 208488884129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1227: u = 27811 + 1227*131072 = 160853155, B = 92651417362, arrivals 230/230. -/
theorem cell16_arrivals :
    iter 230 92651417362 = 1 ∧ iter 230 833862756257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92651417362 ↔ P 833862756257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 25794659. -/
theorem cell16_meet : iter 34 92651417362 = iter 34 833862756257 := by
  decide +kernel
/-- Cell 17 at j = 1227: u = 224419 + 1227*262144 = 321875107, B = 185400061714, arrivals 174/155. -/
theorem cell17_arrivals :
    iter 174 185400061714 = 1 ∧ iter 155 1668600555425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185400061714 ↔ P 1668600555425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 185400061714 ≠ iter k 1668600555425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1227: u = 93347 + 1227*524288 = 643394723, B = 370595360530, arrivals 202/259. -/
theorem cell18_arrivals :
    iter 202 370595360530 = 1 ∧ iter 259 3335358244769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370595360530 ↔ P 3335358244769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 370595360530 ≠ iter k 3335358244769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1227: u = 409824419 + 1227*452984832 = 556222213283, B = 320383994851090, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 320383994851090 = 1 ∧ iter 264 2883455953659809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320383994851090 ↔ P 2883455953659809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 214313670605. -/
theorem cell28_meet : iter 47 320383994851090 = iter 47 2883455953659809 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1227: [1, 2, 4, 10, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2827666 ≠ iter k 25448993 ∧
    iter k 5658130 ≠ iter k 50923169 ∧
    iter k 22627090 ≠ iter k 203643809 ∧
    iter k 1447522066 ≠ iter k 13027698593 ∧
    iter k 5793935122 ≠ iter k 52145416097 ∧
    iter k 23165431570 ≠ iter k 208488884129 ∧
    iter k 185400061714 ≠ iter k 1668600555425 ∧
    iter k 370595360530 ≠ iter k 3335358244769 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1227
