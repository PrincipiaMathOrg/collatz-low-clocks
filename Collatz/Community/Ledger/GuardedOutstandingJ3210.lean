set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3210.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3210, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3210 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3210.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3210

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










/-- Cell 0 at j = 3210: u = 0 + 3210*2 = 6420, B = 3698002, arrivals 95/98. -/
theorem cell0_arrivals :
    iter 95 3698002 = 1 ∧ iter 98 33282017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3698002 ↔ P 33282017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3698002 ≠ iter k 33282017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3210: u = 1 + 3210*4 = 12841, B = 7396498, arrivals 69/126. -/
theorem cell1_arrivals :
    iter 69 7396498 = 1 ∧ iter 126 66568481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7396498 ↔ P 66568481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7396498 ≠ iter k 66568481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3210: u = 7 + 3210*8 = 25687, B = 14795794, arrivals 111/181. -/
theorem cell2_arrivals :
    iter 111 14795794 = 1 ∧ iter 181 133162145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14795794 ↔ P 133162145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 14795794 = iter 180 133162145 := by
  decide +kernel
/-- Cell 3 at j = 3210: u = 11 + 3210*16 = 51371, B = 29589778, arrivals 201/112. -/
theorem cell3_arrivals :
    iter 201 29589778 = 1 ∧ iter 112 266308001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29589778 ↔ P 266308001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29589778 ≠ iter k 266308001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3210: u = 19 + 3210*32 = 102739, B = 59177746, arrivals 129/102. -/
theorem cell4_arrivals :
    iter 129 59177746 = 1 ∧ iter 102 532599713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59177746 ↔ P 532599713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59177746 ≠ iter k 532599713 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3210: u = 3 + 3210*64 = 205443, B = 118335250, arrivals 103/203. -/
theorem cell5_arrivals :
    iter 103 118335250 = 1 ∧ iter 203 1065017249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118335250 ↔ P 1065017249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 202, value 2. -/
theorem cell5_meet : iter 202 118335250 = iter 202 1065017249 := by
  decide +kernel
/-- Cell 6 at j = 3210: u = 99 + 3210*128 = 410979, B = 236723986, arrivals 104/169. -/
theorem cell6_arrivals :
    iter 104 236723986 = 1 ∧ iter 169 2130515873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236723986 ↔ P 2130515873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 236723986 ≠ iter k 2130515873 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3210: u = 35 + 3210*256 = 821795, B = 473354002, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 473354002 = 1 ∧ iter 132 4260186017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473354002 ↔ P 4260186017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 9996086. -/
theorem cell7_meet : iter 23 473354002 = iter 23 4260186017 := by
  decide +kernel
/-- Cell 8 at j = 3210: u = 419 + 3210*512 = 1643939, B = 946908946, arrivals 244/106. -/
theorem cell8_arrivals :
    iter 244 946908946 = 1 ∧ iter 106 8522180513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946908946 ↔ P 8522180513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 243, value 2. -/
theorem cell8_meet : iter 243 946908946 = iter 243 8522180513 := by
  decide +kernel
/-- Cell 9 at j = 3210: u = 675 + 3210*1024 = 3287715, B = 1893723922, arrivals 104/226. -/
theorem cell9_arrivals :
    iter 104 1893723922 = 1 ∧ iter 226 17043515297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1893723922 ↔ P 17043515297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 225, value 2. -/
theorem cell9_meet : iter 225 1893723922 = iter 225 17043515297 := by
  decide +kernel
/-- Cell 10 at j = 3210: u = 163 + 3210*2048 = 6574243, B = 3786764050, arrivals 105/151. -/
theorem cell10_arrivals :
    iter 105 3786764050 = 1 ∧ iter 151 34080876449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3786764050 ↔ P 34080876449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3786764050 = iter 150 34080876449 := by
  decide +kernel
/-- Cell 11 at j = 3210: u = 1187 + 3210*4096 = 13149347, B = 7574023954, arrivals 236/152. -/
theorem cell11_arrivals :
    iter 236 7574023954 = 1 ∧ iter 152 68166215585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7574023954 ↔ P 68166215585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 235, value 2. -/
theorem cell11_meet : iter 235 7574023954 = iter 235 68166215585 := by
  decide +kernel
/-- Cell 12 at j = 3210: u = 7331 + 3210*8192 = 26303651, B = 15150903058, arrivals 210/110. -/
theorem cell12_arrivals :
    iter 210 15150903058 = 1 ∧ iter 110 136358127521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15150903058 ↔ P 136358127521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 15150903058 = iter 209 136358127521 := by
  decide +kernel
/-- Cell 13 at j = 3210: u = 3235 + 3210*16384 = 52595875, B = 30295224082, arrivals 176/111. -/
theorem cell13_arrivals :
    iter 176 30295224082 = 1 ∧ iter 111 272657016737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30295224082 ↔ P 272657016737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30295224082 ≠ iter k 272657016737 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3210: u = 11427 + 3210*32768 = 105196707, B = 60593303314, arrivals 109/147. -/
theorem cell14_arrivals :
    iter 109 60593303314 = 1 ∧ iter 147 545339729825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60593303314 ↔ P 545339729825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 60593303314 = iter 146 545339729825 := by
  decide +kernel
/-- Cell 16 at j = 3210: u = 27811 + 3210*131072 = 420768931, B = 242362904338, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 242362904338 = 1 ∧ iter 149 2181266139041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242362904338 ↔ P 2181266139041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 162123221. -/
theorem cell16_meet : iter 47 242362904338 = iter 47 2181266139041 := by
  decide +kernel
/-- Cell 17 at j = 3210: u = 224419 + 3210*262144 = 841706659, B = 484823035666, arrivals 112/158. -/
theorem cell17_arrivals :
    iter 112 484823035666 = 1 ∧ iter 158 4363407320993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484823035666 ↔ P 4363407320993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 484823035666 = iter 157 4363407320993 := by
  decide +kernel
/-- Cell 18 at j = 3210: u = 93347 + 3210*524288 = 1683057827, B = 969441308434, arrivals 143/181. -/
theorem cell18_arrivals :
    iter 143 969441308434 = 1 ∧ iter 181 8724971775905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969441308434 ↔ P 8724971775905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 969441308434 = iter 180 8724971775905 := by
  decide +kernel
/-- Cell 28 at j = 3210: u = 409824419 + 3210*452984832 = 1454491135139, B = 837786893840146, arrivals 221/240. -/
theorem cell28_arrivals :
    iter 221 837786893840146 = 1 ∧ iter 240 7540082044561313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837786893840146 ↔ P 7540082044561313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 837786893840146 ≠ iter k 7540082044561313 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3210: [0, 1, 3, 4, 6, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3698002 ≠ iter k 33282017 ∧
    iter k 7396498 ≠ iter k 66568481 ∧
    iter k 29589778 ≠ iter k 266308001 ∧
    iter k 59177746 ≠ iter k 532599713 ∧
    iter k 236723986 ≠ iter k 2130515873 ∧
    iter k 30295224082 ≠ iter k 272657016737 ∧
    iter k 837786893840146 ≠ iter k 7540082044561313 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3210
