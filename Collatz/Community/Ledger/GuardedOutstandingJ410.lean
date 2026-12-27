set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 410.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 410, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 410 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 410.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ410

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










/-- Cell 0 at j = 410: u = 0 + 410*2 = 820, B = 472402, arrivals 130/168. -/
theorem cell0_arrivals :
    iter 130 472402 = 1 ∧ iter 168 4251617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472402 ↔ P 4251617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 472402 = iter 167 4251617 := by
  decide +kernel
/-- Cell 1 at j = 410: u = 1 + 410*4 = 1641, B = 945298, arrivals 158/74. -/
theorem cell1_arrivals :
    iter 158 945298 = 1 ∧ iter 74 8507681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945298 ↔ P 8507681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 945298 = iter 157 8507681 := by
  decide +kernel
/-- Cell 2 at j = 410: u = 7 + 410*8 = 3287, B = 1893394, arrivals 48/70. -/
theorem cell2_arrivals :
    iter 48 1893394 = 1 ∧ iter 70 17040545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1893394 ↔ P 17040545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 69, value 2. -/
theorem cell2_meet : iter 69 1893394 = iter 69 17040545 := by
  decide +kernel
/-- Cell 3 at j = 410: u = 11 + 410*16 = 6571, B = 3784978, arrivals 133/155. -/
theorem cell3_arrivals :
    iter 133 3784978 = 1 ∧ iter 155 34064801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3784978 ↔ P 34064801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 3784978 = iter 154 34064801 := by
  decide +kernel
/-- Cell 4 at j = 410: u = 19 + 410*32 = 13139, B = 7568146, arrivals 134/107. -/
theorem cell4_arrivals :
    iter 134 7568146 = 1 ∧ iter 107 68113313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7568146 ↔ P 68113313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7568146 ≠ iter k 68113313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 410: u = 3 + 410*64 = 26243, B = 15116050, arrivals 105/181. -/
theorem cell5_arrivals :
    iter 105 15116050 = 1 ∧ iter 181 136044449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15116050 ↔ P 136044449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 15116050 = iter 180 136044449 := by
  decide +kernel
/-- Cell 6 at j = 410: u = 99 + 410*128 = 52579, B = 30285586, arrivals 201/136. -/
theorem cell6_arrivals :
    iter 201 30285586 = 1 ∧ iter 136 272570273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30285586 ↔ P 272570273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 30285586 ≠ iter k 272570273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 410: u = 35 + 410*256 = 104995, B = 60477202, arrivals 164/61. -/
theorem cell7_arrivals :
    iter 164 60477202 = 1 ∧ iter 61 544294817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60477202 ↔ P 544294817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 60477202 ≠ iter k 544294817 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 410: u = 419 + 410*512 = 210339, B = 121155346, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 121155346 = 1 ∧ iter 165 1090398113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121155346 ↔ P 1090398113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 103619513. -/
theorem cell8_meet : iter 24 121155346 = iter 24 1090398113 := by
  decide +kernel
/-- Cell 9 at j = 410: u = 675 + 410*1024 = 420515, B = 242216722, arrivals 185/139. -/
theorem cell9_arrivals :
    iter 185 242216722 = 1 ∧ iter 139 2179950497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242216722 ↔ P 2179950497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 242216722 = iter 184 2179950497 := by
  decide +kernel
/-- Cell 10 at j = 410: u = 163 + 410*2048 = 839843, B = 483749650, arrivals 140/113. -/
theorem cell10_arrivals :
    iter 140 483749650 = 1 ∧ iter 113 4353746849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483749650 ↔ P 4353746849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 483749650 ≠ iter k 4353746849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 410: u = 1187 + 410*4096 = 1680547, B = 967995154, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 967995154 = 1 ∧ iter 187 8711956385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967995154 ↔ P 8711956385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 259301. -/
theorem cell11_meet : iter 61 967995154 = iter 61 8711956385 := by
  decide +kernel
/-- Cell 12 at j = 410: u = 7331 + 410*8192 = 3366051, B = 1938845458, arrivals 115/180. -/
theorem cell12_arrivals :
    iter 115 1938845458 = 1 ∧ iter 180 17449609121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1938845458 ↔ P 17449609121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1938845458 ≠ iter k 17449609121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 410: u = 3235 + 410*16384 = 6720675, B = 3871108882, arrivals 165/151. -/
theorem cell13_arrivals :
    iter 165 3871108882 = 1 ∧ iter 151 34839979937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3871108882 ↔ P 34839979937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 3871108882 = iter 164 34839979937 := by
  decide +kernel
/-- Cell 14 at j = 410: u = 11427 + 410*32768 = 13446307, B = 7745072914, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 7745072914 = 1 ∧ iter 182 69705656225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7745072914 ↔ P 69705656225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 96, value 210539. -/
theorem cell14_meet : iter 96 7745072914 = iter 96 69705656225 := by
  decide +kernel
/-- Cell 16 at j = 410: u = 27811 + 410*131072 = 53767331, B = 30969982738, arrivals 192/230. -/
theorem cell16_arrivals :
    iter 192 30969982738 = 1 ∧ iter 230 278729844641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30969982738 ↔ P 278729844641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 229, value 2. -/
theorem cell16_meet : iter 229 30969982738 = iter 229 278729844641 := by
  decide +kernel
/-- Cell 17 at j = 410: u = 224419 + 410*262144 = 107703459, B = 62037192466, arrivals 174/185. -/
theorem cell17_arrivals :
    iter 174 62037192466 = 1 ∧ iter 185 558334732193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62037192466 ↔ P 558334732193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 62037192466 ≠ iter k 558334732193 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 410: u = 93347 + 410*524288 = 215051427, B = 123869622034, arrivals 121/121. -/
theorem cell18_arrivals :
    iter 121 123869622034 = 1 ∧ iter 121 1114826598305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123869622034 ↔ P 1114826598305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 99, value 578. -/
theorem cell18_meet : iter 99 123869622034 = iter 99 1114826598305 := by
  decide +kernel
/-- Cell 28 at j = 410: u = 409824419 + 410*452984832 = 186133605539, B = 107212956790546, arrivals 199/191. -/
theorem cell28_arrivals :
    iter 199 107212956790546 = 1 ∧ iter 191 964916611114913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107212956790546 ↔ P 964916611114913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 198, value 2. -/
theorem cell28_meet : iter 198 107212956790546 = iter 198 964916611114913 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 410: [4, 6, 7, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7568146 ≠ iter k 68113313 ∧
    iter k 30285586 ≠ iter k 272570273 ∧
    iter k 60477202 ≠ iter k 544294817 ∧
    iter k 483749650 ≠ iter k 4353746849 ∧
    iter k 1938845458 ≠ iter k 17449609121 ∧
    iter k 62037192466 ≠ iter k 558334732193 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ410
