set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 261.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 261, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 261 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 261.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ261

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










/-- Cell 0 at j = 261: u = 0 + 261*2 = 522, B = 300754, arrivals 115/85. -/
theorem cell0_arrivals :
    iter 115 300754 = 1 ∧ iter 85 2706785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300754 ↔ P 2706785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 300754 = iter 114 2706785 := by
  decide +kernel
/-- Cell 1 at j = 261: u = 1 + 261*4 = 1045, B = 602002, arrivals 94/151. -/
theorem cell1_arrivals :
    iter 94 602002 = 1 ∧ iter 151 5418017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602002 ↔ P 5418017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 602002 ≠ iter k 5418017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 261: u = 7 + 261*8 = 2095, B = 1206802, arrivals 79/163. -/
theorem cell2_arrivals :
    iter 79 1206802 = 1 ∧ iter 163 10861217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206802 ↔ P 10861217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 1206802 = iter 162 10861217 := by
  decide +kernel
/-- Cell 3 at j = 261: u = 11 + 261*16 = 4187, B = 2411794, arrivals 64/134. -/
theorem cell3_arrivals :
    iter 64 2411794 = 1 ∧ iter 134 21706145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2411794 ↔ P 21706145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 2411794 = iter 133 21706145 := by
  decide +kernel
/-- Cell 4 at j = 261: u = 19 + 261*32 = 8371, B = 4821778, arrivals 81/97. -/
theorem cell4_arrivals :
    iter 81 4821778 = 1 ∧ iter 97 43396001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4821778 ↔ P 43396001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 2. -/
theorem cell4_meet : iter 96 4821778 = iter 96 43396001 := by
  decide +kernel
/-- Cell 5 at j = 261: u = 3 + 261*64 = 16707, B = 9623314, arrivals 136/117. -/
theorem cell5_arrivals :
    iter 136 9623314 = 1 ∧ iter 117 86609825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9623314 ↔ P 86609825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9623314 ≠ iter k 86609825 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 261: u = 99 + 261*128 = 33507, B = 19300114, arrivals 137/118. -/
theorem cell6_arrivals :
    iter 137 19300114 = 1 ∧ iter 118 173701025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19300114 ↔ P 173701025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 19300114 ≠ iter k 173701025 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 261: u = 35 + 261*256 = 66851, B = 38506258, arrivals 203/122. -/
theorem cell7_arrivals :
    iter 203 38506258 = 1 ∧ iter 122 346556321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38506258 ↔ P 346556321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 38506258 ≠ iter k 346556321 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 261: u = 419 + 261*512 = 134051, B = 77213458, arrivals 158/101. -/
theorem cell8_arrivals :
    iter 158 77213458 = 1 ∧ iter 101 694921121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77213458 ↔ P 694921121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 77213458 ≠ iter k 694921121 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 261: u = 675 + 261*1024 = 267939, B = 154332946, arrivals 159/159. -/
theorem cell9_arrivals :
    iter 159 154332946 = 1 ∧ iter 159 1388996513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154332946 ↔ P 1388996513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 45884. -/
theorem cell9_meet : iter 45 154332946 = iter 45 1388996513 := by
  decide +kernel
/-- Cell 10 at j = 261: u = 163 + 261*2048 = 534691, B = 307982098, arrivals 160/187. -/
theorem cell10_arrivals :
    iter 160 307982098 = 1 ∧ iter 187 2771838881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307982098 ↔ P 2771838881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 307982098 ≠ iter k 2771838881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 261: u = 1187 + 261*4096 = 1070243, B = 616460050, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 616460050 = 1 ∧ iter 161 5548140449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616460050 ↔ P 5548140449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 309278. -/
theorem cell11_meet : iter 49 616460050 = iter 49 5548140449 := by
  decide +kernel
/-- Cell 12 at j = 261: u = 7331 + 261*8192 = 2145443, B = 1235775250, arrivals 105/124. -/
theorem cell12_arrivals :
    iter 105 1235775250 = 1 ∧ iter 124 11121977249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235775250 ↔ P 11121977249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1235775250 ≠ iter k 11121977249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 261: u = 3235 + 261*16384 = 4279459, B = 2464968466, arrivals 136/266. -/
theorem cell13_arrivals :
    iter 136 2464968466 = 1 ∧ iter 266 22184716193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2464968466 ↔ P 22184716193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 265, value 2. -/
theorem cell13_meet : iter 265 2464968466 = iter 265 22184716193 := by
  decide +kernel
/-- Cell 14 at j = 261: u = 11427 + 261*32768 = 8563875, B = 4932792082, arrivals 110/145. -/
theorem cell14_arrivals :
    iter 110 4932792082 = 1 ∧ iter 145 44395128737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4932792082 ↔ P 44395128737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4932792082 ≠ iter k 44395128737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 261: u = 27811 + 261*131072 = 34237603, B = 19720859410, arrivals 269/269. -/
theorem cell16_arrivals :
    iter 269 19720859410 = 1 ∧ iter 269 177487734689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19720859410 ↔ P 177487734689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 74, value 1410311. -/
theorem cell16_meet : iter 74 19720859410 = iter 74 177487734689 := by
  decide +kernel
/-- Cell 17 at j = 261: u = 224419 + 261*262144 = 68644003, B = 39538945810, arrivals 194/167. -/
theorem cell17_arrivals :
    iter 194 39538945810 = 1 ∧ iter 167 355850512289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39538945810 ↔ P 355850512289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 39538945810 ≠ iter k 355850512289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 261: u = 93347 + 261*524288 = 136932515, B = 78873128722, arrivals 149/168. -/
theorem cell18_arrivals :
    iter 149 78873128722 = 1 ∧ iter 168 709858158497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78873128722 ↔ P 709858158497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 78873128722 ≠ iter k 709858158497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 261: u = 409824419 + 261*452984832 = 118638865571, B = 68335986568978, arrivals 157/157. -/
theorem cell28_arrivals :
    iter 157 68335986568978 = 1 ∧ iter 157 615023879120801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68335986568978 ↔ P 615023879120801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 3009831896. -/
theorem cell28_meet : iter 43 68335986568978 = iter 43 615023879120801 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 261: [1, 5, 6, 7, 8, 10, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 602002 ≠ iter k 5418017 ∧
    iter k 9623314 ≠ iter k 86609825 ∧
    iter k 19300114 ≠ iter k 173701025 ∧
    iter k 38506258 ≠ iter k 346556321 ∧
    iter k 77213458 ≠ iter k 694921121 ∧
    iter k 307982098 ≠ iter k 2771838881 ∧
    iter k 1235775250 ≠ iter k 11121977249 ∧
    iter k 4932792082 ≠ iter k 44395128737 ∧
    iter k 39538945810 ≠ iter k 355850512289 ∧
    iter k 78873128722 ≠ iter k 709858158497 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ261
