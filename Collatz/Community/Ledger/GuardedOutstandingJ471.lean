set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 471.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 471, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 471 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 471.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ471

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










/-- Cell 0 at j = 471: u = 0 + 471*2 = 942, B = 542674, arrivals 78/46. -/
theorem cell0_arrivals :
    iter 78 542674 = 1 ∧ iter 46 4884065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542674 ↔ P 4884065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 77, value 2. -/
theorem cell0_meet : iter 77 542674 = iter 77 4884065 := by
  decide +kernel
/-- Cell 1 at j = 471: u = 1 + 471*4 = 1885, B = 1085842, arrivals 47/220. -/
theorem cell1_arrivals :
    iter 47 1085842 = 1 ∧ iter 220 9772577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085842 ↔ P 9772577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1085842 ≠ iter k 9772577 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 471: u = 7 + 471*8 = 3775, B = 2174482, arrivals 80/156. -/
theorem cell2_arrivals :
    iter 80 2174482 = 1 ∧ iter 156 19570337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2174482 ↔ P 19570337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 2174482 = iter 155 19570337 := by
  decide +kernel
/-- Cell 3 at j = 471: u = 11 + 471*16 = 7547, B = 4347154, arrivals 119/81. -/
theorem cell3_arrivals :
    iter 119 4347154 = 1 ∧ iter 81 39124385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4347154 ↔ P 39124385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 4347154 = iter 118 39124385 := by
  decide +kernel
/-- Cell 4 at j = 471: u = 19 + 471*32 = 15091, B = 8692498, arrivals 74/120. -/
theorem cell4_arrivals :
    iter 74 8692498 = 1 ∧ iter 120 78232481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8692498 ↔ P 78232481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 8692498 = iter 119 78232481 := by
  decide +kernel
/-- Cell 5 at j = 471: u = 3 + 471*64 = 30147, B = 17364754, arrivals 216/140. -/
theorem cell5_arrivals :
    iter 216 17364754 = 1 ∧ iter 140 156282785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17364754 ↔ P 156282785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 215, value 2. -/
theorem cell5_meet : iter 215 17364754 = iter 215 156282785 := by
  decide +kernel
/-- Cell 6 at j = 471: u = 99 + 471*128 = 60387, B = 34782994, arrivals 206/141. -/
theorem cell6_arrivals :
    iter 206 34782994 = 1 ∧ iter 141 313046945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34782994 ↔ P 313046945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 34782994 ≠ iter k 313046945 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 471: u = 35 + 471*256 = 120611, B = 69472018, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 69472018 = 1 ∧ iter 142 625248161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69472018 ↔ P 625248161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 64, value 776. -/
theorem cell7_meet : iter 64 69472018 = iter 64 625248161 := by
  decide +kernel
/-- Cell 8 at j = 471: u = 419 + 471*512 = 241571, B = 139144978, arrivals 54/86. -/
theorem cell8_arrivals :
    iter 54 139144978 = 1 ∧ iter 86 1252304801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139144978 ↔ P 1252304801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 85, value 2. -/
theorem cell8_meet : iter 85 139144978 = iter 85 1252304801 := by
  decide +kernel
/-- Cell 9 at j = 471: u = 675 + 471*1024 = 482979, B = 278195986, arrivals 87/163. -/
theorem cell9_arrivals :
    iter 87 278195986 = 1 ∧ iter 163 2503763873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278195986 ↔ P 2503763873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 278195986 = iter 162 2503763873 := by
  decide +kernel
/-- Cell 10 at j = 471: u = 163 + 471*2048 = 964771, B = 555708178, arrivals 56/126. -/
theorem cell10_arrivals :
    iter 56 555708178 = 1 ∧ iter 126 5001373601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555708178 ↔ P 5001373601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 125, value 2. -/
theorem cell10_meet : iter 125 555708178 = iter 125 5001373601 := by
  decide +kernel
/-- Cell 11 at j = 471: u = 1187 + 471*4096 = 1930403, B = 1111912210, arrivals 211/184. -/
theorem cell11_arrivals :
    iter 211 1111912210 = 1 ∧ iter 184 10007209889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111912210 ↔ P 10007209889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1111912210 ≠ iter k 10007209889 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 471: u = 7331 + 471*8192 = 3865763, B = 2226679570, arrivals 185/212. -/
theorem cell12_arrivals :
    iter 185 2226679570 = 1 ∧ iter 212 20040116129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2226679570 ↔ P 20040116129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2226679570 ≠ iter k 20040116129 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 471: u = 3235 + 471*16384 = 7720099, B = 4446777106, arrivals 140/213. -/
theorem cell13_arrivals :
    iter 140 4446777106 = 1 ∧ iter 213 40020993953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4446777106 ↔ P 40020993953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4446777106 ≠ iter k 40020993953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 471: u = 11427 + 471*32768 = 15445155, B = 8896409362, arrivals 214/233. -/
theorem cell14_arrivals :
    iter 214 8896409362 = 1 ∧ iter 233 80067684257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8896409362 ↔ P 80067684257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8896409362 ≠ iter k 80067684257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 471: u = 27811 + 471*131072 = 61762723, B = 35575328530, arrivals 162/181. -/
theorem cell16_arrivals :
    iter 162 35575328530 = 1 ∧ iter 181 320177956769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35575328530 ↔ P 320177956769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 35575328530 ≠ iter k 320177956769 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 471: u = 224419 + 471*262144 = 123694243, B = 71247884050, arrivals 114/274. -/
theorem cell17_arrivals :
    iter 114 71247884050 = 1 ∧ iter 274 641230956449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71247884050 ↔ P 641230956449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 273, value 2. -/
theorem cell17_meet : iter 273 71247884050 = iter 273 641230956449 := by
  decide +kernel
/-- Cell 18 at j = 471: u = 93347 + 471*524288 = 247032995, B = 142291005202, arrivals 134/96. -/
theorem cell18_arrivals :
    iter 134 142291005202 = 1 ∧ iter 96 1280619046817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142291005202 ↔ P 1280619046817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 133, value 2. -/
theorem cell18_meet : iter 133 142291005202 = iter 133 1280619046817 := by
  decide +kernel
/-- Cell 28 at j = 471: u = 409824419 + 471*452984832 = 213765680291, B = 123129031847698, arrivals 166/196. -/
theorem cell28_arrivals :
    iter 166 123129031847698 = 1 ∧ iter 196 1108161286629281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123129031847698 ↔ P 1108161286629281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 195, value 2. -/
theorem cell28_meet : iter 195 123129031847698 = iter 195 1108161286629281 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 471: [1, 6, 11, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1085842 ≠ iter k 9772577 ∧
    iter k 34782994 ≠ iter k 313046945 ∧
    iter k 1111912210 ≠ iter k 10007209889 ∧
    iter k 2226679570 ≠ iter k 20040116129 ∧
    iter k 4446777106 ≠ iter k 40020993953 ∧
    iter k 8896409362 ≠ iter k 80067684257 ∧
    iter k 35575328530 ≠ iter k 320177956769 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ471
