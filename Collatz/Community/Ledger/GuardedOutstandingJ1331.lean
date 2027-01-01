set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1331.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1331, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1331 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1331.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1331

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










/-- Cell 0 at j = 1331: u = 0 + 1331*2 = 2662, B = 1533394, arrivals 100/100. -/
theorem cell0_arrivals :
    iter 100 1533394 = 1 ∧ iter 100 13800545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1533394 ↔ P 13800545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 11846. -/
theorem cell0_meet : iter 72 1533394 = iter 72 13800545 := by
  decide +kernel
/-- Cell 1 at j = 1331: u = 1 + 1331*4 = 5325, B = 3067282, arrivals 139/71. -/
theorem cell1_arrivals :
    iter 139 3067282 = 1 ∧ iter 71 27605537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3067282 ↔ P 27605537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 3067282 = iter 138 27605537 := by
  decide +kernel
/-- Cell 2 at j = 1331: u = 7 + 1331*8 = 10655, B = 6137362, arrivals 148/148. -/
theorem cell2_arrivals :
    iter 148 6137362 = 1 ∧ iter 148 55236257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6137362 ↔ P 55236257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 45, value 49268. -/
theorem cell2_meet : iter 45 6137362 = iter 45 55236257 := by
  decide +kernel
/-- Cell 3 at j = 1331: u = 11 + 1331*16 = 21307, B = 12272914, arrivals 111/141. -/
theorem cell3_arrivals :
    iter 111 12272914 = 1 ∧ iter 141 110456225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12272914 ↔ P 110456225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 12272914 = iter 140 110456225 := by
  decide +kernel
/-- Cell 4 at j = 1331: u = 19 + 1331*32 = 42611, B = 24544018, arrivals 104/112. -/
theorem cell4_arrivals :
    iter 104 24544018 = 1 ∧ iter 112 220896161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24544018 ↔ P 220896161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 24544018 = iter 111 220896161 := by
  decide +kernel
/-- Cell 5 at j = 1331: u = 3 + 1331*64 = 85187, B = 49067794, arrivals 67/197. -/
theorem cell5_arrivals :
    iter 67 49067794 = 1 ∧ iter 197 441610145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49067794 ↔ P 441610145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 49067794 = iter 196 441610145 := by
  decide +kernel
/-- Cell 6 at j = 1331: u = 99 + 1331*128 = 170467, B = 98189074, arrivals 160/133. -/
theorem cell6_arrivals :
    iter 160 98189074 = 1 ∧ iter 133 883701665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98189074 ↔ P 883701665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 98189074 ≠ iter k 883701665 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1331: u = 35 + 1331*256 = 340771, B = 196284178, arrivals 96/96. -/
theorem cell7_arrivals :
    iter 96 196284178 = 1 ∧ iter 96 1766557601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196284178 ↔ P 1766557601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 66320714. -/
theorem cell7_meet : iter 19 196284178 = iter 19 1766557601 := by
  decide +kernel
/-- Cell 8 at j = 1331: u = 419 + 1331*512 = 681891, B = 392769298, arrivals 108/219. -/
theorem cell8_arrivals :
    iter 108 392769298 = 1 ∧ iter 219 3534923681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392769298 ↔ P 3534923681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 392769298 ≠ iter k 3534923681 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1331: u = 675 + 1331*1024 = 1363619, B = 785444626, arrivals 79/201. -/
theorem cell9_arrivals :
    iter 79 785444626 = 1 ∧ iter 201 7069001633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785444626 ↔ P 7069001633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 785444626 = iter 200 7069001633 := by
  decide +kernel
/-- Cell 10 at j = 1331: u = 163 + 1331*2048 = 2726051, B = 1570205458, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 1570205458 = 1 ∧ iter 156 14131849121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1570205458 ↔ P 14131849121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 37, value 4426184. -/
theorem cell10_meet : iter 37 1570205458 = iter 37 14131849121 := by
  decide +kernel
/-- Cell 11 at j = 1331: u = 1187 + 1331*4096 = 5452963, B = 3140906770, arrivals 203/119. -/
theorem cell11_arrivals :
    iter 203 3140906770 = 1 ∧ iter 119 28268160929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3140906770 ↔ P 28268160929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 3140906770 = iter 202 28268160929 := by
  decide +kernel
/-- Cell 12 at j = 1331: u = 7331 + 1331*8192 = 10910883, B = 6284668690, arrivals 120/85. -/
theorem cell12_arrivals :
    iter 120 6284668690 = 1 ∧ iter 85 56562018209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6284668690 ↔ P 56562018209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6284668690 ≠ iter k 56562018209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1331: u = 3235 + 1331*16384 = 21810339, B = 12562755346, arrivals 159/197. -/
theorem cell13_arrivals :
    iter 159 12562755346 = 1 ∧ iter 197 113064798113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12562755346 ↔ P 113064798113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 12562755346 = iter 196 113064798113 := by
  decide +kernel
/-- Cell 14 at j = 1331: u = 11427 + 1331*32768 = 43625635, B = 25128365842, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 25128365842 = 1 ∧ iter 160 226155292577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25128365842 ↔ P 226155292577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 20. -/
theorem cell14_meet : iter 154 25128365842 = iter 154 226155292577 := by
  decide +kernel
/-- Cell 16 at j = 1331: u = 27811 + 1331*131072 = 174484643, B = 100503154450, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 100503154450 = 1 ∧ iter 138 904528390049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100503154450 ↔ P 904528390049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 1007302493. -/
theorem cell16_meet : iter 32 100503154450 = iter 32 904528390049 := by
  decide +kernel
/-- Cell 17 at j = 1331: u = 224419 + 1331*262144 = 349138083, B = 201103535890, arrivals 125/139. -/
theorem cell17_arrivals :
    iter 125 201103535890 = 1 ∧ iter 139 1809931823009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201103535890 ↔ P 1809931823009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 2. -/
theorem cell17_meet : iter 138 201103535890 = iter 138 1809931823009 := by
  decide +kernel
/-- Cell 18 at j = 1331: u = 93347 + 1331*524288 = 697920675, B = 402002308882, arrivals 164/145. -/
theorem cell18_arrivals :
    iter 164 402002308882 = 1 ∧ iter 145 3618020779937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402002308882 ↔ P 3618020779937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 402002308882 ≠ iter k 3618020779937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1331: u = 409824419 + 1331*452984832 = 603332635811, B = 347519598227218, arrivals 131/177. -/
theorem cell28_arrivals :
    iter 131 347519598227218 = 1 ∧ iter 177 3127676384044961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347519598227218 ↔ P 3127676384044961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 176, value 2. -/
theorem cell28_meet : iter 176 347519598227218 = iter 176 3127676384044961 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1331: [6, 8, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 98189074 ≠ iter k 883701665 ∧
    iter k 392769298 ≠ iter k 3534923681 ∧
    iter k 6284668690 ≠ iter k 56562018209 ∧
    iter k 402002308882 ≠ iter k 3618020779937 :=
  ⟨cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1331
