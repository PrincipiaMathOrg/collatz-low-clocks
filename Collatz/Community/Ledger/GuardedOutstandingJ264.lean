set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 264.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 264, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 264 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 264.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ264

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










/-- Cell 0 at j = 264: u = 0 + 264*2 = 528, B = 304210, arrivals 77/112. -/
theorem cell0_arrivals :
    iter 77 304210 = 1 ∧ iter 112 2737889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304210 ↔ P 2737889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 304210 ≠ iter k 2737889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 264: u = 1 + 264*4 = 1057, B = 608914, arrivals 132/132. -/
theorem cell1_arrivals :
    iter 132 608914 = 1 ∧ iter 132 5480225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608914 ↔ P 5480225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 66, value 47. -/
theorem cell1_meet : iter 66 608914 = iter 66 5480225 := by
  decide +kernel
/-- Cell 2 at j = 264: u = 7 + 264*8 = 2119, B = 1220626, arrivals 76/133. -/
theorem cell2_arrivals :
    iter 76 1220626 = 1 ∧ iter 133 10985633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220626 ↔ P 10985633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1220626 ≠ iter k 10985633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 264: u = 11 + 264*16 = 4235, B = 2439442, arrivals 96/96. -/
theorem cell3_arrivals :
    iter 96 2439442 = 1 ∧ iter 96 21954977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2439442 ↔ P 21954977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 74, value 524. -/
theorem cell3_meet : iter 74 2439442 = iter 74 21954977 := by
  decide +kernel
/-- Cell 4 at j = 264: u = 19 + 264*32 = 8467, B = 4877074, arrivals 173/78. -/
theorem cell4_arrivals :
    iter 173 4877074 = 1 ∧ iter 78 43893665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4877074 ↔ P 43893665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4877074 ≠ iter k 43893665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 264: u = 3 + 264*64 = 16899, B = 9733906, arrivals 117/155. -/
theorem cell5_arrivals :
    iter 117 9733906 = 1 ∧ iter 155 87605153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9733906 ↔ P 87605153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 9733906 = iter 154 87605153 := by
  decide +kernel
/-- Cell 6 at j = 264: u = 99 + 264*128 = 33891, B = 19521298, arrivals 156/156. -/
theorem cell6_arrivals :
    iter 156 19521298 = 1 ∧ iter 156 175691681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19521298 ↔ P 175691681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 1236728. -/
theorem cell6_meet : iter 23 19521298 = iter 23 175691681 := by
  decide +kernel
/-- Cell 7 at j = 264: u = 35 + 264*256 = 67619, B = 38948626, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 38948626 = 1 ∧ iter 119 350537633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38948626 ↔ P 350537633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3899261. -/
theorem cell7_meet : iter 16 38948626 = iter 16 350537633 := by
  decide +kernel
/-- Cell 8 at j = 264: u = 419 + 264*512 = 135587, B = 78098194, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 78098194 = 1 ∧ iter 150 702883745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78098194 ↔ P 702883745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 5863979. -/
theorem cell8_meet : iter 18 78098194 = iter 18 702883745 := by
  decide +kernel
/-- Cell 9 at j = 264: u = 675 + 264*1024 = 271011, B = 156102418, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 156102418 = 1 ∧ iter 140 1404921761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156102418 ↔ P 1404921761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 3296504. -/
theorem cell9_meet : iter 23 156102418 = iter 23 1404921761 := by
  decide +kernel
/-- Cell 10 at j = 264: u = 163 + 264*2048 = 540835, B = 311521042, arrivals 87/122. -/
theorem cell10_arrivals :
    iter 87 311521042 = 1 ∧ iter 122 2803689377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311521042 ↔ P 2803689377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 311521042 ≠ iter k 2803689377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 264: u = 1187 + 264*4096 = 1082531, B = 623537938, arrivals 153/153. -/
theorem cell11_arrivals :
    iter 153 623537938 = 1 ∧ iter 153 5611841441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623537938 ↔ P 5611841441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 7030658. -/
theorem cell11_meet : iter 35 623537938 = iter 35 5611841441 := by
  decide +kernel
/-- Cell 12 at j = 264: u = 7331 + 264*8192 = 2170019, B = 1249931026, arrivals 86/143. -/
theorem cell12_arrivals :
    iter 86 1249931026 = 1 ∧ iter 143 11249379233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1249931026 ↔ P 11249379233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1249931026 ≠ iter k 11249379233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 264: u = 3235 + 264*16384 = 4328611, B = 2493280018, arrivals 90/155. -/
theorem cell13_arrivals :
    iter 90 2493280018 = 1 ∧ iter 155 22439520161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2493280018 ↔ P 22439520161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2493280018 ≠ iter k 22439520161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 264: u = 11427 + 264*32768 = 8662179, B = 4989415186, arrivals 183/183. -/
theorem cell14_arrivals :
    iter 183 4989415186 = 1 ∧ iter 183 44904736673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4989415186 ↔ P 44904736673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 22225286. -/
theorem cell14_meet : iter 30 4989415186 = iter 30 44904736673 := by
  decide +kernel
/-- Cell 16 at j = 264: u = 27811 + 264*131072 = 34630819, B = 19947351826, arrivals 166/109. -/
theorem cell16_arrivals :
    iter 166 19947351826 = 1 ∧ iter 109 179526166433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19947351826 ↔ P 179526166433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 19947351826 ≠ iter k 179526166433 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 264: u = 224419 + 264*262144 = 69430435, B = 39991930642, arrivals 110/110. -/
theorem cell17_arrivals :
    iter 110 39991930642 = 1 ∧ iter 110 359927375777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39991930642 ↔ P 359927375777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 71, value 282467. -/
theorem cell17_meet : iter 71 39991930642 = iter 71 359927375777 := by
  decide +kernel
/-- Cell 18 at j = 264: u = 93347 + 264*524288 = 138505379, B = 79779098386, arrivals 144/111. -/
theorem cell18_arrivals :
    iter 144 79779098386 = 1 ∧ iter 111 718011885473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79779098386 ↔ P 718011885473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 79779098386 ≠ iter k 718011885473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 264: u = 409824419 + 264*452984832 = 119997820067, B = 69118744358674, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 69118744358674 = 1 ∧ iter 238 622068699228065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69118744358674 ↔ P 622068699228065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 10274540033. -/
theorem cell28_meet : iter 46 69118744358674 = iter 46 622068699228065 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 264: [0, 2, 4, 10, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 304210 ≠ iter k 2737889 ∧
    iter k 1220626 ≠ iter k 10985633 ∧
    iter k 4877074 ≠ iter k 43893665 ∧
    iter k 311521042 ≠ iter k 2803689377 ∧
    iter k 1249931026 ≠ iter k 11249379233 ∧
    iter k 2493280018 ≠ iter k 22439520161 ∧
    iter k 19947351826 ≠ iter k 179526166433 ∧
    iter k 79779098386 ≠ iter k 718011885473 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ264
