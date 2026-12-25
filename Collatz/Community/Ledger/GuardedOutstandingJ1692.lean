set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1692.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1692, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1692 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1692.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1692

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










/-- Cell 0 at j = 1692: u = 0 + 1692*2 = 3384, B = 1949266, arrivals 102/102. -/
theorem cell0_arrivals :
    iter 102 1949266 = 1 ∧ iter 102 17543393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1949266 ↔ P 17543393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 68, value 8930. -/
theorem cell0_meet : iter 68 1949266 = iter 68 17543393 := by
  decide +kernel
/-- Cell 1 at j = 1692: u = 1 + 1692*4 = 6769, B = 3899026, arrivals 65/141. -/
theorem cell1_arrivals :
    iter 65 3899026 = 1 ∧ iter 141 35091233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3899026 ↔ P 35091233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 3899026 = iter 140 35091233 := by
  decide +kernel
/-- Cell 2 at j = 1692: u = 7 + 1692*8 = 13543, B = 7800850, arrivals 123/118. -/
theorem cell2_arrivals :
    iter 123 7800850 = 1 ∧ iter 118 70207649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7800850 ↔ P 70207649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7800850 ≠ iter k 70207649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1692: u = 11 + 1692*16 = 27083, B = 15599890, arrivals 227/151. -/
theorem cell3_arrivals :
    iter 227 15599890 = 1 ∧ iter 151 140399009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15599890 ↔ P 140399009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 226, value 2. -/
theorem cell3_meet : iter 226 15599890 = iter 226 140399009 := by
  decide +kernel
/-- Cell 4 at j = 1692: u = 19 + 1692*32 = 54163, B = 31197970, arrivals 71/120. -/
theorem cell4_arrivals :
    iter 71 31197970 = 1 ∧ iter 120 280781729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31197970 ↔ P 280781729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31197970 ≠ iter k 280781729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1692: u = 3 + 1692*64 = 108291, B = 62375698, arrivals 164/107. -/
theorem cell5_arrivals :
    iter 164 62375698 = 1 ∧ iter 107 561381281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62375698 ↔ P 561381281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 62375698 ≠ iter k 561381281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1692: u = 99 + 1692*128 = 216675, B = 124804882, arrivals 89/230. -/
theorem cell6_arrivals :
    iter 89 124804882 = 1 ∧ iter 230 1123243937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124804882 ↔ P 1123243937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 124804882 ≠ iter k 1123243937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1692: u = 35 + 1692*256 = 433187, B = 249515794, arrivals 139/139. -/
theorem cell7_arrivals :
    iter 139 249515794 = 1 ∧ iter 139 2245642145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249515794 ↔ P 2245642145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24979754. -/
theorem cell7_meet : iter 16 249515794 = iter 16 2245642145 := by
  decide +kernel
/-- Cell 8 at j = 1692: u = 419 + 1692*512 = 866723, B = 499232530, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 499232530 = 1 ∧ iter 110 4493092769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499232530 ↔ P 4493092769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 1250903. -/
theorem cell8_meet : iter 34 499232530 = iter 34 4493092769 := by
  decide +kernel
/-- Cell 9 at j = 1692: u = 675 + 1692*1024 = 1733283, B = 998371090, arrivals 76/176. -/
theorem cell9_arrivals :
    iter 76 998371090 = 1 ∧ iter 176 8985339809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998371090 ↔ P 8985339809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 175, value 2. -/
theorem cell9_meet : iter 175 998371090 = iter 175 8985339809 := by
  decide +kernel
/-- Cell 10 at j = 1692: u = 163 + 1692*2048 = 3465379, B = 1996058386, arrivals 126/115. -/
theorem cell10_arrivals :
    iter 126 1996058386 = 1 ∧ iter 115 17964525473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1996058386 ↔ P 17964525473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1996058386 ≠ iter k 17964525473 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1692: u = 1187 + 1692*4096 = 6931619, B = 3992612626, arrivals 151/151. -/
theorem cell11_arrivals :
    iter 151 3992612626 = 1 ∧ iter 151 35933513633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3992612626 ↔ P 35933513633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 53355125. -/
theorem cell11_meet : iter 30 3992612626 = iter 30 35933513633 := by
  decide +kernel
/-- Cell 12 at j = 1692: u = 7331 + 1692*8192 = 13868195, B = 7988080402, arrivals 114/236. -/
theorem cell12_arrivals :
    iter 114 7988080402 = 1 ∧ iter 236 71892723617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7988080402 ↔ P 71892723617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 235, value 2. -/
theorem cell12_meet : iter 235 7988080402 = iter 235 71892723617 := by
  decide +kernel
/-- Cell 13 at j = 1692: u = 3235 + 1692*16384 = 27724963, B = 15969578770, arrivals 145/183. -/
theorem cell13_arrivals :
    iter 145 15969578770 = 1 ∧ iter 183 143726208929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15969578770 ↔ P 143726208929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 182, value 2. -/
theorem cell13_meet : iter 182 15969578770 = iter 182 143726208929 := by
  decide +kernel
/-- Cell 14 at j = 1692: u = 11427 + 1692*32768 = 55454883, B = 31942012690, arrivals 230/184. -/
theorem cell14_arrivals :
    iter 230 31942012690 = 1 ∧ iter 184 287478114209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31942012690 ↔ P 287478114209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 229, value 2. -/
theorem cell14_meet : iter 229 31942012690 = iter 229 287478114209 := by
  decide +kernel
/-- Cell 16 at j = 1692: u = 27811 + 1692*131072 = 221801635, B = 127757741842, arrivals 156/118. -/
theorem cell16_arrivals :
    iter 156 127757741842 = 1 ∧ iter 118 1149819676577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127757741842 ↔ P 1149819676577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 155, value 2. -/
theorem cell16_meet : iter 155 127757741842 = iter 155 1149819676577 := by
  decide +kernel
/-- Cell 17 at j = 1692: u = 224419 + 1692*262144 = 443772067, B = 255612710674, arrivals 119/325. -/
theorem cell17_arrivals :
    iter 119 255612710674 = 1 ∧ iter 325 2300514396065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255612710674 ↔ P 2300514396065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 324, value 2. -/
theorem cell17_meet : iter 324 255612710674 = iter 324 2300514396065 := by
  decide +kernel
/-- Cell 18 at j = 1692: u = 93347 + 1692*524288 = 887188643, B = 511020658450, arrivals 166/204. -/
theorem cell18_arrivals :
    iter 166 511020658450 = 1 ∧ iter 204 4599185926049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511020658450 ↔ P 4599185926049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 511020658450 = iter 203 4599185926049 := by
  decide +kernel
/-- Cell 28 at j = 1692: u = 409824419 + 1692*452984832 = 766860160163, B = 441711452253970, arrivals 266/266. -/
theorem cell28_arrivals :
    iter 266 441711452253970 = 1 ∧ iter 266 3975403070285729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441711452253970 ↔ P 3975403070285729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 877453598. -/
theorem cell28_meet : iter 76 441711452253970 = iter 76 3975403070285729 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1692: [2, 4, 5, 6, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7800850 ≠ iter k 70207649 ∧
    iter k 31197970 ≠ iter k 280781729 ∧
    iter k 62375698 ≠ iter k 561381281 ∧
    iter k 124804882 ≠ iter k 1123243937 ∧
    iter k 1996058386 ≠ iter k 17964525473 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1692
