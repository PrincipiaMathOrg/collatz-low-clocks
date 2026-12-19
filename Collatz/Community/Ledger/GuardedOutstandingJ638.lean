set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 638.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 638, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 638 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 638.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ638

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










/-- Cell 0 at j = 638: u = 0 + 638*2 = 1276, B = 735058, arrivals 156/110. -/
theorem cell0_arrivals :
    iter 156 735058 = 1 ∧ iter 110 6615521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735058 ↔ P 6615521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 155, value 2. -/
theorem cell0_meet : iter 155 735058 = iter 155 6615521 := by
  decide +kernel
/-- Cell 1 at j = 638: u = 1 + 638*4 = 2553, B = 1470610, arrivals 165/100. -/
theorem cell1_arrivals :
    iter 165 1470610 = 1 ∧ iter 100 13235489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1470610 ↔ P 13235489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1470610 ≠ iter k 13235489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 638: u = 7 + 638*8 = 5111, B = 2944018, arrivals 63/128. -/
theorem cell2_arrivals :
    iter 63 2944018 = 1 ∧ iter 128 26496161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2944018 ↔ P 26496161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2944018 ≠ iter k 26496161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 638: u = 11 + 638*16 = 10219, B = 5886226, arrivals 102/102. -/
theorem cell3_arrivals :
    iter 102 5886226 = 1 ∧ iter 102 52976033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5886226 ↔ P 52976033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 314642. -/
theorem cell3_meet : iter 28 5886226 = iter 28 52976033 := by
  decide +kernel
/-- Cell 4 at j = 638: u = 19 + 638*32 = 20435, B = 11770642, arrivals 103/141. -/
theorem cell4_arrivals :
    iter 103 11770642 = 1 ∧ iter 141 105935777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11770642 ↔ P 105935777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 11770642 = iter 140 105935777 := by
  decide +kernel
/-- Cell 5 at j = 638: u = 3 + 638*64 = 40835, B = 23521042, arrivals 104/115. -/
theorem cell5_arrivals :
    iter 104 23521042 = 1 ∧ iter 115 211689377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23521042 ↔ P 211689377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 23521042 ≠ iter k 211689377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 638: u = 99 + 638*128 = 81763, B = 47095570, arrivals 105/162. -/
theorem cell6_arrivals :
    iter 105 47095570 = 1 ∧ iter 162 423860129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47095570 ↔ P 423860129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 47095570 ≠ iter k 423860129 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 638: u = 35 + 638*256 = 163363, B = 94097170, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 94097170 = 1 ∧ iter 106 846874529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94097170 ↔ P 846874529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 61, value 75620. -/
theorem cell7_meet : iter 61 94097170 = iter 61 846874529 := by
  decide +kernel
/-- Cell 8 at j = 638: u = 419 + 638*512 = 327075, B = 188395282, arrivals 210/210. -/
theorem cell8_arrivals :
    iter 210 188395282 = 1 ∧ iter 210 1695557537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188395282 ↔ P 1695557537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 21218402. -/
theorem cell8_meet : iter 19 188395282 = iter 19 1695557537 := by
  decide +kernel
/-- Cell 9 at j = 638: u = 675 + 638*1024 = 653987, B = 376696594, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 376696594 = 1 ∧ iter 127 3390269345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376696594 ↔ P 3390269345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 119594. -/
theorem cell9_meet : iter 56 376696594 = iter 56 3390269345 := by
  decide +kernel
/-- Cell 10 at j = 638: u = 163 + 638*2048 = 1306787, B = 752709394, arrivals 166/139. -/
theorem cell10_arrivals :
    iter 166 752709394 = 1 ∧ iter 139 6774384545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752709394 ↔ P 6774384545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 752709394 ≠ iter k 6774384545 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 638: u = 1187 + 638*4096 = 2614435, B = 1505914642, arrivals 110/110. -/
theorem cell11_arrivals :
    iter 110 1505914642 = 1 ∧ iter 110 13553231777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1505914642 ↔ P 13553231777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 76, value 8975. -/
theorem cell11_meet : iter 76 1505914642 = iter 76 13553231777 := by
  decide +kernel
/-- Cell 12 at j = 638: u = 7331 + 638*8192 = 5233827, B = 3014684434, arrivals 111/168. -/
theorem cell12_arrivals :
    iter 111 3014684434 = 1 ∧ iter 168 27132159905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3014684434 ↔ P 27132159905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3014684434 ≠ iter k 27132159905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 638: u = 3235 + 638*16384 = 10456227, B = 6022786834, arrivals 112/161. -/
theorem cell13_arrivals :
    iter 112 6022786834 = 1 ∧ iter 161 54205081505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6022786834 ↔ P 54205081505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6022786834 ≠ iter k 54205081505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 638: u = 11427 + 638*32768 = 20917411, B = 12048428818, arrivals 140/140. -/
theorem cell14_arrivals :
    iter 140 12048428818 = 1 ∧ iter 140 108435859361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12048428818 ↔ P 108435859361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 52, value 83954. -/
theorem cell14_meet : iter 52 12048428818 = iter 52 108435859361 := by
  decide +kernel
/-- Cell 16 at j = 638: u = 27811 + 638*131072 = 83651747, B = 48183406354, arrivals 180/180. -/
theorem cell16_arrivals :
    iter 180 48183406354 = 1 ∧ iter 180 433650657185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48183406354 ↔ P 433650657185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 148, value 740. -/
theorem cell16_meet : iter 148 48183406354 = iter 148 433650657185 := by
  decide +kernel
/-- Cell 17 at j = 638: u = 224419 + 638*262144 = 167472291, B = 96464039698, arrivals 116/173. -/
theorem cell17_arrivals :
    iter 116 96464039698 = 1 ∧ iter 173 868176357281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96464039698 ↔ P 868176357281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 96464039698 ≠ iter k 868176357281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 638: u = 93347 + 638*524288 = 334589091, B = 192723316498, arrivals 182/98. -/
theorem cell18_arrivals :
    iter 182 192723316498 = 1 ∧ iter 98 1734509848481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192723316498 ↔ P 1734509848481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 181, value 2. -/
theorem cell18_meet : iter 181 192723316498 = iter 181 1734509848481 := by
  decide +kernel
/-- Cell 28 at j = 638: u = 409824419 + 638*452984832 = 289414147235, B = 166702548807442, arrivals 217/217. -/
theorem cell28_arrivals :
    iter 217 166702548807442 = 1 ∧ iter 217 1500322939266977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166702548807442 ↔ P 1500322939266977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 6969495143. -/
theorem cell28_meet : iter 51 166702548807442 = iter 51 1500322939266977 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 638: [1, 2, 5, 6, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1470610 ≠ iter k 13235489 ∧
    iter k 2944018 ≠ iter k 26496161 ∧
    iter k 23521042 ≠ iter k 211689377 ∧
    iter k 47095570 ≠ iter k 423860129 ∧
    iter k 752709394 ≠ iter k 6774384545 ∧
    iter k 3014684434 ≠ iter k 27132159905 ∧
    iter k 6022786834 ≠ iter k 54205081505 ∧
    iter k 96464039698 ≠ iter k 868176357281 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ638
