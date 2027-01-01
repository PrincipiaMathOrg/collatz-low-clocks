set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3570.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3570, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3570 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3570.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3570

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










/-- Cell 0 at j = 3570: u = 0 + 3570*2 = 7140, B = 4112722, arrivals 157/95. -/
theorem cell0_arrivals :
    iter 157 4112722 = 1 ∧ iter 95 37014497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4112722 ↔ P 37014497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4112722 = iter 156 37014497 := by
  decide +kernel
/-- Cell 1 at j = 3570: u = 1 + 3570*4 = 14281, B = 8225938, arrivals 96/150. -/
theorem cell1_arrivals :
    iter 96 8225938 = 1 ∧ iter 150 74033441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8225938 ↔ P 74033441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 8225938 = iter 149 74033441 := by
  decide +kernel
/-- Cell 2 at j = 3570: u = 7 + 3570*8 = 28567, B = 16454674, arrivals 59/197. -/
theorem cell2_arrivals :
    iter 59 16454674 = 1 ∧ iter 197 148092065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16454674 ↔ P 148092065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 16454674 = iter 196 148092065 := by
  decide +kernel
/-- Cell 3 at j = 3570: u = 11 + 3570*16 = 57131, B = 32907538, arrivals 160/152. -/
theorem cell3_arrivals :
    iter 160 32907538 = 1 ∧ iter 152 296167841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32907538 ↔ P 296167841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 32907538 = iter 159 296167841 := by
  decide +kernel
/-- Cell 4 at j = 3570: u = 19 + 3570*32 = 114259, B = 65813266, arrivals 99/172. -/
theorem cell4_arrivals :
    iter 99 65813266 = 1 ∧ iter 172 592319393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65813266 ↔ P 592319393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65813266 ≠ iter k 592319393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3570: u = 3 + 3570*64 = 228483, B = 131606290, arrivals 227/227. -/
theorem cell5_arrivals :
    iter 227 131606290 = 1 ∧ iter 227 1184456609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131606290 ↔ P 1184456609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 1056422. -/
theorem cell5_meet : iter 45 131606290 = iter 45 1184456609 := by
  decide +kernel
/-- Cell 6 at j = 3570: u = 99 + 3570*128 = 457059, B = 263266066, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 263266066 = 1 ∧ iter 163 2369394593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263266066 ↔ P 2369394593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 18763445. -/
theorem cell6_meet : iter 26 263266066 = iter 26 2369394593 := by
  decide +kernel
/-- Cell 7 at j = 3570: u = 35 + 3570*256 = 913955, B = 526438162, arrivals 221/83. -/
theorem cell7_arrivals :
    iter 221 526438162 = 1 ∧ iter 83 4737943457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526438162 ↔ P 4737943457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 220, value 2. -/
theorem cell7_meet : iter 220 526438162 = iter 220 4737943457 := by
  decide +kernel
/-- Cell 8 at j = 3570: u = 419 + 3570*512 = 1828259, B = 1053077266, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1053077266 = 1 ∧ iter 165 9477695393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053077266 ↔ P 9477695393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 177907448. -/
theorem cell8_meet : iter 20 1053077266 = iter 20 9477695393 := by
  decide +kernel
/-- Cell 9 at j = 3570: u = 675 + 3570*1024 = 3656355, B = 2106060562, arrivals 104/166. -/
theorem cell9_arrivals :
    iter 104 2106060562 = 1 ∧ iter 166 18954545057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2106060562 ↔ P 18954545057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 2106060562 = iter 165 18954545057 := by
  decide +kernel
/-- Cell 10 at j = 3570: u = 163 + 3570*2048 = 7311523, B = 4211437330, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 4211437330 = 1 ∧ iter 105 37902935969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4211437330 ↔ P 37902935969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 84, value 2648. -/
theorem cell10_meet : iter 84 4211437330 = iter 84 37902935969 := by
  decide +kernel
/-- Cell 11 at j = 3570: u = 1187 + 3570*4096 = 14623907, B = 8423370514, arrivals 160/168. -/
theorem cell11_arrivals :
    iter 160 8423370514 = 1 ∧ iter 168 75810334625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8423370514 ↔ P 75810334625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 8423370514 = iter 167 75810334625 := by
  decide +kernel
/-- Cell 12 at j = 3570: u = 7331 + 3570*8192 = 29252771, B = 16849596178, arrivals 161/161. -/
theorem cell12_arrivals :
    iter 161 16849596178 = 1 ∧ iter 161 151646365601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16849596178 ↔ P 151646365601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 20. -/
theorem cell12_meet : iter 155 16849596178 = iter 155 151646365601 := by
  decide +kernel
/-- Cell 13 at j = 3570: u = 3235 + 3570*16384 = 58494115, B = 33692610322, arrivals 108/170. -/
theorem cell13_arrivals :
    iter 108 33692610322 = 1 ∧ iter 170 303233492897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33692610322 ↔ P 303233492897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 33692610322 = iter 169 303233492897 := by
  decide +kernel
/-- Cell 14 at j = 3570: u = 11427 + 3570*32768 = 116993187, B = 67388075794, arrivals 139/266. -/
theorem cell14_arrivals :
    iter 139 67388075794 = 1 ∧ iter 266 606492682145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67388075794 ↔ P 606492682145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67388075794 ≠ iter k 606492682145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3570: u = 27811 + 3570*131072 = 467954851, B = 269541994258, arrivals 173/211. -/
theorem cell16_arrivals :
    iter 173 269541994258 = 1 ∧ iter 211 2425877948321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269541994258 ↔ P 2425877948321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 210, value 2. -/
theorem cell16_meet : iter 210 269541994258 = iter 210 2425877948321 := by
  decide +kernel
/-- Cell 17 at j = 3570: u = 224419 + 3570*262144 = 936078499, B = 539181215506, arrivals 242/223. -/
theorem cell17_arrivals :
    iter 242 539181215506 = 1 ∧ iter 223 4852630939553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539181215506 ↔ P 4852630939553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 539181215506 ≠ iter k 4852630939553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3570: u = 93347 + 3570*524288 = 1871801507, B = 1078157668114, arrivals 232/143. -/
theorem cell18_arrivals :
    iter 232 1078157668114 = 1 ∧ iter 143 9703419013025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078157668114 ↔ P 9703419013025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1078157668114 ≠ iter k 9703419013025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3570: u = 409824419 + 3570*452984832 = 1617565674659, B = 931717828603666, arrivals 405/405. -/
theorem cell28_arrivals :
    iter 405 931717828603666 = 1 ∧ iter 405 8385460457432993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931717828603666 ↔ P 8385460457432993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 8656273541. -/
theorem cell28_meet : iter 50 931717828603666 = iter 50 8385460457432993 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3570: [4, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 65813266 ≠ iter k 592319393 ∧
    iter k 67388075794 ≠ iter k 606492682145 ∧
    iter k 539181215506 ≠ iter k 4852630939553 ∧
    iter k 1078157668114 ≠ iter k 9703419013025 :=
  ⟨cell4_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3570
