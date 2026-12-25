set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2527.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2527, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2527 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2527.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2527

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










/-- Cell 0 at j = 2527: u = 0 + 2527*2 = 5054, B = 2911186, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 2911186 = 1 ∧ iter 82 26200673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2911186 ↔ P 26200673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 664706. -/
theorem cell0_meet : iter 37 2911186 = iter 37 26200673 := by
  decide +kernel
/-- Cell 1 at j = 2527: u = 1 + 2527*4 = 10109, B = 5822866, arrivals 94/102. -/
theorem cell1_arrivals :
    iter 94 5822866 = 1 ∧ iter 102 52405793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5822866 ↔ P 52405793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 2. -/
theorem cell1_meet : iter 101 5822866 = iter 101 52405793 := by
  decide +kernel
/-- Cell 2 at j = 2527: u = 7 + 2527*8 = 20223, B = 11648530, arrivals 141/68. -/
theorem cell2_arrivals :
    iter 141 11648530 = 1 ∧ iter 68 104836769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11648530 ↔ P 104836769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11648530 ≠ iter k 104836769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2527: u = 11 + 2527*16 = 40443, B = 23295250, arrivals 96/123. -/
theorem cell3_arrivals :
    iter 96 23295250 = 1 ∧ iter 123 209657249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23295250 ↔ P 209657249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23295250 ≠ iter k 209657249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2527: u = 19 + 2527*32 = 80883, B = 46588690, arrivals 59/97. -/
theorem cell4_arrivals :
    iter 59 46588690 = 1 ∧ iter 97 419298209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46588690 ↔ P 419298209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 2. -/
theorem cell4_meet : iter 96 46588690 = iter 96 419298209 := by
  decide +kernel
/-- Cell 5 at j = 2527: u = 3 + 2527*64 = 161731, B = 93157138, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 93157138 = 1 ∧ iter 98 838414241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93157138 ↔ P 838414241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 787790. -/
theorem cell5_meet : iter 37 93157138 = iter 37 838414241 := by
  decide +kernel
/-- Cell 6 at j = 2527: u = 99 + 2527*128 = 323555, B = 186367762, arrivals 72/118. -/
theorem cell6_arrivals :
    iter 72 186367762 = 1 ∧ iter 118 1677309857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186367762 ↔ P 1677309857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 186367762 = iter 117 1677309857 := by
  decide +kernel
/-- Cell 7 at j = 2527: u = 35 + 2527*256 = 646947, B = 372641554, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 372641554 = 1 ∧ iter 146 3353773985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372641554 ↔ P 3353773985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 83939024. -/
theorem cell7_meet : iter 18 372641554 = iter 18 3353773985 := by
  decide +kernel
/-- Cell 8 at j = 2527: u = 419 + 2527*512 = 1294243, B = 745484050, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 745484050 = 1 ∧ iter 123 6709356449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745484050 ↔ P 6709356449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 10638398. -/
theorem cell8_meet : iter 41 745484050 = iter 41 6709356449 := by
  decide +kernel
/-- Cell 9 at j = 2527: u = 675 + 2527*1024 = 2588323, B = 1490874130, arrivals 102/102. -/
theorem cell9_arrivals :
    iter 102 1490874130 = 1 ∧ iter 102 13417867169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1490874130 ↔ P 13417867169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 11806364. -/
theorem cell9_meet : iter 26 1490874130 = iter 26 13417867169 := by
  decide +kernel
/-- Cell 10 at j = 2527: u = 163 + 2527*2048 = 5175459, B = 2981064466, arrivals 214/149. -/
theorem cell10_arrivals :
    iter 214 2981064466 = 1 ∧ iter 149 26829580193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2981064466 ↔ P 26829580193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2981064466 ≠ iter k 26829580193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2527: u = 1187 + 2527*4096 = 10351779, B = 5962624786, arrivals 112/188. -/
theorem cell11_arrivals :
    iter 112 5962624786 = 1 ∧ iter 188 53663623073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5962624786 ↔ P 53663623073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 5962624786 = iter 187 53663623073 := by
  decide +kernel
/-- Cell 12 at j = 2527: u = 7331 + 2527*8192 = 20708515, B = 11928104722, arrivals 254/254. -/
theorem cell12_arrivals :
    iter 254 11928104722 = 1 ∧ iter 254 107352942497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11928104722 ↔ P 107352942497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 35138. -/
theorem cell12_meet : iter 142 11928104722 = iter 142 107352942497 := by
  decide +kernel
/-- Cell 13 at j = 2527: u = 3235 + 2527*16384 = 41405603, B = 23849627410, arrivals 106/152. -/
theorem cell13_arrivals :
    iter 106 23849627410 = 1 ∧ iter 152 214646646689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23849627410 ↔ P 214646646689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 2. -/
theorem cell13_meet : iter 151 23849627410 = iter 151 214646646689 := by
  decide +kernel
/-- Cell 14 at j = 2527: u = 11427 + 2527*32768 = 82816163, B = 47702109970, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 47702109970 = 1 ∧ iter 134 429318989729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47702109970 ↔ P 429318989729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 98, value 12008. -/
theorem cell14_meet : iter 98 47702109970 = iter 98 429318989729 := by
  decide +kernel
/-- Cell 16 at j = 2527: u = 27811 + 2527*131072 = 331246755, B = 190798130962, arrivals 109/258. -/
theorem cell16_arrivals :
    iter 109 190798130962 = 1 ∧ iter 258 1717183178657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190798130962 ↔ P 1717183178657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 190798130962 ≠ iter k 1717183178657 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2527: u = 224419 + 2527*262144 = 662662307, B = 381693488914, arrivals 240/137. -/
theorem cell17_arrivals :
    iter 240 381693488914 = 1 ∧ iter 137 3435241400225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381693488914 ↔ P 3435241400225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 381693488914 ≠ iter k 3435241400225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2527: u = 93347 + 2527*524288 = 1324969123, B = 763182214930, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 763182214930 = 1 ∧ iter 138 6868639934369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763182214930 ↔ P 6868639934369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 102, value 12008. -/
theorem cell18_meet : iter 102 763182214930 = iter 102 6868639934369 := by
  decide +kernel
/-- Cell 28 at j = 2527: u = 409824419 + 2527*452984832 = 1145102494883, B = 659579037052690, arrivals 292/246. -/
theorem cell28_arrivals :
    iter 292 659579037052690 = 1 ∧ iter 246 5936211333474209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659579037052690 ↔ P 5936211333474209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 659579037052690 = iter 291 5936211333474209 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2527: [2, 3, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11648530 ≠ iter k 104836769 ∧
    iter k 23295250 ≠ iter k 209657249 ∧
    iter k 2981064466 ≠ iter k 26829580193 ∧
    iter k 190798130962 ≠ iter k 1717183178657 ∧
    iter k 381693488914 ≠ iter k 3435241400225 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2527
