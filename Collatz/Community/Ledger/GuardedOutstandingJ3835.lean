set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3835.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3835, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3835 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3835.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3835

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










/-- Cell 0 at j = 3835: u = 0 + 3835*2 = 7670, B = 4418002, arrivals 100/54. -/
theorem cell0_arrivals :
    iter 100 4418002 = 1 ∧ iter 54 39762017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4418002 ↔ P 39762017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 4418002 = iter 99 39762017 := by
  decide +kernel
/-- Cell 1 at j = 3835: u = 1 + 3835*4 = 15341, B = 8836498, arrivals 120/101. -/
theorem cell1_arrivals :
    iter 120 8836498 = 1 ∧ iter 101 79528481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8836498 ↔ P 79528481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8836498 ≠ iter k 79528481 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3835: u = 7 + 3835*8 = 30687, B = 17675794, arrivals 159/102. -/
theorem cell2_arrivals :
    iter 159 17675794 = 1 ∧ iter 102 159082145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17675794 ↔ P 159082145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17675794 ≠ iter k 159082145 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3835: u = 11 + 3835*16 = 61371, B = 35349778, arrivals 122/187. -/
theorem cell3_arrivals :
    iter 122 35349778 = 1 ∧ iter 187 318148001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35349778 ↔ P 318148001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35349778 ≠ iter k 318148001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3835: u = 19 + 3835*32 = 122739, B = 70697746, arrivals 104/104. -/
theorem cell4_arrivals :
    iter 104 70697746 = 1 ∧ iter 104 636279713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70697746 ↔ P 636279713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 38. -/
theorem cell4_meet : iter 89 70697746 = iter 89 636279713 := by
  decide +kernel
/-- Cell 5 at j = 3835: u = 3 + 3835*64 = 245443, B = 141375250, arrivals 132/143. -/
theorem cell5_arrivals :
    iter 132 141375250 = 1 ∧ iter 143 1272377249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141375250 ↔ P 1272377249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 141375250 ≠ iter k 1272377249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3835: u = 99 + 3835*128 = 490979, B = 282803986, arrivals 255/190. -/
theorem cell6_arrivals :
    iter 255 282803986 = 1 ∧ iter 190 2545235873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282803986 ↔ P 2545235873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 282803986 ≠ iter k 2545235873 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3835: u = 35 + 3835*256 = 981795, B = 565514002, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 565514002 = 1 ∧ iter 72 5089626017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565514002 ↔ P 5089626017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 429922100. -/
theorem cell7_meet : iter 21 565514002 = iter 21 5089626017 := by
  decide +kernel
/-- Cell 8 at j = 3835: u = 419 + 3835*512 = 1963939, B = 1131228946, arrivals 138/165. -/
theorem cell8_arrivals :
    iter 138 1131228946 = 1 ∧ iter 165 10181060513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131228946 ↔ P 10181060513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1131228946 ≠ iter k 10181060513 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3835: u = 675 + 3835*1024 = 3927715, B = 2262363922, arrivals 128/212. -/
theorem cell9_arrivals :
    iter 128 2262363922 = 1 ∧ iter 212 20361275297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2262363922 ↔ P 20361275297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2262363922 = iter 211 20361275297 := by
  decide +kernel
/-- Cell 10 at j = 3835: u = 163 + 3835*2048 = 7854243, B = 4524044050, arrivals 140/64. -/
theorem cell10_arrivals :
    iter 140 4524044050 = 1 ∧ iter 64 40716396449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4524044050 ↔ P 40716396449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4524044050 = iter 139 40716396449 := by
  decide +kernel
/-- Cell 11 at j = 3835: u = 1187 + 3835*4096 = 15709347, B = 9048583954, arrivals 214/138. -/
theorem cell11_arrivals :
    iter 214 9048583954 = 1 ∧ iter 138 81437255585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9048583954 ↔ P 81437255585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 9048583954 = iter 213 81437255585 := by
  decide +kernel
/-- Cell 12 at j = 3835: u = 7331 + 3835*8192 = 31423651, B = 18100023058, arrivals 196/142. -/
theorem cell12_arrivals :
    iter 196 18100023058 = 1 ∧ iter 142 162900207521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18100023058 ↔ P 162900207521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 18100023058 = iter 195 162900207521 := by
  decide +kernel
/-- Cell 13 at j = 3835: u = 3235 + 3835*16384 = 62835875, B = 36193464082, arrivals 140/140. -/
theorem cell13_arrivals :
    iter 140 36193464082 = 1 ∧ iter 140 325741176737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36193464082 ↔ P 325741176737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 114777146. -/
theorem cell13_meet : iter 40 36193464082 = iter 40 325741176737 := by
  decide +kernel
/-- Cell 14 at j = 3835: u = 11427 + 3835*32768 = 125676707, B = 72389783314, arrivals 171/141. -/
theorem cell14_arrivals :
    iter 171 72389783314 = 1 ∧ iter 141 651508049825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72389783314 ↔ P 651508049825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 72389783314 = iter 170 651508049825 := by
  decide +kernel
/-- Cell 16 at j = 3835: u = 27811 + 3835*131072 = 502688931, B = 289548824338, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 289548824338 = 1 ∧ iter 154 2605939419041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289548824338 ↔ P 2605939419041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 573240656. -/
theorem cell16_meet : iter 28 289548824338 = iter 28 2605939419041 := by
  decide +kernel
/-- Cell 17 at j = 3835: u = 224419 + 3835*262144 = 1005546659, B = 579194875666, arrivals 117/117. -/
theorem cell17_arrivals :
    iter 117 579194875666 = 1 ∧ iter 117 5212753880993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579194875666 ↔ P 5212753880993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 63, value 1436582. -/
theorem cell17_meet : iter 63 579194875666 = iter 63 5212753880993 := by
  decide +kernel
/-- Cell 18 at j = 3835: u = 93347 + 3835*524288 = 2010737827, B = 1158184988434, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 1158184988434 = 1 ∧ iter 118 10423664895905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158184988434 ↔ P 10423664895905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 17003936. -/
theorem cell18_meet : iter 43 1158184988434 = iter 43 10423664895905 := by
  decide +kernel
/-- Cell 28 at j = 3835: u = 409824419 + 3835*452984832 = 1737606655139, B = 1000861433360146, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 1000861433360146 = 1 ∧ iter 218 9007752900241313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000861433360146 ↔ P 9007752900241313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 238314568988. -/
theorem cell28_meet : iter 58 1000861433360146 = iter 58 9007752900241313 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3835: [1, 2, 3, 5, 6, 8]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8836498 ≠ iter k 79528481 ∧
    iter k 17675794 ≠ iter k 159082145 ∧
    iter k 35349778 ≠ iter k 318148001 ∧
    iter k 141375250 ≠ iter k 1272377249 ∧
    iter k 282803986 ≠ iter k 2545235873 ∧
    iter k 1131228946 ≠ iter k 10181060513 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k⟩

end GuardedOutstandingJ3835
