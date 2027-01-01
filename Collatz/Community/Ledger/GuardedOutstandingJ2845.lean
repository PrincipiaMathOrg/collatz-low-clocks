set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2845.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2845, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2845 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2845.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2845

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










/-- Cell 0 at j = 2845: u = 0 + 2845*2 = 5690, B = 3277522, arrivals 112/112. -/
theorem cell0_arrivals :
    iter 112 3277522 = 1 ∧ iter 112 29497697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3277522 ↔ P 29497697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 98, value 602. -/
theorem cell0_meet : iter 98 3277522 = iter 98 29497697 := by
  decide +kernel
/-- Cell 1 at j = 2845: u = 1 + 2845*4 = 11381, B = 6555538, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 6555538 = 1 ∧ iter 118 58999841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6555538 ↔ P 58999841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 20. -/
theorem cell1_meet : iter 112 6555538 = iter 112 58999841 := by
  decide +kernel
/-- Cell 2 at j = 2845: u = 7 + 2845*8 = 22767, B = 13113874, arrivals 119/184. -/
theorem cell2_arrivals :
    iter 119 13113874 = 1 ∧ iter 184 118024865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13113874 ↔ P 118024865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13113874 ≠ iter k 118024865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2845: u = 11 + 2845*16 = 45531, B = 26225938, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 26225938 = 1 ∧ iter 101 236033441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26225938 ↔ P 236033441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 1401878. -/
theorem cell3_meet : iter 28 26225938 = iter 28 236033441 := by
  decide +kernel
/-- Cell 4 at j = 2845: u = 19 + 2845*32 = 91059, B = 52450066, arrivals 132/178. -/
theorem cell4_arrivals :
    iter 132 52450066 = 1 ∧ iter 178 472050593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52450066 ↔ P 472050593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 52450066 = iter 177 472050593 := by
  decide +kernel
/-- Cell 5 at j = 2845: u = 3 + 2845*64 = 182083, B = 104879890, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 104879890 = 1 ∧ iter 149 943919009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104879890 ↔ P 943919009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 14190779. -/
theorem cell5_meet : iter 33 104879890 = iter 33 943919009 := by
  decide +kernel
/-- Cell 6 at j = 2845: u = 99 + 2845*128 = 364259, B = 209813266, arrivals 123/142. -/
theorem cell6_arrivals :
    iter 123 209813266 = 1 ∧ iter 142 1888319393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209813266 ↔ P 1888319393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 209813266 ≠ iter k 1888319393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2845: u = 35 + 2845*256 = 728355, B = 419532562, arrivals 189/105. -/
theorem cell7_arrivals :
    iter 189 419532562 = 1 ∧ iter 105 3775793057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419532562 ↔ P 3775793057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 188, value 2. -/
theorem cell7_meet : iter 188 419532562 = iter 188 3775793057 := by
  decide +kernel
/-- Cell 8 at j = 2845: u = 419 + 2845*512 = 1457059, B = 839266066, arrivals 144/182. -/
theorem cell8_arrivals :
    iter 144 839266066 = 1 ∧ iter 182 7553394593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839266066 ↔ P 7553394593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 2. -/
theorem cell8_meet : iter 181 839266066 = iter 181 7553394593 := by
  decide +kernel
/-- Cell 9 at j = 2845: u = 675 + 2845*1024 = 2913955, B = 1678438162, arrivals 145/137. -/
theorem cell9_arrivals :
    iter 145 1678438162 = 1 ∧ iter 137 15105943457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1678438162 ↔ P 15105943457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 1678438162 = iter 144 15105943457 := by
  decide +kernel
/-- Cell 10 at j = 2845: u = 163 + 2845*2048 = 5826723, B = 3356192530, arrivals 146/222. -/
theorem cell10_arrivals :
    iter 146 3356192530 = 1 ∧ iter 222 30205732769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3356192530 ↔ P 30205732769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3356192530 = iter 221 30205732769 := by
  decide +kernel
/-- Cell 11 at j = 2845: u = 1187 + 2845*4096 = 11654307, B = 6712880914, arrivals 128/193. -/
theorem cell11_arrivals :
    iter 128 6712880914 = 1 ∧ iter 193 60415928225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6712880914 ↔ P 60415928225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6712880914 ≠ iter k 60415928225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2845: u = 7331 + 2845*8192 = 23313571, B = 13428616978, arrivals 194/224. -/
theorem cell12_arrivals :
    iter 194 13428616978 = 1 ∧ iter 224 120857552801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13428616978 ↔ P 120857552801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 13428616978 = iter 223 120857552801 := by
  decide +kernel
/-- Cell 13 at j = 2845: u = 3235 + 2845*16384 = 46615715, B = 26850651922, arrivals 195/252. -/
theorem cell13_arrivals :
    iter 195 26850651922 = 1 ∧ iter 252 241655867297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26850651922 ↔ P 241655867297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26850651922 ≠ iter k 241655867297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2845: u = 11427 + 2845*32768 = 93236387, B = 53704158994, arrivals 299/188. -/
theorem cell14_arrivals :
    iter 299 53704158994 = 1 ∧ iter 188 483337430945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53704158994 ↔ P 483337430945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53704158994 ≠ iter k 483337430945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2845: u = 27811 + 2845*131072 = 372927651, B = 214806327058, arrivals 133/171. -/
theorem cell16_arrivals :
    iter 133 214806327058 = 1 ∧ iter 171 1933256943521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214806327058 ↔ P 1933256943521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 214806327058 = iter 170 1933256943521 := by
  decide +kernel
/-- Cell 17 at j = 2845: u = 224419 + 2845*262144 = 746024099, B = 429709881106, arrivals 199/145. -/
theorem cell17_arrivals :
    iter 199 429709881106 = 1 ∧ iter 145 3867388929953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429709881106 ↔ P 3867388929953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 429709881106 = iter 198 3867388929953 := by
  decide +kernel
/-- Cell 18 at j = 2845: u = 93347 + 2845*524288 = 1491692707, B = 859214999314, arrivals 162/303. -/
theorem cell18_arrivals :
    iter 162 859214999314 = 1 ∧ iter 303 7732934993825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 859214999314 ↔ P 7732934993825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 859214999314 ≠ iter k 7732934993825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2845: u = 409824419 + 2845*452984832 = 1289151671459, B = 742551362760466, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 742551362760466 = 1 ∧ iter 216 6682962264844193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742551362760466 ↔ P 6682962264844193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 5525265602. -/
theorem cell28_meet : iter 63 742551362760466 = iter 63 6682962264844193 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2845: [2, 6, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13113874 ≠ iter k 118024865 ∧
    iter k 209813266 ≠ iter k 1888319393 ∧
    iter k 6712880914 ≠ iter k 60415928225 ∧
    iter k 26850651922 ≠ iter k 241655867297 ∧
    iter k 53704158994 ≠ iter k 483337430945 ∧
    iter k 859214999314 ≠ iter k 7732934993825 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2845
