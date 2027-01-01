set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4199.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4199, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4199 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4199.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4199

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










/-- Cell 0 at j = 4199: u = 0 + 4199*2 = 8398, B = 4837330, arrivals 146/127. -/
theorem cell0_arrivals :
    iter 146 4837330 = 1 ∧ iter 127 43535969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4837330 ↔ P 43535969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4837330 ≠ iter k 43535969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4199: u = 1 + 4199*4 = 16797, B = 9675154, arrivals 52/239. -/
theorem cell1_arrivals :
    iter 52 9675154 = 1 ∧ iter 239 87076385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9675154 ↔ P 87076385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9675154 ≠ iter k 87076385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4199: u = 7 + 4199*8 = 33599, B = 19353106, arrivals 118/213. -/
theorem cell2_arrivals :
    iter 118 19353106 = 1 ∧ iter 213 174177953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19353106 ↔ P 174177953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19353106 ≠ iter k 174177953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4199: u = 11 + 4199*16 = 67195, B = 38704402, arrivals 130/138. -/
theorem cell3_arrivals :
    iter 130 38704402 = 1 ∧ iter 138 348339617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38704402 ↔ P 348339617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 38704402 = iter 137 348339617 := by
  decide +kernel
/-- Cell 4 at j = 4199: u = 19 + 4199*32 = 134387, B = 77406994, arrivals 131/166. -/
theorem cell4_arrivals :
    iter 131 77406994 = 1 ∧ iter 166 696662945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77406994 ↔ P 696662945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 77406994 ≠ iter k 696662945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4199: u = 3 + 4199*64 = 268739, B = 154793746, arrivals 86/178. -/
theorem cell5_arrivals :
    iter 86 154793746 = 1 ∧ iter 178 1393143713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154793746 ↔ P 1393143713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 154793746 = iter 177 1393143713 := by
  decide +kernel
/-- Cell 6 at j = 4199: u = 99 + 4199*128 = 537571, B = 309640978, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 309640978 = 1 ∧ iter 122 2786768801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309640978 ↔ P 2786768801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 112, value 11. -/
theorem cell6_meet : iter 112 309640978 = iter 112 2786768801 := by
  decide +kernel
/-- Cell 7 at j = 4199: u = 35 + 4199*256 = 1074979, B = 619187986, arrivals 88/161. -/
theorem cell7_arrivals :
    iter 88 619187986 = 1 ∧ iter 161 5572691873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619187986 ↔ P 5572691873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 619187986 ≠ iter k 5572691873 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4199: u = 419 + 4199*512 = 2150307, B = 1238576914, arrivals 135/181. -/
theorem cell8_arrivals :
    iter 135 1238576914 = 1 ∧ iter 181 11147192225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1238576914 ↔ P 11147192225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 1238576914 = iter 180 11147192225 := by
  decide +kernel
/-- Cell 9 at j = 4199: u = 675 + 4199*1024 = 4300451, B = 2477059858, arrivals 163/201. -/
theorem cell9_arrivals :
    iter 163 2477059858 = 1 ∧ iter 201 22293538721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2477059858 ↔ P 22293538721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2477059858 = iter 200 22293538721 := by
  decide +kernel
/-- Cell 10 at j = 4199: u = 163 + 4199*2048 = 8599715, B = 4953435922, arrivals 164/172. -/
theorem cell10_arrivals :
    iter 164 4953435922 = 1 ∧ iter 172 44580923297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4953435922 ↔ P 44580923297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 4953435922 = iter 171 44580923297 := by
  decide +kernel
/-- Cell 11 at j = 4199: u = 1187 + 4199*4096 = 17200291, B = 9907367698, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 9907367698 = 1 ∧ iter 138 89166309281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9907367698 ↔ P 89166309281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 3927296. -/
theorem cell11_meet : iter 43 9907367698 = iter 43 89166309281 := by
  decide +kernel
/-- Cell 12 at j = 4199: u = 7331 + 4199*8192 = 34405539, B = 19817590546, arrivals 128/212. -/
theorem cell12_arrivals :
    iter 128 19817590546 = 1 ∧ iter 212 178358314913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19817590546 ↔ P 178358314913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 211, value 2. -/
theorem cell12_meet : iter 211 19817590546 = iter 211 178358314913 := by
  decide +kernel
/-- Cell 13 at j = 4199: u = 3235 + 4199*16384 = 68799651, B = 39628599058, arrivals 110/148. -/
theorem cell13_arrivals :
    iter 110 39628599058 = 1 ∧ iter 148 356657391521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39628599058 ↔ P 356657391521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 147, value 2. -/
theorem cell13_meet : iter 147 39628599058 = iter 147 356657391521 := by
  decide +kernel
/-- Cell 14 at j = 4199: u = 11427 + 4199*32768 = 137604259, B = 79260053266, arrivals 168/176. -/
theorem cell14_arrivals :
    iter 168 79260053266 = 1 ∧ iter 176 713340479393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79260053266 ↔ P 713340479393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 79260053266 = iter 175 713340479393 := by
  decide +kernel
/-- Cell 16 at j = 4199: u = 27811 + 4199*131072 = 550399139, B = 317029904146, arrivals 189/170. -/
theorem cell16_arrivals :
    iter 189 317029904146 = 1 ∧ iter 170 2853269137313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317029904146 ↔ P 2853269137313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 317029904146 ≠ iter k 2853269137313 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4199: u = 224419 + 4199*262144 = 1100967075, B = 634157035282, arrivals 133/236. -/
theorem cell17_arrivals :
    iter 133 634157035282 = 1 ∧ iter 236 5707413317537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634157035282 ↔ P 5707413317537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 634157035282 ≠ iter k 5707413317537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4199: u = 93347 + 4199*524288 = 2201578659, B = 1268109307666, arrivals 210/210. -/
theorem cell18_arrivals :
    iter 210 1268109307666 = 1 ∧ iter 210 11412983768993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1268109307666 ↔ P 11412983768993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 100, value 79796. -/
theorem cell18_meet : iter 100 1268109307666 = iter 100 11412983768993 := by
  decide +kernel
/-- Cell 28 at j = 4199: u = 409824419 + 4199*452984832 = 1902493133987, B = 1095836045176594, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 1095836045176594 = 1 ∧ iter 177 9862524406589345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095836045176594 ↔ P 9862524406589345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 5090520044. -/
theorem cell28_meet : iter 51 1095836045176594 = iter 51 9862524406589345 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4199: [0, 1, 2, 4, 7, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4837330 ≠ iter k 43535969 ∧
    iter k 9675154 ≠ iter k 87076385 ∧
    iter k 19353106 ≠ iter k 174177953 ∧
    iter k 77406994 ≠ iter k 696662945 ∧
    iter k 619187986 ≠ iter k 5572691873 ∧
    iter k 317029904146 ≠ iter k 2853269137313 ∧
    iter k 634157035282 ≠ iter k 5707413317537 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4199
