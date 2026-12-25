set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1658.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1658, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1658 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1658.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1658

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










/-- Cell 0 at j = 1658: u = 0 + 1658*2 = 3316, B = 1910098, arrivals 159/219. -/
theorem cell0_arrivals :
    iter 159 1910098 = 1 ∧ iter 219 17190881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1910098 ↔ P 17190881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 218, value 2. -/
theorem cell0_meet : iter 218 1910098 = iter 218 17190881 := by
  decide +kernel
/-- Cell 1 at j = 1658: u = 1 + 1658*4 = 6633, B = 3820690, arrivals 133/160. -/
theorem cell1_arrivals :
    iter 133 3820690 = 1 ∧ iter 160 34386209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3820690 ↔ P 34386209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3820690 ≠ iter k 34386209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1658: u = 7 + 1658*8 = 13271, B = 7644178, arrivals 115/88. -/
theorem cell2_arrivals :
    iter 115 7644178 = 1 ∧ iter 88 68797601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7644178 ↔ P 68797601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7644178 ≠ iter k 68797601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1658: u = 11 + 1658*16 = 26539, B = 15286546, arrivals 135/170. -/
theorem cell3_arrivals :
    iter 135 15286546 = 1 ∧ iter 170 137578913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15286546 ↔ P 137578913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15286546 ≠ iter k 137578913 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1658: u = 19 + 1658*32 = 53075, B = 30571282, arrivals 163/144. -/
theorem cell4_arrivals :
    iter 163 30571282 = 1 ∧ iter 144 275141537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30571282 ↔ P 275141537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30571282 ≠ iter k 275141537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1658: u = 3 + 1658*64 = 106115, B = 61122322, arrivals 145/183. -/
theorem cell5_arrivals :
    iter 145 61122322 = 1 ∧ iter 183 550100897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61122322 ↔ P 550100897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 182, value 2. -/
theorem cell5_meet : iter 182 61122322 = iter 182 550100897 := by
  decide +kernel
/-- Cell 6 at j = 1658: u = 99 + 1658*128 = 212323, B = 122298130, arrivals 165/173. -/
theorem cell6_arrivals :
    iter 165 122298130 = 1 ∧ iter 173 1100683169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122298130 ↔ P 1100683169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 172, value 2. -/
theorem cell6_meet : iter 172 122298130 = iter 172 1100683169 := by
  decide +kernel
/-- Cell 7 at j = 1658: u = 35 + 1658*256 = 424483, B = 244502290, arrivals 204/93. -/
theorem cell7_arrivals :
    iter 204 244502290 = 1 ∧ iter 93 2200520609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244502290 ↔ P 2200520609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 244502290 ≠ iter k 2200520609 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1658: u = 419 + 1658*512 = 849315, B = 489205522, arrivals 167/167. -/
theorem cell8_arrivals :
    iter 167 489205522 = 1 ∧ iter 167 4402849697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489205522 ↔ P 4402849697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 185954960. -/
theorem cell8_meet : iter 22 489205522 = iter 22 4402849697 := by
  decide +kernel
/-- Cell 9 at j = 1658: u = 675 + 1658*1024 = 1698467, B = 978317074, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 978317074 = 1 ∧ iter 111 8804853665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978317074 ↔ P 8804853665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 22061873. -/
theorem cell9_meet : iter 34 978317074 = iter 34 8804853665 := by
  decide +kernel
/-- Cell 10 at j = 1658: u = 163 + 1658*2048 = 3395747, B = 1955950354, arrivals 123/207. -/
theorem cell10_arrivals :
    iter 123 1955950354 = 1 ∧ iter 207 17603553185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1955950354 ↔ P 17603553185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 206, value 2. -/
theorem cell10_meet : iter 206 1955950354 = iter 206 17603553185 := by
  decide +kernel
/-- Cell 11 at j = 1658: u = 1187 + 1658*4096 = 6792355, B = 3912396562, arrivals 170/208. -/
theorem cell11_arrivals :
    iter 170 3912396562 = 1 ∧ iter 208 35211569057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3912396562 ↔ P 35211569057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 207, value 2. -/
theorem cell11_meet : iter 207 3912396562 = iter 207 35211569057 := by
  decide +kernel
/-- Cell 12 at j = 1658: u = 7331 + 1658*8192 = 13589667, B = 7827648274, arrivals 106/98. -/
theorem cell12_arrivals :
    iter 106 7827648274 = 1 ∧ iter 98 70448834465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7827648274 ↔ P 70448834465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 105, value 2. -/
theorem cell12_meet : iter 105 7827648274 = iter 105 70448834465 := by
  decide +kernel
/-- Cell 13 at j = 1658: u = 3235 + 1658*16384 = 27167907, B = 15648714514, arrivals 153/210. -/
theorem cell13_arrivals :
    iter 153 15648714514 = 1 ∧ iter 210 140838430625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15648714514 ↔ P 140838430625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15648714514 ≠ iter k 140838430625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1658: u = 11427 + 1658*32768 = 54340771, B = 31300284178, arrivals 173/154. -/
theorem cell14_arrivals :
    iter 173 31300284178 = 1 ∧ iter 154 281702557601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31300284178 ↔ P 281702557601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31300284178 ≠ iter k 281702557601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1658: u = 27811 + 1658*131072 = 217345187, B = 125190827794, arrivals 129/183. -/
theorem cell16_arrivals :
    iter 129 125190827794 = 1 ∧ iter 183 1126717450145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125190827794 ↔ P 1126717450145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 125190827794 = iter 182 1126717450145 := by
  decide +kernel
/-- Cell 17 at j = 1658: u = 224419 + 1658*262144 = 434859171, B = 250478882578, arrivals 176/176. -/
theorem cell17_arrivals :
    iter 176 250478882578 = 1 ∧ iter 176 2254309943201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250478882578 ↔ P 2254309943201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 63, value 1863794. -/
theorem cell17_meet : iter 63 250478882578 = iter 63 2254309943201 := by
  decide +kernel
/-- Cell 18 at j = 1658: u = 93347 + 1658*524288 = 869362851, B = 500753002258, arrivals 158/158. -/
theorem cell18_arrivals :
    iter 158 500753002258 = 1 ∧ iter 158 4506777020321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500753002258 ↔ P 4506777020321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 140, value 101. -/
theorem cell18_meet : iter 140 500753002258 = iter 140 4506777020321 := by
  decide +kernel
/-- Cell 28 at j = 1658: u = 409824419 + 1658*452984832 = 751458675875, B = 432840197304082, arrivals 242/190. -/
theorem cell28_arrivals :
    iter 242 432840197304082 = 1 ∧ iter 190 3895561775736737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432840197304082 ↔ P 3895561775736737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 432840197304082 = iter 241 3895561775736737 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1658: [1, 2, 3, 4, 7, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3820690 ≠ iter k 34386209 ∧
    iter k 7644178 ≠ iter k 68797601 ∧
    iter k 15286546 ≠ iter k 137578913 ∧
    iter k 30571282 ≠ iter k 275141537 ∧
    iter k 244502290 ≠ iter k 2200520609 ∧
    iter k 15648714514 ≠ iter k 140838430625 ∧
    iter k 31300284178 ≠ iter k 281702557601 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1658
