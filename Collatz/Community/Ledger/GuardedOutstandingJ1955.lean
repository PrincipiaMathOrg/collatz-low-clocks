set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1955.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1955, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1955 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1955.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1955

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










/-- Cell 0 at j = 1955: u = 0 + 1955*2 = 3910, B = 2252242, arrivals 164/91. -/
theorem cell0_arrivals :
    iter 164 2252242 = 1 ∧ iter 91 20270177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2252242 ↔ P 20270177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2252242 ≠ iter k 20270177 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1955: u = 1 + 1955*4 = 7821, B = 4504978, arrivals 127/127. -/
theorem cell1_arrivals :
    iter 127 4504978 = 1 ∧ iter 127 40544801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4504978 ↔ P 40544801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 514307. -/
theorem cell1_meet : iter 38 4504978 = iter 38 40544801 := by
  decide +kernel
/-- Cell 2 at j = 1955: u = 7 + 1955*8 = 15647, B = 9012754, arrivals 109/147. -/
theorem cell2_arrivals :
    iter 109 9012754 = 1 ∧ iter 147 81114785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9012754 ↔ P 81114785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 9012754 = iter 146 81114785 := by
  decide +kernel
/-- Cell 3 at j = 1955: u = 11 + 1955*16 = 31291, B = 18023698, arrivals 67/113. -/
theorem cell3_arrivals :
    iter 67 18023698 = 1 ∧ iter 113 162213281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18023698 ↔ P 162213281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 112, value 2. -/
theorem cell3_meet : iter 112 18023698 = iter 112 162213281 := by
  decide +kernel
/-- Cell 4 at j = 1955: u = 19 + 1955*32 = 62579, B = 36045586, arrivals 68/79. -/
theorem cell4_arrivals :
    iter 68 36045586 = 1 ∧ iter 79 324410273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36045586 ↔ P 324410273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36045586 ≠ iter k 324410273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1955: u = 3 + 1955*64 = 125123, B = 72070930, arrivals 169/169. -/
theorem cell5_arrivals :
    iter 169 72070930 = 1 ∧ iter 169 648638369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72070930 ↔ P 648638369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 7313672. -/
theorem cell5_meet : iter 35 72070930 = iter 35 648638369 := by
  decide +kernel
/-- Cell 6 at j = 1955: u = 99 + 1955*128 = 250339, B = 144195346, arrivals 170/132. -/
theorem cell6_arrivals :
    iter 170 144195346 = 1 ∧ iter 132 1297758113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144195346 ↔ P 1297758113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 169, value 2. -/
theorem cell6_meet : iter 169 144195346 = iter 169 1297758113 := by
  decide +kernel
/-- Cell 7 at j = 1955: u = 35 + 1955*256 = 500515, B = 288296722, arrivals 152/171. -/
theorem cell7_arrivals :
    iter 152 288296722 = 1 ∧ iter 171 2594670497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288296722 ↔ P 2594670497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 288296722 ≠ iter k 2594670497 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1955: u = 419 + 1955*512 = 1001379, B = 576794386, arrivals 107/172. -/
theorem cell8_arrivals :
    iter 107 576794386 = 1 ∧ iter 172 5191149473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576794386 ↔ P 5191149473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 576794386 ≠ iter k 5191149473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1955: u = 675 + 1955*1024 = 2002595, B = 1153494802, arrivals 73/116. -/
theorem cell9_arrivals :
    iter 73 1153494802 = 1 ∧ iter 116 10381453217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153494802 ↔ P 10381453217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1153494802 ≠ iter k 10381453217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1955: u = 163 + 1955*2048 = 4004003, B = 2306305810, arrivals 174/174. -/
theorem cell10_arrivals :
    iter 174 2306305810 = 1 ∧ iter 174 20756752289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2306305810 ↔ P 20756752289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 108, value 47. -/
theorem cell10_meet : iter 108 2306305810 = iter 108 20756752289 := by
  decide +kernel
/-- Cell 11 at j = 1955: u = 1187 + 1955*4096 = 8008867, B = 4613107474, arrivals 167/156. -/
theorem cell11_arrivals :
    iter 167 4613107474 = 1 ∧ iter 156 41517967265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4613107474 ↔ P 41517967265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4613107474 ≠ iter k 41517967265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1955: u = 7331 + 1955*8192 = 16022691, B = 9229070098, arrivals 233/138. -/
theorem cell12_arrivals :
    iter 233 9229070098 = 1 ∧ iter 138 83061630881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9229070098 ↔ P 83061630881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9229070098 ≠ iter k 83061630881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1955: u = 3235 + 1955*16384 = 32033955, B = 18451558162, arrivals 177/188. -/
theorem cell13_arrivals :
    iter 177 18451558162 = 1 ∧ iter 188 166064023457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18451558162 ↔ P 166064023457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18451558162 ≠ iter k 166064023457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1955: u = 11427 + 1955*32768 = 64072867, B = 36905971474, arrivals 140/140. -/
theorem cell14_arrivals :
    iter 140 36905971474 = 1 ∧ iter 140 332153743265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36905971474 ↔ P 332153743265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 80, value 4583. -/
theorem cell14_meet : iter 80 36905971474 = iter 80 332153743265 := by
  decide +kernel
/-- Cell 16 at j = 1955: u = 27811 + 1955*131072 = 256273571, B = 147613576978, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 147613576978 = 1 ∧ iter 161 1328522192801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147613576978 ↔ P 1328522192801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 438361841. -/
theorem cell16_meet : iter 29 147613576978 = iter 29 1328522192801 := by
  decide +kernel
/-- Cell 17 at j = 1955: u = 224419 + 1955*262144 = 512715939, B = 295324380946, arrivals 143/189. -/
theorem cell17_arrivals :
    iter 143 295324380946 = 1 ∧ iter 189 2657919428513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295324380946 ↔ P 2657919428513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 188, value 2. -/
theorem cell17_meet : iter 188 295324380946 = iter 188 2657919428513 := by
  decide +kernel
/-- Cell 18 at j = 1955: u = 93347 + 1955*524288 = 1025076387, B = 590443998994, arrivals 182/163. -/
theorem cell18_arrivals :
    iter 182 590443998994 = 1 ∧ iter 163 5313995990945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590443998994 ↔ P 5313995990945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 590443998994 ≠ iter k 5313995990945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1955: u = 409824419 + 1955*452984832 = 885995170979, B = 510333218483986, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 510333218483986 = 1 ∧ iter 195 4592998966355873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510333218483986 ↔ P 4592998966355873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 75861318530. -/
theorem cell28_meet : iter 46 510333218483986 = iter 46 4592998966355873 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1955: [0, 4, 7, 8, 9, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2252242 ≠ iter k 20270177 ∧
    iter k 36045586 ≠ iter k 324410273 ∧
    iter k 288296722 ≠ iter k 2594670497 ∧
    iter k 576794386 ≠ iter k 5191149473 ∧
    iter k 1153494802 ≠ iter k 10381453217 ∧
    iter k 4613107474 ≠ iter k 41517967265 ∧
    iter k 9229070098 ≠ iter k 83061630881 ∧
    iter k 18451558162 ≠ iter k 166064023457 ∧
    iter k 590443998994 ≠ iter k 5313995990945 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1955
