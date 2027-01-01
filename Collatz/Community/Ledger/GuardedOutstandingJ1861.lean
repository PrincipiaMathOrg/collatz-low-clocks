set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1861.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1861, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1861 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1861.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1861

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










/-- Cell 0 at j = 1861: u = 0 + 1861*2 = 3722, B = 2143954, arrivals 118/91. -/
theorem cell0_arrivals :
    iter 118 2143954 = 1 ∧ iter 91 19295585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2143954 ↔ P 19295585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2143954 ≠ iter k 19295585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1861: u = 1 + 1861*4 = 7445, B = 4288402, arrivals 92/176. -/
theorem cell1_arrivals :
    iter 92 4288402 = 1 ∧ iter 176 38595617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4288402 ↔ P 38595617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 175, value 2. -/
theorem cell1_meet : iter 175 4288402 = iter 175 38595617 := by
  decide +kernel
/-- Cell 2 at j = 1861: u = 7 + 1861*8 = 14895, B = 8579602, arrivals 158/101. -/
theorem cell2_arrivals :
    iter 158 8579602 = 1 ∧ iter 101 77216417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8579602 ↔ P 77216417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8579602 ≠ iter k 77216417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1861: u = 11 + 1861*16 = 29787, B = 17157394, arrivals 140/140. -/
theorem cell3_arrivals :
    iter 140 17157394 = 1 ∧ iter 140 154416545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17157394 ↔ P 154416545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 103295. -/
theorem cell3_meet : iter 47 17157394 = iter 47 154416545 := by
  decide +kernel
/-- Cell 4 at j = 1861: u = 19 + 1861*32 = 59571, B = 34312978, arrivals 141/171. -/
theorem cell4_arrivals :
    iter 141 34312978 = 1 ∧ iter 171 308816801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34312978 ↔ P 308816801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 170, value 2. -/
theorem cell4_meet : iter 170 34312978 = iter 170 308816801 := by
  decide +kernel
/-- Cell 5 at j = 1861: u = 3 + 1861*64 = 119107, B = 68605714, arrivals 104/104. -/
theorem cell5_arrivals :
    iter 104 68605714 = 1 ∧ iter 104 617451425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68605714 ↔ P 617451425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 3481013. -/
theorem cell5_meet : iter 36 68605714 = iter 36 617451425 := by
  decide +kernel
/-- Cell 6 at j = 1861: u = 99 + 1861*128 = 238307, B = 137264914, arrivals 143/124. -/
theorem cell6_arrivals :
    iter 143 137264914 = 1 ∧ iter 124 1235384225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137264914 ↔ P 1235384225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 137264914 ≠ iter k 1235384225 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1861: u = 35 + 1861*256 = 476451, B = 274435858, arrivals 163/98. -/
theorem cell7_arrivals :
    iter 163 274435858 = 1 ∧ iter 98 2469922721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274435858 ↔ P 2469922721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 274435858 ≠ iter k 2469922721 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1861: u = 419 + 1861*512 = 953251, B = 549072658, arrivals 164/107. -/
theorem cell8_arrivals :
    iter 164 549072658 = 1 ∧ iter 107 4941653921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549072658 ↔ P 4941653921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 549072658 ≠ iter k 4941653921 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1861: u = 675 + 1861*1024 = 1906339, B = 1098051346, arrivals 146/230. -/
theorem cell9_arrivals :
    iter 146 1098051346 = 1 ∧ iter 230 9882462113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098051346 ↔ P 9882462113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 229, value 2. -/
theorem cell9_meet : iter 229 1098051346 = iter 229 9882462113 := by
  decide +kernel
/-- Cell 10 at j = 1861: u = 163 + 1861*2048 = 3811491, B = 2195418898, arrivals 128/177. -/
theorem cell10_arrivals :
    iter 128 2195418898 = 1 ∧ iter 177 19758770081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2195418898 ↔ P 19758770081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2195418898 ≠ iter k 19758770081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1861: u = 1187 + 1861*4096 = 7623843, B = 4391333650, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 4391333650 = 1 ∧ iter 167 39522002849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4391333650 ↔ P 39522002849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 401517344. -/
theorem cell11_meet : iter 51 4391333650 = iter 51 39522002849 := by
  decide +kernel
/-- Cell 12 at j = 1861: u = 7331 + 1861*8192 = 15252643, B = 8785522450, arrivals 130/179. -/
theorem cell12_arrivals :
    iter 130 8785522450 = 1 ∧ iter 179 79069702049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8785522450 ↔ P 79069702049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8785522450 ≠ iter k 79069702049 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1861: u = 3235 + 1861*16384 = 30493859, B = 17564462866, arrivals 104/375. -/
theorem cell13_arrivals :
    iter 104 17564462866 = 1 ∧ iter 375 158080165793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17564462866 ↔ P 158080165793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17564462866 ≠ iter k 158080165793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1861: u = 11427 + 1861*32768 = 60992675, B = 35131780882, arrivals 181/162. -/
theorem cell14_arrivals :
    iter 181 35131780882 = 1 ∧ iter 162 316186027937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35131780882 ↔ P 316186027937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35131780882 ≠ iter k 316186027937 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1861: u = 27811 + 1861*131072 = 243952803, B = 140516814610, arrivals 180/164. -/
theorem cell16_arrivals :
    iter 180 140516814610 = 1 ∧ iter 164 1264651331489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140516814610 ↔ P 1264651331489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 140516814610 = iter 179 1264651331489 := by
  decide +kernel
/-- Cell 17 at j = 1861: u = 224419 + 1861*262144 = 488074403, B = 281130856210, arrivals 135/276. -/
theorem cell17_arrivals :
    iter 135 281130856210 = 1 ∧ iter 276 2530177705889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281130856210 ↔ P 2530177705889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 281130856210 ≠ iter k 2530177705889 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1861: u = 93347 + 1861*524288 = 975793315, B = 562056949522, arrivals 193/193. -/
theorem cell18_arrivals :
    iter 193 562056949522 = 1 ∧ iter 193 5058512545697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562056949522 ↔ P 5058512545697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 108, value 33572. -/
theorem cell18_meet : iter 108 562056949522 = iter 108 5058512545697 := by
  decide +kernel
/-- Cell 28 at j = 1861: u = 409824419 + 1861*452984832 = 843414596771, B = 485806807740178, arrivals 160/271. -/
theorem cell28_arrivals :
    iter 160 485806807740178 = 1 ∧ iter 271 4372261269661601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485806807740178 ↔ P 4372261269661601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 485806807740178 ≠ iter k 4372261269661601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1861: [0, 2, 6, 7, 8, 10, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2143954 ≠ iter k 19295585 ∧
    iter k 8579602 ≠ iter k 77216417 ∧
    iter k 137264914 ≠ iter k 1235384225 ∧
    iter k 274435858 ≠ iter k 2469922721 ∧
    iter k 549072658 ≠ iter k 4941653921 ∧
    iter k 2195418898 ≠ iter k 19758770081 ∧
    iter k 8785522450 ≠ iter k 79069702049 ∧
    iter k 17564462866 ≠ iter k 158080165793 ∧
    iter k 35131780882 ≠ iter k 316186027937 ∧
    iter k 281130856210 ≠ iter k 2530177705889 ∧
    iter k 485806807740178 ≠ iter k 4372261269661601 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1861
