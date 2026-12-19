set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 604.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 604, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 604 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 604.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ604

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










/-- Cell 0 at j = 604: u = 0 + 604*2 = 1208, B = 695890, arrivals 148/137. -/
theorem cell0_arrivals :
    iter 148 695890 = 1 ∧ iter 137 6263009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695890 ↔ P 6263009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 695890 ≠ iter k 6263009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 604: u = 1 + 604*4 = 2417, B = 1392274, arrivals 57/92. -/
theorem cell1_arrivals :
    iter 57 1392274 = 1 ∧ iter 92 12530465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1392274 ↔ P 12530465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1392274 ≠ iter k 12530465 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 604: u = 7 + 604*8 = 4839, B = 2787346, arrivals 131/177. -/
theorem cell2_arrivals :
    iter 131 2787346 = 1 ∧ iter 177 25086113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2787346 ↔ P 25086113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 176, value 2. -/
theorem cell2_meet : iter 176 2787346 = iter 176 25086113 := by
  decide +kernel
/-- Cell 3 at j = 604: u = 11 + 604*16 = 9675, B = 5572882, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 5572882 = 1 ∧ iter 151 50155937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5572882 ↔ P 50155937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 141383. -/
theorem cell3_meet : iter 37 5572882 = iter 37 50155937 := by
  decide +kernel
/-- Cell 4 at j = 604: u = 19 + 604*32 = 19347, B = 11143954, arrivals 133/133. -/
theorem cell4_arrivals :
    iter 133 11143954 = 1 ∧ iter 133 100295585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11143954 ↔ P 100295585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 66188. -/
theorem cell4_meet : iter 28 11143954 = iter 28 100295585 := by
  decide +kernel
/-- Cell 5 at j = 604: u = 3 + 604*64 = 38659, B = 22267666, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 22267666 = 1 ∧ iter 123 200408993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22267666 ↔ P 200408993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 892721. -/
theorem cell5_meet : iter 30 22267666 = iter 30 200408993 := by
  decide +kernel
/-- Cell 6 at j = 604: u = 99 + 604*128 = 77411, B = 44588818, arrivals 116/111. -/
theorem cell6_arrivals :
    iter 116 44588818 = 1 ∧ iter 111 401299361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44588818 ↔ P 401299361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 44588818 ≠ iter k 401299361 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 604: u = 35 + 604*256 = 154659, B = 89083666, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 89083666 = 1 ∧ iter 98 801752993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89083666 ↔ P 801752993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8918426. -/
theorem cell7_meet : iter 16 89083666 = iter 16 801752993 := by
  decide +kernel
/-- Cell 8 at j = 604: u = 419 + 604*512 = 309667, B = 178368274, arrivals 202/99. -/
theorem cell8_arrivals :
    iter 202 178368274 = 1 ∧ iter 99 1605314465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178368274 ↔ P 1605314465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 178368274 ≠ iter k 1605314465 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 604: u = 675 + 604*1024 = 619171, B = 356642578, arrivals 100/100. -/
theorem cell9_arrivals :
    iter 100 356642578 = 1 ∧ iter 100 3209783201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356642578 ↔ P 3209783201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 3314. -/
theorem cell9_meet : iter 50 356642578 = iter 50 3209783201 := by
  decide +kernel
/-- Cell 10 at j = 604: u = 163 + 604*2048 = 1237155, B = 712601362, arrivals 204/147. -/
theorem cell10_arrivals :
    iter 204 712601362 = 1 ∧ iter 147 6413412257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712601362 ↔ P 6413412257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 712601362 ≠ iter k 6413412257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 604: u = 1187 + 604*4096 = 2475171, B = 1425698578, arrivals 159/159. -/
theorem cell11_arrivals :
    iter 159 1425698578 = 1 ∧ iter 159 12831287201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1425698578 ↔ P 12831287201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 1786151. -/
theorem cell11_meet : iter 35 1425698578 = iter 35 12831287201 := by
  decide +kernel
/-- Cell 12 at j = 604: u = 7331 + 604*8192 = 4955299, B = 2854252306, arrivals 103/141. -/
theorem cell12_arrivals :
    iter 103 2854252306 = 1 ∧ iter 141 25688270753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2854252306 ↔ P 25688270753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 140, value 2. -/
theorem cell12_meet : iter 140 2854252306 = iter 140 25688270753 := by
  decide +kernel
/-- Cell 13 at j = 604: u = 3235 + 604*16384 = 9899171, B = 5701922578, arrivals 134/134. -/
theorem cell13_arrivals :
    iter 134 5701922578 = 1 ∧ iter 134 51317303201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5701922578 ↔ P 51317303201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 15256694. -/
theorem cell13_meet : iter 45 5701922578 = iter 45 51317303201 := by
  decide +kernel
/-- Cell 14 at j = 604: u = 11427 + 604*32768 = 19803299, B = 11406700306, arrivals 151/208. -/
theorem cell14_arrivals :
    iter 151 11406700306 = 1 ∧ iter 208 102660302753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11406700306 ↔ P 102660302753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11406700306 ≠ iter k 102660302753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 604: u = 27811 + 604*131072 = 79195299, B = 45616492306, arrivals 210/210. -/
theorem cell16_arrivals :
    iter 210 45616492306 = 1 ∧ iter 210 410548430753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45616492306 ↔ P 410548430753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 32146571. -/
theorem cell16_meet : iter 39 45616492306 = iter 39 410548430753 := by
  decide +kernel
/-- Cell 17 at j = 604: u = 224419 + 604*262144 = 158559395, B = 91330211602, arrivals 108/192. -/
theorem cell17_arrivals :
    iter 108 91330211602 = 1 ∧ iter 192 821971904417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91330211602 ↔ P 821971904417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 191, value 2. -/
theorem cell17_meet : iter 191 91330211602 = iter 191 821971904417 := by
  decide +kernel
/-- Cell 18 at j = 604: u = 93347 + 604*524288 = 316763299, B = 182455660306, arrivals 174/174. -/
theorem cell18_arrivals :
    iter 174 182455660306 = 1 ∧ iter 174 1642100942753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182455660306 ↔ P 1642100942753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 140, value 8849. -/
theorem cell18_meet : iter 140 182455660306 = iter 140 1642100942753 := by
  decide +kernel
/-- Cell 28 at j = 604: u = 409824419 + 604*452984832 = 274012662947, B = 157831293857554, arrivals 236/198. -/
theorem cell28_arrivals :
    iter 236 157831293857554 = 1 ∧ iter 198 1420481644717985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157831293857554 ↔ P 1420481644717985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 157831293857554 = iter 235 1420481644717985 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 604: [0, 1, 6, 8, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 695890 ≠ iter k 6263009 ∧
    iter k 1392274 ≠ iter k 12530465 ∧
    iter k 44588818 ≠ iter k 401299361 ∧
    iter k 178368274 ≠ iter k 1605314465 ∧
    iter k 712601362 ≠ iter k 6413412257 ∧
    iter k 11406700306 ≠ iter k 102660302753 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ604
