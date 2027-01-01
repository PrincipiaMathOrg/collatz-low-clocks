set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4033.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4033, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4033 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4033.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4033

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










/-- Cell 0 at j = 4033: u = 0 + 4033*2 = 8066, B = 4646098, arrivals 119/146. -/
theorem cell0_arrivals :
    iter 119 4646098 = 1 ∧ iter 146 41814881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4646098 ↔ P 41814881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4646098 ≠ iter k 41814881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4033: u = 1 + 4033*4 = 16133, B = 9292690, arrivals 74/120. -/
theorem cell1_arrivals :
    iter 74 9292690 = 1 ∧ iter 120 83634209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9292690 ↔ P 83634209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 9292690 = iter 119 83634209 := by
  decide +kernel
/-- Cell 2 at j = 4033: u = 7 + 4033*8 = 32271, B = 18588178, arrivals 110/110. -/
theorem cell2_arrivals :
    iter 110 18588178 = 1 ∧ iter 110 167293601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18588178 ↔ P 167293601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 176843. -/
theorem cell2_meet : iter 40 18588178 = iter 40 167293601 := by
  decide +kernel
/-- Cell 3 at j = 4033: u = 11 + 4033*16 = 64539, B = 37174546, arrivals 122/122. -/
theorem cell3_arrivals :
    iter 122 37174546 = 1 ∧ iter 122 334570913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37174546 ↔ P 334570913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 1117757. -/
theorem cell3_meet : iter 32 37174546 = iter 32 334570913 := by
  decide +kernel
/-- Cell 4 at j = 4033: u = 19 + 4033*32 = 129075, B = 74347282, arrivals 142/123. -/
theorem cell4_arrivals :
    iter 142 74347282 = 1 ∧ iter 123 669125537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74347282 ↔ P 669125537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74347282 ≠ iter k 669125537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4033: u = 3 + 4033*64 = 258115, B = 148674322, arrivals 94/113. -/
theorem cell5_arrivals :
    iter 94 148674322 = 1 ∧ iter 113 1338068897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148674322 ↔ P 1338068897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148674322 ≠ iter k 1338068897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4033: u = 99 + 4033*128 = 516323, B = 297402130, arrivals 114/171. -/
theorem cell6_arrivals :
    iter 114 297402130 = 1 ∧ iter 171 2676619169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297402130 ↔ P 2676619169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 297402130 ≠ iter k 2676619169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4033: u = 35 + 4033*256 = 1032483, B = 594710290, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 594710290 = 1 ∧ iter 115 5352392609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594710290 ↔ P 5352392609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 89307272. -/
theorem cell7_meet : iter 17 594710290 = iter 17 5352392609 := by
  decide +kernel
/-- Cell 8 at j = 4033: u = 419 + 4033*512 = 2065315, B = 1189621522, arrivals 192/116. -/
theorem cell8_arrivals :
    iter 192 1189621522 = 1 ∧ iter 116 10706593697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189621522 ↔ P 10706593697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 191, value 2. -/
theorem cell8_meet : iter 191 1189621522 = iter 191 10706593697 := by
  decide +kernel
/-- Cell 9 at j = 4033: u = 675 + 4033*1024 = 4130467, B = 2379149074, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2379149074 = 1 ∧ iter 117 21412341665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2379149074 ↔ P 21412341665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 339132440. -/
theorem cell9_meet : iter 25 2379149074 = iter 25 21412341665 := by
  decide +kernel
/-- Cell 10 at j = 4033: u = 163 + 4033*2048 = 8259747, B = 4757614354, arrivals 137/194. -/
theorem cell10_arrivals :
    iter 137 4757614354 = 1 ∧ iter 194 42818529185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4757614354 ↔ P 42818529185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4757614354 ≠ iter k 42818529185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4033: u = 1187 + 4033*4096 = 16520355, B = 9515724562, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9515724562 = 1 ∧ iter 176 85641521057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9515724562 ↔ P 85641521057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 321881384. -/
theorem cell11_meet : iter 35 9515724562 = iter 35 85641521057 := by
  decide +kernel
/-- Cell 12 at j = 4033: u = 7331 + 4033*8192 = 33045667, B = 19034304274, arrivals 120/158. -/
theorem cell12_arrivals :
    iter 120 19034304274 = 1 ∧ iter 158 171308738465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19034304274 ↔ P 171308738465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 19034304274 = iter 157 171308738465 := by
  decide +kernel
/-- Cell 13 at j = 4033: u = 3235 + 4033*16384 = 66079907, B = 38062026514, arrivals 178/159. -/
theorem cell13_arrivals :
    iter 178 38062026514 = 1 ∧ iter 159 342558238625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38062026514 ↔ P 342558238625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38062026514 ≠ iter k 342558238625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4033: u = 11427 + 4033*32768 = 132164771, B = 76126908178, arrivals 103/179. -/
theorem cell14_arrivals :
    iter 103 76126908178 = 1 ∧ iter 179 685142173601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76126908178 ↔ P 685142173601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 76126908178 = iter 178 685142173601 := by
  decide +kernel
/-- Cell 16 at j = 4033: u = 27811 + 4033*131072 = 528641187, B = 304497323794, arrivals 181/105. -/
theorem cell16_arrivals :
    iter 181 304497323794 = 1 ∧ iter 105 2740475914145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304497323794 ↔ P 2740475914145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 304497323794 = iter 180 2740475914145 := by
  decide +kernel
/-- Cell 17 at j = 4033: u = 224419 + 4033*262144 = 1057451171, B = 609091874578, arrivals 182/155. -/
theorem cell17_arrivals :
    iter 182 609091874578 = 1 ∧ iter 155 5481826871201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609091874578 ↔ P 5481826871201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 609091874578 ≠ iter k 5481826871201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4033: u = 93347 + 4033*524288 = 2114546851, B = 1217978986258, arrivals 191/183. -/
theorem cell18_arrivals :
    iter 191 1217978986258 = 1 ∧ iter 183 10961810876321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217978986258 ↔ P 10961810876321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1217978986258 = iter 190 10961810876321 := by
  decide +kernel
/-- Cell 28 at j = 4033: u = 409824419 + 4033*452984832 = 1827297651875, B = 1052523447480082, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 1052523447480082 = 1 ∧ iter 161 9472711027320737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052523447480082 ↔ P 9472711027320737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 23178992519. -/
theorem cell28_meet : iter 44 1052523447480082 = iter 44 9472711027320737 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4033: [0, 4, 5, 6, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4646098 ≠ iter k 41814881 ∧
    iter k 74347282 ≠ iter k 669125537 ∧
    iter k 148674322 ≠ iter k 1338068897 ∧
    iter k 297402130 ≠ iter k 2676619169 ∧
    iter k 4757614354 ≠ iter k 42818529185 ∧
    iter k 38062026514 ≠ iter k 342558238625 ∧
    iter k 609091874578 ≠ iter k 5481826871201 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4033
