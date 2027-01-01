set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4031.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4031, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4031 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4031.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4031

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










/-- Cell 0 at j = 4031: u = 0 + 4031*2 = 8062, B = 4643794, arrivals 108/127. -/
theorem cell0_arrivals :
    iter 108 4643794 = 1 ∧ iter 127 41794145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4643794 ↔ P 41794145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4643794 ≠ iter k 41794145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4031: u = 1 + 4031*4 = 16125, B = 9288082, arrivals 63/90. -/
theorem cell1_arrivals :
    iter 63 9288082 = 1 ∧ iter 90 83592737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9288082 ↔ P 83592737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9288082 ≠ iter k 83592737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4031: u = 7 + 4031*8 = 32255, B = 18578962, arrivals 129/110. -/
theorem cell2_arrivals :
    iter 129 18578962 = 1 ∧ iter 110 167210657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18578962 ↔ P 167210657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18578962 ≠ iter k 167210657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4031: u = 11 + 4031*16 = 64507, B = 37156114, arrivals 111/168. -/
theorem cell3_arrivals :
    iter 111 37156114 = 1 ∧ iter 168 334405025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37156114 ↔ P 334405025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37156114 ≠ iter k 334405025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4031: u = 19 + 4031*32 = 129011, B = 74310418, arrivals 112/158. -/
theorem cell4_arrivals :
    iter 112 74310418 = 1 ∧ iter 158 668793761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74310418 ↔ P 668793761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 74310418 = iter 157 668793761 := by
  decide +kernel
/-- Cell 5 at j = 4031: u = 3 + 4031*64 = 257987, B = 148600594, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 148600594 = 1 ∧ iter 113 1337405345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148600594 ↔ P 1337405345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 83, value 1682. -/
theorem cell5_meet : iter 83 148600594 = iter 83 1337405345 := by
  decide +kernel
/-- Cell 6 at j = 4031: u = 99 + 4031*128 = 516067, B = 297254674, arrivals 117/95. -/
theorem cell6_arrivals :
    iter 117 297254674 = 1 ∧ iter 95 2675292065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297254674 ↔ P 2675292065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 116, value 2. -/
theorem cell6_meet : iter 116 297254674 = iter 116 2675292065 := by
  decide +kernel
/-- Cell 7 at j = 4031: u = 35 + 4031*256 = 1031971, B = 594415378, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 594415378 = 1 ∧ iter 161 5349738401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594415378 ↔ P 5349738401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 133894478. -/
theorem cell7_meet : iter 18 594415378 = iter 18 5349738401 := by
  decide +kernel
/-- Cell 8 at j = 4031: u = 419 + 4031*512 = 2064291, B = 1189031698, arrivals 173/116. -/
theorem cell8_arrivals :
    iter 173 1189031698 = 1 ∧ iter 116 10701285281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189031698 ↔ P 10701285281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1189031698 ≠ iter k 10701285281 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4031: u = 675 + 4031*1024 = 4128419, B = 2377969426, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2377969426 = 1 ∧ iter 117 21401724833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2377969426 ↔ P 21401724833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 87, value 1682. -/
theorem cell9_meet : iter 87 2377969426 = iter 87 21401724833 := by
  decide +kernel
/-- Cell 10 at j = 4031: u = 163 + 4031*2048 = 8255651, B = 4755255058, arrivals 221/194. -/
theorem cell10_arrivals :
    iter 221 4755255058 = 1 ∧ iter 194 42797295521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4755255058 ↔ P 42797295521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4755255058 ≠ iter k 42797295521 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4031: u = 1187 + 4031*4096 = 16512163, B = 9511005970, arrivals 138/119. -/
theorem cell11_arrivals :
    iter 138 9511005970 = 1 ∧ iter 119 85599053729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9511005970 ↔ P 85599053729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9511005970 ≠ iter k 85599053729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4031: u = 7331 + 4031*8192 = 33029283, B = 19024867090, arrivals 120/150. -/
theorem cell12_arrivals :
    iter 120 19024867090 = 1 ∧ iter 150 171223803809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19024867090 ↔ P 171223803809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 19024867090 = iter 149 171223803809 := by
  decide +kernel
/-- Cell 13 at j = 4031: u = 3235 + 4031*16384 = 66047139, B = 38043152146, arrivals 262/197. -/
theorem cell13_arrivals :
    iter 262 38043152146 = 1 ∧ iter 197 342388369313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38043152146 ↔ P 342388369313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38043152146 ≠ iter k 342388369313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4031: u = 11427 + 4031*32768 = 132099235, B = 76089159442, arrivals 225/206. -/
theorem cell14_arrivals :
    iter 225 76089159442 = 1 ∧ iter 206 684802434977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76089159442 ↔ P 684802434977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76089159442 ≠ iter k 684802434977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4031: u = 27811 + 4031*131072 = 528379043, B = 304346328850, arrivals 135/200. -/
theorem cell16_arrivals :
    iter 135 304346328850 = 1 ∧ iter 200 2739116959649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304346328850 ↔ P 2739116959649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 304346328850 ≠ iter k 2739116959649 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4031: u = 224419 + 4031*262144 = 1056926883, B = 608789884690, arrivals 201/201. -/
theorem cell17_arrivals :
    iter 201 608789884690 = 1 ∧ iter 201 5479108962209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608789884690 ↔ P 5479108962209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 42, value 160883480. -/
theorem cell17_meet : iter 42 608789884690 = iter 42 5479108962209 := by
  decide +kernel
/-- Cell 18 at j = 4031: u = 93347 + 4031*524288 = 2113498275, B = 1217375006482, arrivals 210/172. -/
theorem cell18_arrivals :
    iter 210 1217375006482 = 1 ∧ iter 172 10956375058337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217375006482 ↔ P 10956375058337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1217375006482 = iter 209 10956375058337 := by
  decide +kernel
/-- Cell 28 at j = 4031: u = 409824419 + 4031*452984832 = 1826391682211, B = 1052001608953618, arrivals 207/188. -/
theorem cell28_arrivals :
    iter 207 1052001608953618 = 1 ∧ iter 188 9468014480582561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052001608953618 ↔ P 9468014480582561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1052001608953618 ≠ iter k 9468014480582561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 4031: [0, 1, 2, 3, 8, 10, 11, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4643794 ≠ iter k 41794145 ∧
    iter k 9288082 ≠ iter k 83592737 ∧
    iter k 18578962 ≠ iter k 167210657 ∧
    iter k 37156114 ≠ iter k 334405025 ∧
    iter k 1189031698 ≠ iter k 10701285281 ∧
    iter k 4755255058 ≠ iter k 42797295521 ∧
    iter k 9511005970 ≠ iter k 85599053729 ∧
    iter k 38043152146 ≠ iter k 342388369313 ∧
    iter k 76089159442 ≠ iter k 684802434977 ∧
    iter k 304346328850 ≠ iter k 2739116959649 ∧
    iter k 1052001608953618 ≠ iter k 9468014480582561 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4031
