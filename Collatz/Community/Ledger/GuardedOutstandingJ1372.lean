set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1372.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1372, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1372 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1372.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1372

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










/-- Cell 0 at j = 1372: u = 0 + 1372*2 = 2744, B = 1580626, arrivals 100/154. -/
theorem cell0_arrivals :
    iter 100 1580626 = 1 ∧ iter 154 14225633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1580626 ↔ P 14225633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 1580626 = iter 153 14225633 := by
  decide +kernel
/-- Cell 1 at j = 1372: u = 1 + 1372*4 = 5489, B = 3161746, arrivals 71/212. -/
theorem cell1_arrivals :
    iter 71 3161746 = 1 ∧ iter 212 28455713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3161746 ↔ P 28455713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3161746 ≠ iter k 28455713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1372: u = 7 + 1372*8 = 10983, B = 6326290, arrivals 45/110. -/
theorem cell2_arrivals :
    iter 45 6326290 = 1 ∧ iter 110 56936609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6326290 ↔ P 56936609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6326290 ≠ iter k 56936609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1372: u = 11 + 1372*16 = 21963, B = 12650770, arrivals 119/76. -/
theorem cell3_arrivals :
    iter 119 12650770 = 1 ∧ iter 76 113856929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12650770 ↔ P 113856929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12650770 ≠ iter k 113856929 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1372: u = 19 + 1372*32 = 43923, B = 25299730, arrivals 120/177. -/
theorem cell4_arrivals :
    iter 120 25299730 = 1 ∧ iter 177 227697569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25299730 ↔ P 227697569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25299730 ≠ iter k 227697569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1372: u = 3 + 1372*64 = 87811, B = 50579218, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 50579218 = 1 ∧ iter 105 455212961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50579218 ↔ P 455212961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 95051. -/
theorem cell5_meet : iter 36 50579218 = iter 36 455212961 := by
  decide +kernel
/-- Cell 6 at j = 1372: u = 99 + 1372*128 = 175715, B = 101211922, arrivals 114/76. -/
theorem cell6_arrivals :
    iter 114 101211922 = 1 ∧ iter 76 910907297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101211922 ↔ P 910907297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 101211922 = iter 113 910907297 := by
  decide +kernel
/-- Cell 7 at j = 1372: u = 35 + 1372*256 = 351267, B = 202329874, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 202329874 = 1 ∧ iter 91 1820968865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202329874 ↔ P 1820968865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20255834. -/
theorem cell7_meet : iter 16 202329874 = iter 16 1820968865 := by
  decide +kernel
/-- Cell 8 at j = 1372: u = 419 + 1372*512 = 702883, B = 404860690, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 404860690 = 1 ∧ iter 181 3643746209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404860690 ↔ P 3643746209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 85, value 10307. -/
theorem cell8_meet : iter 85 404860690 = iter 85 3643746209 := by
  decide +kernel
/-- Cell 9 at j = 1372: u = 675 + 1372*1024 = 1405603, B = 809627410, arrivals 93/93. -/
theorem cell9_arrivals :
    iter 93 809627410 = 1 ∧ iter 93 7286646689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809627410 ↔ P 7286646689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 12823022. -/
theorem cell9_meet : iter 25 809627410 = iter 25 7286646689 := by
  decide +kernel
/-- Cell 10 at j = 1372: u = 163 + 1372*2048 = 2810019, B = 1618571026, arrivals 110/145. -/
theorem cell10_arrivals :
    iter 110 1618571026 = 1 ∧ iter 145 14567139233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1618571026 ↔ P 14567139233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1618571026 ≠ iter k 14567139233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1372: u = 1187 + 1372*4096 = 5620899, B = 3237637906, arrivals 138/222. -/
theorem cell11_arrivals :
    iter 138 3237637906 = 1 ∧ iter 222 29138741153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3237637906 ↔ P 29138741153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 221, value 2. -/
theorem cell11_meet : iter 221 3237637906 = iter 221 29138741153 := by
  decide +kernel
/-- Cell 12 at j = 1372: u = 7331 + 1372*8192 = 11246755, B = 6478130962, arrivals 185/223. -/
theorem cell12_arrivals :
    iter 185 6478130962 = 1 ∧ iter 223 58303178657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6478130962 ↔ P 58303178657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 6478130962 = iter 222 58303178657 := by
  decide +kernel
/-- Cell 13 at j = 1372: u = 3235 + 1372*16384 = 22482083, B = 12949679890, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 12949679890 = 1 ∧ iter 159 116547119009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12949679890 ↔ P 116547119009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 92, value 2576. -/
theorem cell13_meet : iter 92 12949679890 = iter 92 116547119009 := by
  decide +kernel
/-- Cell 14 at j = 1372: u = 11427 + 1372*32768 = 44969123, B = 25902214930, arrivals 152/160. -/
theorem cell14_arrivals :
    iter 152 25902214930 = 1 ∧ iter 160 233119934369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25902214930 ↔ P 233119934369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 25902214930 = iter 159 233119934369 := by
  decide +kernel
/-- Cell 16 at j = 1372: u = 27811 + 1372*131072 = 179858595, B = 103598550802, arrivals 227/227. -/
theorem cell16_arrivals :
    iter 227 103598550802 = 1 ∧ iter 227 932386957217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103598550802 ↔ P 932386957217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 398. -/
theorem cell16_meet : iter 150 103598550802 = iter 150 932386957217 := by
  decide +kernel
/-- Cell 17 at j = 1372: u = 224419 + 1372*262144 = 359885987, B = 207294328594, arrivals 101/217. -/
theorem cell17_arrivals :
    iter 101 207294328594 = 1 ∧ iter 217 1865648957345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207294328594 ↔ P 1865648957345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 207294328594 = iter 216 1865648957345 := by
  decide +kernel
/-- Cell 18 at j = 1372: u = 93347 + 1372*524288 = 719416483, B = 414383894290, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 414383894290 = 1 ∧ iter 172 3729455048609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414383894290 ↔ P 3729455048609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 58, value 32889575. -/
theorem cell18_meet : iter 58 414383894290 = iter 58 3729455048609 := by
  decide +kernel
/-- Cell 28 at j = 1372: u = 409824419 + 1372*452984832 = 621905013923, B = 358217288019730, arrivals 223/223. -/
theorem cell28_arrivals :
    iter 223 358217288019730 = 1 ∧ iter 223 3223955592177569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358217288019730 ↔ P 3223955592177569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 168, value 3827. -/
theorem cell28_meet : iter 168 358217288019730 = iter 168 3223955592177569 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1372: [1, 2, 3, 4, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3161746 ≠ iter k 28455713 ∧
    iter k 6326290 ≠ iter k 56936609 ∧
    iter k 12650770 ≠ iter k 113856929 ∧
    iter k 25299730 ≠ iter k 227697569 ∧
    iter k 1618571026 ≠ iter k 14567139233 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1372
