set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2204.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2204, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2204 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2204.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2204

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










/-- Cell 0 at j = 2204: u = 0 + 2204*2 = 4408, B = 2539090, arrivals 42/142. -/
theorem cell0_arrivals :
    iter 42 2539090 = 1 ∧ iter 142 22851809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2539090 ↔ P 22851809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 2539090 = iter 141 22851809 := by
  decide +kernel
/-- Cell 1 at j = 2204: u = 1 + 2204*4 = 8817, B = 5078674, arrivals 181/73. -/
theorem cell1_arrivals :
    iter 181 5078674 = 1 ∧ iter 73 45708065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5078674 ↔ P 45708065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 180, value 2. -/
theorem cell1_meet : iter 180 5078674 = iter 180 45708065 := by
  decide +kernel
/-- Cell 2 at j = 2204: u = 7 + 2204*8 = 17639, B = 10160146, arrivals 163/90. -/
theorem cell2_arrivals :
    iter 163 10160146 = 1 ∧ iter 90 91441313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10160146 ↔ P 91441313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10160146 ≠ iter k 91441313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2204: u = 11 + 2204*16 = 35275, B = 20318482, arrivals 107/229. -/
theorem cell3_arrivals :
    iter 107 20318482 = 1 ∧ iter 229 182866337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20318482 ↔ P 182866337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 228, value 2. -/
theorem cell3_meet : iter 228 20318482 = iter 228 182866337 := by
  decide +kernel
/-- Cell 4 at j = 2204: u = 19 + 2204*32 = 70547, B = 40635154, arrivals 92/146. -/
theorem cell4_arrivals :
    iter 92 40635154 = 1 ∧ iter 146 365716385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40635154 ↔ P 365716385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 40635154 = iter 145 365716385 := by
  decide +kernel
/-- Cell 5 at j = 2204: u = 3 + 2204*64 = 141059, B = 81250066, arrivals 101/101. -/
theorem cell5_arrivals :
    iter 101 81250066 = 1 ∧ iter 101 731250593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81250066 ↔ P 731250593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 79, value 1640. -/
theorem cell5_meet : iter 79 81250066 = iter 79 731250593 := by
  decide +kernel
/-- Cell 6 at j = 2204: u = 99 + 2204*128 = 282211, B = 162553618, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 162553618 = 1 ∧ iter 102 1462982561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162553618 ↔ P 1462982561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 60, value 9677. -/
theorem cell6_meet : iter 60 162553618 = iter 60 1462982561 := by
  decide +kernel
/-- Cell 7 at j = 2204: u = 35 + 2204*256 = 564259, B = 325013266, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 325013266 = 1 ∧ iter 95 2925119393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325013266 ↔ P 2925119393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 32538026. -/
theorem cell7_meet : iter 16 325013266 = iter 16 2925119393 := by
  decide +kernel
/-- Cell 8 at j = 2204: u = 419 + 2204*512 = 1128867, B = 650227474, arrivals 169/112. -/
theorem cell8_arrivals :
    iter 169 650227474 = 1 ∧ iter 112 5852047265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650227474 ↔ P 5852047265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 650227474 ≠ iter k 5852047265 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2204: u = 675 + 2204*1024 = 2257571, B = 1300360978, arrivals 189/113. -/
theorem cell9_arrivals :
    iter 189 1300360978 = 1 ∧ iter 113 11703248801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1300360978 ↔ P 11703248801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 2. -/
theorem cell9_meet : iter 188 1300360978 = iter 188 11703248801 := by
  decide +kernel
/-- Cell 10 at j = 2204: u = 163 + 2204*2048 = 4513955, B = 2600038162, arrivals 209/114. -/
theorem cell10_arrivals :
    iter 209 2600038162 = 1 ∧ iter 114 23400343457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2600038162 ↔ P 23400343457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2600038162 ≠ iter k 23400343457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2204: u = 1187 + 2204*4096 = 9028771, B = 5200572178, arrivals 210/83. -/
theorem cell11_arrivals :
    iter 210 5200572178 = 1 ∧ iter 83 46805149601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5200572178 ↔ P 46805149601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5200572178 ≠ iter k 46805149601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2204: u = 7331 + 2204*8192 = 18062499, B = 10403999506, arrivals 100/192. -/
theorem cell12_arrivals :
    iter 100 10403999506 = 1 ∧ iter 192 93635995553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10403999506 ↔ P 93635995553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 10403999506 = iter 191 93635995553 := by
  decide +kernel
/-- Cell 13 at j = 2204: u = 3235 + 2204*16384 = 36113571, B = 20801416978, arrivals 166/277. -/
theorem cell13_arrivals :
    iter 166 20801416978 = 1 ∧ iter 277 187212752801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20801416978 ↔ P 187212752801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20801416978 ≠ iter k 187212752801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2204: u = 11427 + 2204*32768 = 72232099, B = 41605689106, arrivals 118/167. -/
theorem cell14_arrivals :
    iter 118 41605689106 = 1 ∧ iter 167 374451201953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41605689106 ↔ P 374451201953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41605689106 ≠ iter k 374451201953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2204: u = 27811 + 2204*131072 = 288910499, B = 166412447506, arrivals 261/261. -/
theorem cell16_arrivals :
    iter 261 166412447506 = 1 ∧ iter 261 1497712027553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166412447506 ↔ P 1497712027553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 208485587. -/
theorem cell16_meet : iter 35 166412447506 = iter 35 1497712027553 := by
  decide +kernel
/-- Cell 17 at j = 2204: u = 224419 + 2204*262144 = 577989795, B = 332922122002, arrivals 121/173. -/
theorem cell17_arrivals :
    iter 121 332922122002 = 1 ∧ iter 173 2996299098017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332922122002 ↔ P 2996299098017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 172, value 2. -/
theorem cell17_meet : iter 172 332922122002 = iter 172 2996299098017 := by
  decide +kernel
/-- Cell 18 at j = 2204: u = 93347 + 2204*524288 = 1155624099, B = 665639481106, arrivals 217/160. -/
theorem cell18_arrivals :
    iter 217 665639481106 = 1 ∧ iter 160 5990755329953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665639481106 ↔ P 5990755329953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 665639481106 ≠ iter k 5990755329953 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2204: u = 409824419 + 2204*452984832 = 998788394147, B = 575302115028754, arrivals 203/276. -/
theorem cell28_arrivals :
    iter 203 575302115028754 = 1 ∧ iter 276 5177719035258785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575302115028754 ↔ P 5177719035258785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 575302115028754 ≠ iter k 5177719035258785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2204: [2, 8, 10, 11, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10160146 ≠ iter k 91441313 ∧
    iter k 650227474 ≠ iter k 5852047265 ∧
    iter k 2600038162 ≠ iter k 23400343457 ∧
    iter k 5200572178 ≠ iter k 46805149601 ∧
    iter k 20801416978 ≠ iter k 187212752801 ∧
    iter k 41605689106 ≠ iter k 374451201953 ∧
    iter k 665639481106 ≠ iter k 5990755329953 ∧
    iter k 575302115028754 ≠ iter k 5177719035258785 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2204
