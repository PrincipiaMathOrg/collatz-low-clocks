set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 699.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 699, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 699 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 699.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ699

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










/-- Cell 0 at j = 699: u = 0 + 699*2 = 1398, B = 805330, arrivals 99/96. -/
theorem cell0_arrivals :
    iter 99 805330 = 1 ∧ iter 96 7247969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 805330 ↔ P 7247969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 805330 ≠ iter k 7247969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 699: u = 1 + 699*4 = 2797, B = 1611154, arrivals 51/108. -/
theorem cell1_arrivals :
    iter 51 1611154 = 1 ∧ iter 108 14500385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1611154 ↔ P 14500385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1611154 ≠ iter k 14500385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 699: u = 7 + 699*8 = 5599, B = 3225106, arrivals 109/128. -/
theorem cell2_arrivals :
    iter 109 3225106 = 1 ∧ iter 128 29025953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3225106 ↔ P 29025953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3225106 ≠ iter k 29025953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 699: u = 11 + 699*16 = 11195, B = 6448402, arrivals 83/164. -/
theorem cell3_arrivals :
    iter 83 6448402 = 1 ∧ iter 164 58035617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6448402 ↔ P 58035617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6448402 ≠ iter k 58035617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 699: u = 19 + 699*32 = 22387, B = 12894994, arrivals 130/157. -/
theorem cell4_arrivals :
    iter 130 12894994 = 1 ∧ iter 157 116054945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12894994 ↔ P 116054945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12894994 ≠ iter k 116054945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 699: u = 3 + 699*64 = 44739, B = 25769746, arrivals 139/158. -/
theorem cell5_arrivals :
    iter 139 25769746 = 1 ∧ iter 158 231927713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25769746 ↔ P 231927713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 25769746 ≠ iter k 231927713 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 699: u = 99 + 699*128 = 89571, B = 51592978, arrivals 86/159. -/
theorem cell6_arrivals :
    iter 86 51592978 = 1 ∧ iter 159 464336801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51592978 ↔ P 464336801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 51592978 ≠ iter k 464336801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 699: u = 35 + 699*256 = 178979, B = 103091986, arrivals 160/206. -/
theorem cell7_arrivals :
    iter 160 103091986 = 1 ∧ iter 206 927827873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103091986 ↔ P 927827873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 205, value 2. -/
theorem cell7_meet : iter 205 103091986 = iter 205 927827873 := by
  decide +kernel
/-- Cell 8 at j = 699: u = 419 + 699*512 = 358307, B = 206384914, arrivals 134/169. -/
theorem cell8_arrivals :
    iter 134 206384914 = 1 ∧ iter 169 1857464225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206384914 ↔ P 1857464225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 206384914 ≠ iter k 1857464225 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 699: u = 675 + 699*1024 = 716451, B = 412675858, arrivals 200/143. -/
theorem cell9_arrivals :
    iter 200 412675858 = 1 ∧ iter 143 3714082721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412675858 ↔ P 3714082721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 412675858 ≠ iter k 3714082721 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 699: u = 163 + 699*2048 = 1431715, B = 824667922, arrivals 98/144. -/
theorem cell10_arrivals :
    iter 98 824667922 = 1 ∧ iter 144 7422011297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824667922 ↔ P 7422011297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 824667922 = iter 143 7422011297 := by
  decide +kernel
/-- Cell 11 at j = 699: u = 1187 + 699*4096 = 2864291, B = 1649831698, arrivals 110/248. -/
theorem cell11_arrivals :
    iter 110 1649831698 = 1 ∧ iter 248 14848485281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1649831698 ↔ P 14848485281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 247, value 2. -/
theorem cell11_meet : iter 247 1649831698 = iter 247 14848485281 := by
  decide +kernel
/-- Cell 12 at j = 699: u = 7331 + 699*8192 = 5733539, B = 3302518546, arrivals 184/108. -/
theorem cell12_arrivals :
    iter 184 3302518546 = 1 ∧ iter 108 29722666913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3302518546 ↔ P 29722666913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 3302518546 = iter 183 29722666913 := by
  decide +kernel
/-- Cell 13 at j = 699: u = 3235 + 699*16384 = 11455651, B = 6598455058, arrivals 147/147. -/
theorem cell13_arrivals :
    iter 147 6598455058 = 1 ∧ iter 147 59386095521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6598455058 ↔ P 59386095521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 3535103. -/
theorem cell13_meet : iter 60 6598455058 = iter 60 59386095521 := by
  decide +kernel
/-- Cell 14 at j = 699: u = 11427 + 699*32768 = 22916259, B = 13199765266, arrivals 175/113. -/
theorem cell14_arrivals :
    iter 175 13199765266 = 1 ∧ iter 113 118797887393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13199765266 ↔ P 118797887393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 13199765266 = iter 174 118797887393 := by
  decide +kernel
/-- Cell 16 at j = 699: u = 27811 + 699*131072 = 91647139, B = 52788752146, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 52788752146 = 1 ∧ iter 150 475098769313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52788752146 ↔ P 475098769313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 104509694. -/
theorem cell16_meet : iter 28 52788752146 = iter 28 475098769313 := by
  decide +kernel
/-- Cell 17 at j = 699: u = 224419 + 699*262144 = 183463075, B = 105674731282, arrivals 178/197. -/
theorem cell17_arrivals :
    iter 178 105674731282 = 1 ∧ iter 197 951072581537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105674731282 ↔ P 951072581537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 105674731282 ≠ iter k 951072581537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 699: u = 93347 + 699*524288 = 366570659, B = 211144699666, arrivals 82/152. -/
theorem cell18_arrivals :
    iter 82 211144699666 = 1 ∧ iter 152 1900302296993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211144699666 ↔ P 1900302296993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 151, value 2. -/
theorem cell18_meet : iter 151 211144699666 = iter 151 1900302296993 := by
  decide +kernel
/-- Cell 28 at j = 699: u = 409824419 + 699*452984832 = 317046221987, B = 182618623864594, arrivals 271/184. -/
theorem cell28_arrivals :
    iter 271 182618623864594 = 1 ∧ iter 184 1643567614781345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182618623864594 ↔ P 1643567614781345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 182618623864594 ≠ iter k 1643567614781345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 699: [0, 1, 2, 3, 4, 5, 6, 8, 9, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 805330 ≠ iter k 7247969 ∧
    iter k 1611154 ≠ iter k 14500385 ∧
    iter k 3225106 ≠ iter k 29025953 ∧
    iter k 6448402 ≠ iter k 58035617 ∧
    iter k 12894994 ≠ iter k 116054945 ∧
    iter k 25769746 ≠ iter k 231927713 ∧
    iter k 51592978 ≠ iter k 464336801 ∧
    iter k 206384914 ≠ iter k 1857464225 ∧
    iter k 412675858 ≠ iter k 3714082721 ∧
    iter k 105674731282 ≠ iter k 951072581537 ∧
    iter k 182618623864594 ≠ iter k 1643567614781345 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ699
