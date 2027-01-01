set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3305.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3305, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3305 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3305.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3305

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










/-- Cell 0 at j = 3305: u = 0 + 3305*2 = 6610, B = 3807442, arrivals 87/171. -/
theorem cell0_arrivals :
    iter 87 3807442 = 1 ∧ iter 171 34266977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3807442 ↔ P 34266977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3807442 = iter 170 34266977 := by
  decide +kernel
/-- Cell 1 at j = 3305: u = 1 + 3305*4 = 13221, B = 7615378, arrivals 169/142. -/
theorem cell1_arrivals :
    iter 169 7615378 = 1 ∧ iter 142 68538401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7615378 ↔ P 68538401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7615378 ≠ iter k 68538401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3305: u = 7 + 3305*8 = 26447, B = 15233554, arrivals 200/227. -/
theorem cell2_arrivals :
    iter 200 15233554 = 1 ∧ iter 227 137101985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15233554 ↔ P 137101985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15233554 ≠ iter k 137101985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3305: u = 11 + 3305*16 = 52891, B = 30465298, arrivals 98/171. -/
theorem cell3_arrivals :
    iter 98 30465298 = 1 ∧ iter 171 274187681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30465298 ↔ P 274187681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30465298 ≠ iter k 274187681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3305: u = 19 + 3305*32 = 105779, B = 60928786, arrivals 75/75. -/
theorem cell4_arrivals :
    iter 75 60928786 = 1 ∧ iter 75 548359073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60928786 ↔ P 548359073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 19541270. -/
theorem cell4_meet : iter 27 60928786 = iter 27 548359073 := by
  decide +kernel
/-- Cell 5 at j = 3305: u = 3 + 3305*64 = 211523, B = 121837330, arrivals 203/203. -/
theorem cell5_arrivals :
    iter 203 121837330 = 1 ∧ iter 203 1096535969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121837330 ↔ P 1096535969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 23156174. -/
theorem cell5_meet : iter 23 121837330 = iter 23 1096535969 := by
  decide +kernel
/-- Cell 6 at j = 3305: u = 99 + 3305*128 = 423139, B = 243728146, arrivals 101/231. -/
theorem cell6_arrivals :
    iter 101 243728146 = 1 ∧ iter 231 2193553313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243728146 ↔ P 2193553313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 230, value 2. -/
theorem cell6_meet : iter 230 243728146 = iter 230 2193553313 := by
  decide +kernel
/-- Cell 7 at j = 3305: u = 35 + 3305*256 = 846115, B = 487362322, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 487362322 = 1 ∧ iter 132 4386260897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487362322 ↔ P 4386260897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 73186895. -/
theorem cell7_meet : iter 17 487362322 = iter 17 4386260897 := by
  decide +kernel
/-- Cell 8 at j = 3305: u = 419 + 3305*512 = 1692579, B = 974925586, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 974925586 = 1 ∧ iter 195 8774330273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974925586 ↔ P 8774330273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 54901487. -/
theorem cell8_meet : iter 20 974925586 = iter 20 8774330273 := by
  decide +kernel
/-- Cell 9 at j = 3305: u = 675 + 3305*1024 = 3384995, B = 1949757202, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1949757202 = 1 ∧ iter 188 17547814817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1949757202 ↔ P 17547814817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 54898841. -/
theorem cell9_meet : iter 21 1949757202 = iter 21 17547814817 := by
  decide +kernel
/-- Cell 10 at j = 3305: u = 163 + 3305*2048 = 6768803, B = 3898830610, arrivals 151/113. -/
theorem cell10_arrivals :
    iter 151 3898830610 = 1 ∧ iter 113 35089475489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3898830610 ↔ P 35089475489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3898830610 = iter 150 35089475489 := by
  decide +kernel
/-- Cell 11 at j = 3305: u = 1187 + 3305*4096 = 13538467, B = 7798157074, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 7798157074 = 1 ∧ iter 152 70183413665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7798157074 ↔ P 70183413665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 117236666. -/
theorem cell11_meet : iter 33 7798157074 = iter 33 70183413665 := by
  decide +kernel
/-- Cell 12 at j = 3305: u = 7331 + 3305*8192 = 27081891, B = 15599169298, arrivals 115/172. -/
theorem cell12_arrivals :
    iter 115 15599169298 = 1 ∧ iter 172 140392523681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15599169298 ↔ P 140392523681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15599169298 ≠ iter k 140392523681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3305: u = 3235 + 3305*16384 = 54152355, B = 31191756562, arrivals 173/116. -/
theorem cell13_arrivals :
    iter 173 31191756562 = 1 ∧ iter 116 280725809057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31191756562 ↔ P 280725809057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31191756562 ≠ iter k 280725809057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3305: u = 11427 + 3305*32768 = 108309667, B = 62386368274, arrivals 212/139. -/
theorem cell14_arrivals :
    iter 212 62386368274 = 1 ∧ iter 139 561477314465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62386368274 ↔ P 561477314465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62386368274 ≠ iter k 561477314465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3305: u = 27811 + 3305*131072 = 433220771, B = 249535164178, arrivals 87/87. -/
theorem cell16_arrivals :
    iter 87 249535164178 = 1 ∧ iter 87 2245816477601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249535164178 ↔ P 2245816477601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 686918. -/
theorem cell16_meet : iter 47 249535164178 = iter 47 2245816477601 := by
  decide +kernel
/-- Cell 17 at j = 3305: u = 224419 + 3305*262144 = 866610339, B = 499167555346, arrivals 88/207. -/
theorem cell17_arrivals :
    iter 88 499167555346 = 1 ∧ iter 207 4492507998113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499167555346 ↔ P 4492507998113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 499167555346 ≠ iter k 4492507998113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3305: u = 93347 + 3305*524288 = 1732865187, B = 998130347794, arrivals 208/186. -/
theorem cell18_arrivals :
    iter 208 998130347794 = 1 ∧ iter 186 8983173130145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998130347794 ↔ P 8983173130145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 998130347794 = iter 207 8983173130145 := by
  decide +kernel
/-- Cell 28 at j = 3305: u = 409824419 + 3305*452984832 = 1497524694179, B = 862574223847186, arrivals 148/148. -/
theorem cell28_arrivals :
    iter 148 862574223847186 = 1 ∧ iter 148 7763168014624673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862574223847186 ↔ P 7763168014624673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 9627519242. -/
theorem cell28_meet : iter 64 862574223847186 = iter 64 7763168014624673 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3305: [1, 2, 3, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7615378 ≠ iter k 68538401 ∧
    iter k 15233554 ≠ iter k 137101985 ∧
    iter k 30465298 ≠ iter k 274187681 ∧
    iter k 15599169298 ≠ iter k 140392523681 ∧
    iter k 31191756562 ≠ iter k 280725809057 ∧
    iter k 62386368274 ≠ iter k 561477314465 ∧
    iter k 499167555346 ≠ iter k 4492507998113 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3305
