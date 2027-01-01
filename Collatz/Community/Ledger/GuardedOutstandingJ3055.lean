set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3055.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3055, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3055 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3055.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3055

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










/-- Cell 0 at j = 3055: u = 0 + 3055*2 = 6110, B = 3519442, arrivals 125/114. -/
theorem cell0_arrivals :
    iter 125 3519442 = 1 ∧ iter 114 31674977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3519442 ↔ P 31674977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3519442 ≠ iter k 31674977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3055: u = 1 + 3055*4 = 12221, B = 7039378, arrivals 107/126. -/
theorem cell1_arrivals :
    iter 107 7039378 = 1 ∧ iter 126 63354401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7039378 ↔ P 63354401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7039378 ≠ iter k 63354401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3055: u = 7 + 3055*8 = 24447, B = 14081554, arrivals 154/146. -/
theorem cell2_arrivals :
    iter 154 14081554 = 1 ∧ iter 146 126733985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14081554 ↔ P 126733985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 14081554 = iter 153 126733985 := by
  decide +kernel
/-- Cell 3 at j = 3055: u = 11 + 3055*16 = 48891, B = 28161298, arrivals 128/185. -/
theorem cell3_arrivals :
    iter 128 28161298 = 1 ∧ iter 185 253451681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28161298 ↔ P 253451681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28161298 ≠ iter k 253451681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3055: u = 19 + 3055*32 = 97779, B = 56320786, arrivals 91/91. -/
theorem cell4_arrivals :
    iter 91 56320786 = 1 ∧ iter 91 506887073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56320786 ↔ P 506887073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 46, value 75350. -/
theorem cell4_meet : iter 46 56320786 = iter 46 506887073 := by
  decide +kernel
/-- Cell 5 at j = 3055: u = 3 + 3055*64 = 195523, B = 112621330, arrivals 76/138. -/
theorem cell5_arrivals :
    iter 76 112621330 = 1 ∧ iter 138 1013591969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112621330 ↔ P 1013591969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 112621330 = iter 137 1013591969 := by
  decide +kernel
/-- Cell 6 at j = 3055: u = 99 + 3055*128 = 391139, B = 225296146, arrivals 93/120. -/
theorem cell6_arrivals :
    iter 93 225296146 = 1 ∧ iter 120 2027665313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225296146 ↔ P 2027665313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 225296146 ≠ iter k 2027665313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3055: u = 35 + 3055*256 = 782115, B = 450498322, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 450498322 = 1 ∧ iter 132 4054484897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450498322 ↔ P 4054484897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 101476577. -/
theorem cell7_meet : iter 18 450498322 = iter 18 4054484897 := by
  decide +kernel
/-- Cell 8 at j = 3055: u = 419 + 3055*512 = 1564579, B = 901197586, arrivals 122/190. -/
theorem cell8_arrivals :
    iter 122 901197586 = 1 ∧ iter 190 8110778273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901197586 ↔ P 8110778273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 2. -/
theorem cell8_meet : iter 189 901197586 = iter 189 8110778273 := by
  decide +kernel
/-- Cell 9 at j = 3055: u = 675 + 3055*1024 = 3128995, B = 1802301202, arrivals 191/207. -/
theorem cell9_arrivals :
    iter 191 1802301202 = 1 ∧ iter 207 16220710817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1802301202 ↔ P 16220710817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 206, value 2. -/
theorem cell9_meet : iter 206 1802301202 = iter 206 16220710817 := by
  decide +kernel
/-- Cell 10 at j = 3055: u = 163 + 3055*2048 = 6256803, B = 3603918610, arrivals 143/143. -/
theorem cell10_arrivals :
    iter 143 3603918610 = 1 ∧ iter 143 32435267489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3603918610 ↔ P 32435267489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 119, value 692. -/
theorem cell10_meet : iter 119 3603918610 = iter 119 32435267489 := by
  decide +kernel
/-- Cell 11 at j = 3055: u = 1187 + 3055*4096 = 12514467, B = 7208333074, arrivals 136/201. -/
theorem cell11_arrivals :
    iter 136 7208333074 = 1 ∧ iter 201 64874997665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7208333074 ↔ P 64874997665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7208333074 ≠ iter k 64874997665 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3055: u = 7331 + 3055*8192 = 25033891, B = 14419521298, arrivals 194/202. -/
theorem cell12_arrivals :
    iter 194 14419521298 = 1 ∧ iter 202 129775691681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14419521298 ↔ P 129775691681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 14419521298 = iter 201 129775691681 := by
  decide +kernel
/-- Cell 13 at j = 3055: u = 3235 + 3055*16384 = 50056355, B = 28832460562, arrivals 127/146. -/
theorem cell13_arrivals :
    iter 127 28832460562 = 1 ∧ iter 146 259492145057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28832460562 ↔ P 259492145057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28832460562 ≠ iter k 259492145057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3055: u = 11427 + 3055*32768 = 100117667, B = 57667776274, arrivals 147/185. -/
theorem cell14_arrivals :
    iter 147 57667776274 = 1 ∧ iter 185 519009986465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57667776274 ↔ P 519009986465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 57667776274 = iter 184 519009986465 := by
  decide +kernel
/-- Cell 16 at j = 3055: u = 27811 + 3055*131072 = 400452771, B = 230660796178, arrivals 225/225. -/
theorem cell16_arrivals :
    iter 225 230660796178 = 1 ∧ iter 225 2075947165601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230660796178 ↔ P 2075947165601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 71, value 1629173. -/
theorem cell16_meet : iter 71 230660796178 = iter 71 2075947165601 := by
  decide +kernel
/-- Cell 17 at j = 3055: u = 224419 + 3055*262144 = 801074339, B = 461418819346, arrivals 180/180. -/
theorem cell17_arrivals :
    iter 180 461418819346 = 1 ∧ iter 180 4152769374113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461418819346 ↔ P 4152769374113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 85, value 1305092. -/
theorem cell17_meet : iter 85 461418819346 = iter 85 4152769374113 := by
  decide +kernel
/-- Cell 18 at j = 3055: u = 93347 + 3055*524288 = 1601793187, B = 922632875794, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 922632875794 = 1 ∧ iter 151 8303695882145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922632875794 ↔ P 8303695882145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 127, value 692. -/
theorem cell18_meet : iter 127 922632875794 = iter 127 8303695882145 := by
  decide +kernel
/-- Cell 28 at j = 3055: u = 409824419 + 3055*452984832 = 1384278486179, B = 797344408039186, arrivals 297/278. -/
theorem cell28_arrivals :
    iter 297 797344408039186 = 1 ∧ iter 278 7176099672352673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797344408039186 ↔ P 7176099672352673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 797344408039186 ≠ iter k 7176099672352673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3055: [0, 1, 3, 6, 11, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3519442 ≠ iter k 31674977 ∧
    iter k 7039378 ≠ iter k 63354401 ∧
    iter k 28161298 ≠ iter k 253451681 ∧
    iter k 225296146 ≠ iter k 2027665313 ∧
    iter k 7208333074 ≠ iter k 64874997665 ∧
    iter k 28832460562 ≠ iter k 259492145057 ∧
    iter k 797344408039186 ≠ iter k 7176099672352673 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3055
