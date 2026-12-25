set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1962.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1962, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1962 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1962.  For the 1 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1962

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










/-- Cell 0 at j = 1962: u = 0 + 1962*2 = 3924, B = 2260306, arrivals 164/164. -/
theorem cell0_arrivals :
    iter 164 2260306 = 1 ∧ iter 164 20342753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2260306 ↔ P 20342753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 52373. -/
theorem cell0_meet : iter 72 2260306 = iter 72 20342753 := by
  decide +kernel
/-- Cell 1 at j = 1962: u = 1 + 1962*4 = 7849, B = 4521106, arrivals 92/108. -/
theorem cell1_arrivals :
    iter 92 4521106 = 1 ∧ iter 108 40689953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4521106 ↔ P 40689953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 107, value 2. -/
theorem cell1_meet : iter 107 4521106 = iter 107 40689953 := by
  decide +kernel
/-- Cell 2 at j = 1962: u = 7 + 1962*8 = 15703, B = 9045010, arrivals 120/158. -/
theorem cell2_arrivals :
    iter 120 9045010 = 1 ∧ iter 158 81405089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9045010 ↔ P 81405089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 157, value 2. -/
theorem cell2_meet : iter 157 9045010 = iter 157 81405089 := by
  decide +kernel
/-- Cell 3 at j = 1962: u = 11 + 1962*16 = 31403, B = 18088210, arrivals 94/94. -/
theorem cell3_arrivals :
    iter 94 18088210 = 1 ∧ iter 94 162793889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18088210 ↔ P 162793889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 2900654. -/
theorem cell3_meet : iter 28 18088210 = iter 28 162793889 := by
  decide +kernel
/-- Cell 4 at j = 1962: u = 19 + 1962*32 = 62803, B = 36174610, arrivals 92/130. -/
theorem cell4_arrivals :
    iter 92 36174610 = 1 ∧ iter 130 325571489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36174610 ↔ P 325571489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 36174610 = iter 129 325571489 := by
  decide +kernel
/-- Cell 5 at j = 1962: u = 3 + 1962*64 = 125571, B = 72328978, arrivals 169/169. -/
theorem cell5_arrivals :
    iter 169 72328978 = 1 ∧ iter 169 650960801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72328978 ↔ P 650960801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 92, value 389. -/
theorem cell5_meet : iter 92 72328978 = iter 92 650960801 := by
  decide +kernel
/-- Cell 6 at j = 1962: u = 99 + 1962*128 = 251235, B = 144711442, arrivals 105/105. -/
theorem cell6_arrivals :
    iter 105 144711442 = 1 ∧ iter 105 1302402977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144711442 ↔ P 1302402977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 71, value 9200. -/
theorem cell6_meet : iter 71 144711442 = iter 71 1302402977 := by
  decide +kernel
/-- Cell 7 at j = 1962: u = 35 + 1962*256 = 502307, B = 289328914, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 289328914 = 1 ∧ iter 114 2603960225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289328914 ↔ P 2603960225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 54, value 40826. -/
theorem cell7_meet : iter 54 289328914 = iter 54 2603960225 := by
  decide +kernel
/-- Cell 8 at j = 1962: u = 419 + 1962*512 = 1004963, B = 578858770, arrivals 172/172. -/
theorem cell8_arrivals :
    iter 172 578858770 = 1 ∧ iter 172 5209728929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578858770 ↔ P 5209728929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 146689076. -/
theorem cell8_meet : iter 21 578858770 = iter 21 5209728929 := by
  decide +kernel
/-- Cell 9 at j = 1962: u = 675 + 1962*1024 = 2009763, B = 1157623570, arrivals 116/154. -/
theorem cell9_arrivals :
    iter 116 1157623570 = 1 ∧ iter 154 10418612129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157623570 ↔ P 10418612129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 153, value 2. -/
theorem cell9_meet : iter 153 1157623570 = iter 153 10418612129 := by
  decide +kernel
/-- Cell 10 at j = 1962: u = 163 + 1962*2048 = 4018339, B = 2314563346, arrivals 155/155. -/
theorem cell10_arrivals :
    iter 155 2314563346 = 1 ∧ iter 155 20831070113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2314563346 ↔ P 20831070113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 41, value 3669986. -/
theorem cell10_meet : iter 41 2314563346 = iter 41 20831070113 := by
  decide +kernel
/-- Cell 11 at j = 1962: u = 1187 + 1962*4096 = 8037539, B = 4629622546, arrivals 118/148. -/
theorem cell11_arrivals :
    iter 118 4629622546 = 1 ∧ iter 148 41666602913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4629622546 ↔ P 41666602913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 147, value 2. -/
theorem cell11_meet : iter 147 4629622546 = iter 147 41666602913 := by
  decide +kernel
/-- Cell 12 at j = 1962: u = 7331 + 1962*8192 = 16080035, B = 9262100242, arrivals 119/119. -/
theorem cell12_arrivals :
    iter 119 9262100242 = 1 ∧ iter 119 83358902177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9262100242 ↔ P 83358902177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 61, value 91892. -/
theorem cell12_meet : iter 61 9262100242 = iter 61 83358902177 := by
  decide +kernel
/-- Cell 13 at j = 1962: u = 3235 + 1962*16384 = 32148643, B = 18517618450, arrivals 177/177. -/
theorem cell13_arrivals :
    iter 177 18517618450 = 1 ∧ iter 177 166658566049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18517618450 ↔ P 166658566049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 29361647. -/
theorem cell13_meet : iter 41 18517618450 = iter 41 166658566049 := by
  decide +kernel
/-- Cell 14 at j = 1962: u = 11427 + 1962*32768 = 64302243, B = 37038092050, arrivals 170/162. -/
theorem cell14_arrivals :
    iter 170 37038092050 = 1 ∧ iter 162 333342828449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37038092050 ↔ P 333342828449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 169, value 2. -/
theorem cell14_meet : iter 169 37038092050 = iter 169 333342828449 := by
  decide +kernel
/-- Cell 16 at j = 1962: u = 27811 + 1962*131072 = 257191075, B = 148142059282, arrivals 142/180. -/
theorem cell16_arrivals :
    iter 142 148142059282 = 1 ∧ iter 180 1333278533537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148142059282 ↔ P 1333278533537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 148142059282 = iter 179 1333278533537 := by
  decide +kernel
/-- Cell 17 at j = 1962: u = 224419 + 1962*262144 = 514550947, B = 296381345554, arrivals 108/219. -/
theorem cell17_arrivals :
    iter 108 296381345554 = 1 ∧ iter 219 2667432109985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296381345554 ↔ P 2667432109985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 296381345554 ≠ iter k 2667432109985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1962: u = 93347 + 1962*524288 = 1028746403, B = 592557928210, arrivals 182/144. -/
theorem cell18_arrivals :
    iter 182 592557928210 = 1 ∧ iter 144 5333021353889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592557928210 ↔ P 5333021353889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 181, value 2. -/
theorem cell18_meet : iter 181 592557928210 = iter 181 5333021353889 := by
  decide +kernel
/-- Cell 28 at j = 1962: u = 409824419 + 1962*452984832 = 889166064803, B = 512159653326610, arrivals 252/252. -/
theorem cell28_arrivals :
    iter 252 512159653326610 = 1 ∧ iter 252 4609436879939489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512159653326610 ↔ P 4609436879939489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 234, value 101. -/
theorem cell28_meet : iter 234 512159653326610 = iter 234 4609436879939489 := by
  decide +kernel
/-- The 1 opposite-parity cells at j = 1962: [17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 296381345554 ≠ iter k 2667432109985 :=
  cell17_never_meet k

end GuardedOutstandingJ1962
