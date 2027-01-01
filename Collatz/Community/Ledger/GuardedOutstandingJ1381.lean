set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1381.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1381, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1381 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1381.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1381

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










/-- Cell 0 at j = 1381: u = 0 + 1381*2 = 2762, B = 1590994, arrivals 108/73. -/
theorem cell0_arrivals :
    iter 108 1590994 = 1 ∧ iter 73 14318945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1590994 ↔ P 14318945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1590994 ≠ iter k 14318945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1381: u = 1 + 1381*4 = 5525, B = 3182482, arrivals 128/128. -/
theorem cell1_arrivals :
    iter 128 3182482 = 1 ∧ iter 128 28642337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3182482 ↔ P 28642337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 46, value 4259. -/
theorem cell1_meet : iter 46 3182482 = iter 46 28642337 := by
  decide +kernel
/-- Cell 2 at j = 1381: u = 7 + 1381*8 = 11055, B = 6367762, arrivals 148/175. -/
theorem cell2_arrivals :
    iter 148 6367762 = 1 ∧ iter 175 57309857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6367762 ↔ P 57309857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6367762 ≠ iter k 57309857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1381: u = 11 + 1381*16 = 22107, B = 12733714, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 12733714 = 1 ∧ iter 149 114603425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12733714 ↔ P 114603425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 19, value 1434161. -/
theorem cell3_meet : iter 19 12733714 = iter 19 114603425 := by
  decide +kernel
/-- Cell 4 at j = 1381: u = 19 + 1381*32 = 44211, B = 25465618, arrivals 74/158. -/
theorem cell4_arrivals :
    iter 74 25465618 = 1 ∧ iter 158 229190561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25465618 ↔ P 229190561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 25465618 = iter 157 229190561 := by
  decide +kernel
/-- Cell 5 at j = 1381: u = 3 + 1381*64 = 88387, B = 50910994, arrivals 235/140. -/
theorem cell5_arrivals :
    iter 235 50910994 = 1 ∧ iter 140 458198945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50910994 ↔ P 458198945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50910994 ≠ iter k 458198945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1381: u = 99 + 1381*128 = 176867, B = 101875474, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 101875474 = 1 ∧ iter 152 916879265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101875474 ↔ P 916879265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 9681131. -/
theorem cell6_meet : iter 24 101875474 = iter 24 916879265 := by
  decide +kernel
/-- Cell 7 at j = 1381: u = 35 + 1381*256 = 353571, B = 203656978, arrivals 153/245. -/
theorem cell7_arrivals :
    iter 153 203656978 = 1 ∧ iter 245 1832912801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203656978 ↔ P 1832912801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 244, value 2. -/
theorem cell7_meet : iter 244 203656978 = iter 244 1832912801 := by
  decide +kernel
/-- Cell 8 at j = 1381: u = 419 + 1381*512 = 707491, B = 407514898, arrivals 143/246. -/
theorem cell8_arrivals :
    iter 143 407514898 = 1 ∧ iter 246 3667634081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407514898 ↔ P 3667634081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 407514898 ≠ iter k 3667634081 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1381: u = 675 + 1381*1024 = 1414819, B = 814935826, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 814935826 = 1 ∧ iter 144 7334422433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814935826 ↔ P 7334422433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 117, value 209. -/
theorem cell9_meet : iter 117 814935826 = iter 117 7334422433 := by
  decide +kernel
/-- Cell 10 at j = 1381: u = 163 + 1381*2048 = 2828451, B = 1629187858, arrivals 145/126. -/
theorem cell10_arrivals :
    iter 145 1629187858 = 1 ∧ iter 126 14662690721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1629187858 ↔ P 14662690721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1629187858 ≠ iter k 14662690721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1381: u = 1187 + 1381*4096 = 5657763, B = 3258871570, arrivals 184/111. -/
theorem cell11_arrivals :
    iter 184 3258871570 = 1 ∧ iter 111 29329844129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3258871570 ↔ P 29329844129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3258871570 ≠ iter k 29329844129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1381: u = 7331 + 1381*8192 = 11320483, B = 6520598290, arrivals 158/269. -/
theorem cell12_arrivals :
    iter 158 6520598290 = 1 ∧ iter 269 58685384609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6520598290 ↔ P 58685384609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6520598290 ≠ iter k 58685384609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1381: u = 3235 + 1381*16384 = 22629539, B = 13034614546, arrivals 83/159. -/
theorem cell13_arrivals :
    iter 83 13034614546 = 1 ∧ iter 159 117311530913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13034614546 ↔ P 117311530913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 13034614546 = iter 158 117311530913 := by
  decide +kernel
/-- Cell 14 at j = 1381: u = 11427 + 1381*32768 = 45264035, B = 26072084242, arrivals 114/114. -/
theorem cell14_arrivals :
    iter 114 26072084242 = 1 ∧ iter 114 234648758177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26072084242 ↔ P 234648758177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 261309962. -/
theorem cell14_meet : iter 32 26072084242 = iter 32 234648758177 := by
  decide +kernel
/-- Cell 16 at j = 1381: u = 27811 + 1381*131072 = 181038243, B = 104278028050, arrivals 227/151. -/
theorem cell16_arrivals :
    iter 227 104278028050 = 1 ∧ iter 151 938502252449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104278028050 ↔ P 938502252449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 104278028050 = iter 226 938502252449 := by
  decide +kernel
/-- Cell 17 at j = 1381: u = 224419 + 1381*262144 = 362245283, B = 208653283090, arrivals 152/255. -/
theorem cell17_arrivals :
    iter 152 208653283090 = 1 ∧ iter 255 1877879547809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208653283090 ↔ P 1877879547809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 208653283090 ≠ iter k 1877879547809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1381: u = 93347 + 1381*524288 = 724135075, B = 417101803282, arrivals 153/191. -/
theorem cell18_arrivals :
    iter 153 417101803282 = 1 ∧ iter 191 3753916229537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417101803282 ↔ P 3753916229537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 417101803282 = iter 190 3753916229537 := by
  decide +kernel
/-- Cell 28 at j = 1381: u = 409824419 + 1381*452984832 = 625981877411, B = 360565561388818, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 360565561388818 = 1 ∧ iter 177 3245090052499361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360565561388818 ↔ P 3245090052499361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 10731758600. -/
theorem cell28_meet : iter 61 360565561388818 = iter 61 3245090052499361 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1381: [0, 2, 5, 8, 10, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1590994 ≠ iter k 14318945 ∧
    iter k 6367762 ≠ iter k 57309857 ∧
    iter k 50910994 ≠ iter k 458198945 ∧
    iter k 407514898 ≠ iter k 3667634081 ∧
    iter k 1629187858 ≠ iter k 14662690721 ∧
    iter k 3258871570 ≠ iter k 29329844129 ∧
    iter k 6520598290 ≠ iter k 58685384609 ∧
    iter k 208653283090 ≠ iter k 1877879547809 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1381
