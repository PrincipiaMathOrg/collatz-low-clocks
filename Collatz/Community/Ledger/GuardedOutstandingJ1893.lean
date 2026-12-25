set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1893.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1893, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1893 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1893.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1893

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










/-- Cell 0 at j = 1893: u = 0 + 1893*2 = 3786, B = 2180818, arrivals 137/175. -/
theorem cell0_arrivals :
    iter 137 2180818 = 1 ∧ iter 175 19627361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2180818 ↔ P 19627361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 174, value 2. -/
theorem cell0_meet : iter 174 2180818 = iter 174 19627361 := by
  decide +kernel
/-- Cell 1 at j = 1893: u = 1 + 1893*4 = 7573, B = 4362130, arrivals 100/138. -/
theorem cell1_arrivals :
    iter 100 4362130 = 1 ∧ iter 138 39259169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4362130 ↔ P 39259169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 4362130 = iter 137 39259169 := by
  decide +kernel
/-- Cell 2 at j = 1893: u = 7 + 1893*8 = 15151, B = 8727058, arrivals 101/120. -/
theorem cell2_arrivals :
    iter 101 8727058 = 1 ∧ iter 120 78543521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8727058 ↔ P 78543521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8727058 ≠ iter k 78543521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1893: u = 11 + 1893*16 = 30299, B = 17452306, arrivals 132/132. -/
theorem cell3_arrivals :
    iter 132 17452306 = 1 ∧ iter 132 157070753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17452306 ↔ P 157070753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 19, value 1965602. -/
theorem cell3_meet : iter 19 17452306 = iter 19 157070753 := by
  decide +kernel
/-- Cell 4 at j = 1893: u = 19 + 1893*32 = 60595, B = 34902802, arrivals 133/225. -/
theorem cell4_arrivals :
    iter 133 34902802 = 1 ∧ iter 225 314125217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34902802 ↔ P 314125217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 224, value 2. -/
theorem cell4_meet : iter 224 34902802 = iter 224 314125217 := by
  decide +kernel
/-- Cell 5 at j = 1893: u = 3 + 1893*64 = 121155, B = 69785362, arrivals 207/207. -/
theorem cell5_arrivals :
    iter 207 69785362 = 1 ∧ iter 207 628068257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69785362 ↔ P 628068257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 10622603. -/
theorem cell5_meet : iter 36 69785362 = iter 36 628068257 := by
  decide +kernel
/-- Cell 6 at j = 1893: u = 99 + 1893*128 = 242403, B = 139624210, arrivals 208/208. -/
theorem cell6_arrivals :
    iter 208 139624210 = 1 ∧ iter 208 1256617889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139624210 ↔ P 1256617889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 44780708. -/
theorem cell6_meet : iter 27 139624210 = iter 27 1256617889 := by
  decide +kernel
/-- Cell 7 at j = 1893: u = 35 + 1893*256 = 484643, B = 279154450, arrivals 106/125. -/
theorem cell7_arrivals :
    iter 106 279154450 = 1 ∧ iter 125 2512390049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279154450 ↔ P 2512390049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 279154450 ≠ iter k 2512390049 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1893: u = 419 + 1893*512 = 969635, B = 558509842, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 558509842 = 1 ∧ iter 107 5026588577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558509842 ↔ P 5026588577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 1328366. -/
theorem cell8_meet : iter 42 558509842 = iter 42 5026588577 := by
  decide +kernel
/-- Cell 9 at j = 1893: u = 675 + 1893*1024 = 1939107, B = 1116925714, arrivals 108/127. -/
theorem cell9_arrivals :
    iter 108 1116925714 = 1 ∧ iter 127 10052331425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116925714 ↔ P 10052331425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1116925714 ≠ iter k 10052331425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1893: u = 163 + 1893*2048 = 3877027, B = 2233167634, arrivals 212/185. -/
theorem cell10_arrivals :
    iter 212 2233167634 = 1 ∧ iter 185 20098508705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2233167634 ↔ P 20098508705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2233167634 ≠ iter k 20098508705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1893: u = 1187 + 1893*4096 = 7754915, B = 4466831122, arrivals 156/186. -/
theorem cell11_arrivals :
    iter 156 4466831122 = 1 ∧ iter 186 40201480097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4466831122 ↔ P 40201480097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 4466831122 = iter 185 40201480097 := by
  decide +kernel
/-- Cell 12 at j = 1893: u = 7331 + 1893*8192 = 15514787, B = 8936517394, arrivals 130/130. -/
theorem cell12_arrivals :
    iter 130 8936517394 = 1 ∧ iter 130 80428656545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8936517394 ↔ P 80428656545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 95, value 53984. -/
theorem cell12_meet : iter 95 8936517394 = iter 95 80428656545 := by
  decide +kernel
/-- Cell 13 at j = 1893: u = 3235 + 1893*16384 = 31018147, B = 17866452754, arrivals 131/234. -/
theorem cell13_arrivals :
    iter 131 17866452754 = 1 ∧ iter 234 160798074785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17866452754 ↔ P 160798074785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17866452754 ≠ iter k 160798074785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1893: u = 11427 + 1893*32768 = 62041251, B = 35735760658, arrivals 132/132. -/
theorem cell14_arrivals :
    iter 132 35735760658 = 1 ∧ iter 132 321621845921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35735760658 ↔ P 321621845921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 75550448. -/
theorem cell14_meet : iter 39 35735760658 = iter 39 321621845921 := by
  decide +kernel
/-- Cell 16 at j = 1893: u = 27811 + 1893*131072 = 248147107, B = 142932733714, arrivals 191/161. -/
theorem cell16_arrivals :
    iter 191 142932733714 = 1 ∧ iter 161 1286394603425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142932733714 ↔ P 1286394603425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 190, value 2. -/
theorem cell16_meet : iter 190 142932733714 = iter 190 1286394603425 := by
  decide +kernel
/-- Cell 17 at j = 1893: u = 224419 + 1893*262144 = 496463011, B = 285962694418, arrivals 219/192. -/
theorem cell17_arrivals :
    iter 219 285962694418 = 1 ∧ iter 192 2573664249761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285962694418 ↔ P 2573664249761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 285962694418 ≠ iter k 2573664249761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1893: u = 93347 + 1893*524288 = 992570531, B = 571720625938, arrivals 136/193. -/
theorem cell18_arrivals :
    iter 136 571720625938 = 1 ∧ iter 193 5145485633441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571720625938 ↔ P 5145485633441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 571720625938 ≠ iter k 5145485633441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1893: u = 409824419 + 1893*452984832 = 857910111395, B = 494156224163602, arrivals 290/244. -/
theorem cell28_arrivals :
    iter 290 494156224163602 = 1 ∧ iter 244 4447406017472417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494156224163602 ↔ P 4447406017472417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 289, value 2. -/
theorem cell28_meet : iter 289 494156224163602 = iter 289 4447406017472417 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1893: [2, 7, 9, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8727058 ≠ iter k 78543521 ∧
    iter k 279154450 ≠ iter k 2512390049 ∧
    iter k 1116925714 ≠ iter k 10052331425 ∧
    iter k 2233167634 ≠ iter k 20098508705 ∧
    iter k 17866452754 ≠ iter k 160798074785 ∧
    iter k 285962694418 ≠ iter k 2573664249761 ∧
    iter k 571720625938 ≠ iter k 5145485633441 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1893
