set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 579.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 579, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 579 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 579.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ579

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










/-- Cell 0 at j = 579: u = 0 + 579*2 = 1158, B = 667090, arrivals 64/64. -/
theorem cell0_arrivals :
    iter 64 667090 = 1 ∧ iter 64 6003809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667090 ↔ P 6003809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 28, value 35660. -/
theorem cell0_meet : iter 28 667090 = iter 28 6003809 := by
  decide +kernel
/-- Cell 1 at j = 579: u = 1 + 579*4 = 2317, B = 1334674, arrivals 65/65. -/
theorem cell1_arrivals :
    iter 65 1334674 = 1 ∧ iter 65 12012065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1334674 ↔ P 12012065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 2117. -/
theorem cell1_meet : iter 41 1334674 = iter 41 12012065 := by
  decide +kernel
/-- Cell 2 at j = 579: u = 7 + 579*8 = 4639, B = 2672146, arrivals 80/188. -/
theorem cell2_arrivals :
    iter 80 2672146 = 1 ∧ iter 188 24049313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2672146 ↔ P 24049313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 187, value 2. -/
theorem cell2_meet : iter 187 2672146 = iter 187 24049313 := by
  decide +kernel
/-- Cell 3 at j = 579: u = 11 + 579*16 = 9275, B = 5342482, arrivals 113/151. -/
theorem cell3_arrivals :
    iter 113 5342482 = 1 ∧ iter 151 48082337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5342482 ↔ P 48082337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 150, value 2. -/
theorem cell3_meet : iter 150 5342482 = iter 150 48082337 := by
  decide +kernel
/-- Cell 4 at j = 579: u = 19 + 579*32 = 18547, B = 10683154, arrivals 98/114. -/
theorem cell4_arrivals :
    iter 98 10683154 = 1 ∧ iter 114 96148385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10683154 ↔ P 96148385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 113, value 2. -/
theorem cell4_meet : iter 113 10683154 = iter 113 96148385 := by
  decide +kernel
/-- Cell 5 at j = 579: u = 3 + 579*64 = 37059, B = 21346066, arrivals 72/115. -/
theorem cell5_arrivals :
    iter 72 21346066 = 1 ∧ iter 115 192114593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21346066 ↔ P 192114593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 21346066 ≠ iter k 192114593 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 579: u = 99 + 579*128 = 74211, B = 42745618, arrivals 154/116. -/
theorem cell6_arrivals :
    iter 154 42745618 = 1 ∧ iter 116 384710561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42745618 ↔ P 384710561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 153, value 2. -/
theorem cell6_meet : iter 153 42745618 = iter 153 384710561 := by
  decide +kernel
/-- Cell 7 at j = 579: u = 35 + 579*256 = 148259, B = 85397266, arrivals 174/117. -/
theorem cell7_arrivals :
    iter 174 85397266 = 1 ∧ iter 117 768575393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85397266 ↔ P 768575393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 85397266 ≠ iter k 768575393 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 579: u = 419 + 579*512 = 296867, B = 170995474, arrivals 102/86. -/
theorem cell8_arrivals :
    iter 102 170995474 = 1 ∧ iter 86 1538959265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170995474 ↔ P 1538959265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 101, value 2. -/
theorem cell8_meet : iter 101 170995474 = iter 101 1538959265 := by
  decide +kernel
/-- Cell 9 at j = 579: u = 675 + 579*1024 = 593571, B = 341896978, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 341896978 = 1 ∧ iter 103 3077072801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341896978 ↔ P 3077072801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 97, value 20. -/
theorem cell9_meet : iter 97 341896978 = iter 97 3077072801 := by
  decide +kernel
/-- Cell 10 at j = 579: u = 163 + 579*2048 = 1185955, B = 683110162, arrivals 142/177. -/
theorem cell10_arrivals :
    iter 142 683110162 = 1 ∧ iter 177 6147991457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683110162 ↔ P 6147991457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 683110162 ≠ iter k 6147991457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 579: u = 1187 + 579*4096 = 2372771, B = 1366716178, arrivals 178/143. -/
theorem cell11_arrivals :
    iter 178 1366716178 = 1 ∧ iter 143 12300445601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1366716178 ↔ P 12300445601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1366716178 ≠ iter k 12300445601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 579: u = 7331 + 579*8192 = 4750499, B = 2736287506, arrivals 198/244. -/
theorem cell12_arrivals :
    iter 198 2736287506 = 1 ∧ iter 244 24626587553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2736287506 ↔ P 24626587553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 243, value 2. -/
theorem cell12_meet : iter 243 2736287506 = iter 243 24626587553 := by
  decide +kernel
/-- Cell 13 at j = 579: u = 3235 + 579*16384 = 9489571, B = 5465992978, arrivals 191/145. -/
theorem cell13_arrivals :
    iter 191 5465992978 = 1 ∧ iter 145 49193936801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5465992978 ↔ P 49193936801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 5465992978 = iter 190 49193936801 := by
  decide +kernel
/-- Cell 14 at j = 579: u = 11427 + 579*32768 = 18984099, B = 10934841106, arrivals 181/173. -/
theorem cell14_arrivals :
    iter 181 10934841106 = 1 ∧ iter 173 98413569953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10934841106 ↔ P 98413569953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 10934841106 = iter 180 98413569953 := by
  decide +kernel
/-- Cell 16 at j = 579: u = 27811 + 579*131072 = 75918499, B = 43729055506, arrivals 183/210. -/
theorem cell16_arrivals :
    iter 183 43729055506 = 1 ∧ iter 210 393561499553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43729055506 ↔ P 393561499553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 43729055506 ≠ iter k 393561499553 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 579: u = 224419 + 579*262144 = 152005795, B = 87555338002, arrivals 100/157. -/
theorem cell17_arrivals :
    iter 100 87555338002 = 1 ∧ iter 157 787998042017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87555338002 ↔ P 787998042017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 87555338002 ≠ iter k 787998042017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 579: u = 93347 + 579*524288 = 303656099, B = 174905913106, arrivals 96/150. -/
theorem cell18_arrivals :
    iter 96 174905913106 = 1 ∧ iter 150 1574153217953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174905913106 ↔ P 1574153217953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 2. -/
theorem cell18_meet : iter 149 174905913106 = iter 149 1574153217953 := by
  decide +kernel
/-- Cell 28 at j = 579: u = 409824419 + 579*452984832 = 262688042147, B = 151308312276754, arrivals 171/171. -/
theorem cell28_arrivals :
    iter 171 151308312276754 = 1 ∧ iter 171 1361774810490785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151308312276754 ↔ P 1361774810490785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 151, value 3584. -/
theorem cell28_meet : iter 151 151308312276754 = iter 151 1361774810490785 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 579: [5, 7, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21346066 ≠ iter k 192114593 ∧
    iter k 85397266 ≠ iter k 768575393 ∧
    iter k 683110162 ≠ iter k 6147991457 ∧
    iter k 1366716178 ≠ iter k 12300445601 ∧
    iter k 43729055506 ≠ iter k 393561499553 ∧
    iter k 87555338002 ≠ iter k 787998042017 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ579
