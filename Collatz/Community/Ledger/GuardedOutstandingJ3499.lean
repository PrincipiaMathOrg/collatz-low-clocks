set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3499.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3499, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3499 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3499.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3499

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










/-- Cell 0 at j = 3499: u = 0 + 3499*2 = 6998, B = 4030930, arrivals 168/92. -/
theorem cell0_arrivals :
    iter 168 4030930 = 1 ∧ iter 92 36278369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4030930 ↔ P 36278369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4030930 = iter 167 36278369 := by
  decide +kernel
/-- Cell 1 at j = 3499: u = 1 + 3499*4 = 13997, B = 8062354, arrivals 66/93. -/
theorem cell1_arrivals :
    iter 66 8062354 = 1 ∧ iter 93 72561185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8062354 ↔ P 72561185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8062354 ≠ iter k 72561185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3499: u = 7 + 3499*8 = 27999, B = 16127506, arrivals 170/97. -/
theorem cell2_arrivals :
    iter 170 16127506 = 1 ∧ iter 97 145147553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16127506 ↔ P 145147553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16127506 ≠ iter k 145147553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3499: u = 11 + 3499*16 = 55995, B = 32253202, arrivals 95/163. -/
theorem cell3_arrivals :
    iter 95 32253202 = 1 ∧ iter 163 290278817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32253202 ↔ P 290278817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 32253202 = iter 162 290278817 := by
  decide +kernel
/-- Cell 4 at j = 3499: u = 19 + 3499*32 = 111987, B = 64504594, arrivals 134/210. -/
theorem cell4_arrivals :
    iter 134 64504594 = 1 ∧ iter 210 580541345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64504594 ↔ P 580541345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 209, value 2. -/
theorem cell4_meet : iter 209 64504594 = iter 209 580541345 := by
  decide +kernel
/-- Cell 5 at j = 3499: u = 3 + 3499*64 = 223939, B = 128988946, arrivals 238/146. -/
theorem cell5_arrivals :
    iter 238 128988946 = 1 ∧ iter 146 1160900513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128988946 ↔ P 1160900513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 237, value 2. -/
theorem cell5_meet : iter 237 128988946 = iter 237 1160900513 := by
  decide +kernel
/-- Cell 6 at j = 3499: u = 99 + 3499*128 = 447971, B = 258031378, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 258031378 = 1 ∧ iter 174 2322282401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258031378 ↔ P 2322282401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 81, value 1298. -/
theorem cell6_meet : iter 81 258031378 = iter 81 2322282401 := by
  decide +kernel
/-- Cell 7 at j = 3499: u = 35 + 3499*256 = 895779, B = 515968786, arrivals 240/240. -/
theorem cell7_arrivals :
    iter 240 515968786 = 1 ∧ iter 240 4643719073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515968786 ↔ P 4643719073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 261504146. -/
theorem cell7_meet : iter 20 515968786 = iter 20 4643719073 := by
  decide +kernel
/-- Cell 8 at j = 3499: u = 419 + 3499*512 = 1791907, B = 1032138514, arrivals 100/176. -/
theorem cell8_arrivals :
    iter 100 1032138514 = 1 ∧ iter 176 9289246625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1032138514 ↔ P 9289246625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 1032138514 = iter 175 9289246625 := by
  decide +kernel
/-- Cell 9 at j = 3499: u = 675 + 3499*1024 = 3583651, B = 2064183058, arrivals 242/139. -/
theorem cell9_arrivals :
    iter 242 2064183058 = 1 ∧ iter 139 18577647521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2064183058 ↔ P 18577647521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2064183058 ≠ iter k 18577647521 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3499: u = 163 + 3499*2048 = 7166115, B = 4127682322, arrivals 151/140. -/
theorem cell10_arrivals :
    iter 151 4127682322 = 1 ∧ iter 140 37149140897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4127682322 ↔ P 37149140897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4127682322 ≠ iter k 37149140897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3499: u = 1187 + 3499*4096 = 14333091, B = 8255860498, arrivals 225/255. -/
theorem cell11_arrivals :
    iter 225 8255860498 = 1 ∧ iter 255 74302744481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8255860498 ↔ P 74302744481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 254, value 2. -/
theorem cell11_meet : iter 254 8255860498 = iter 254 74302744481 := by
  decide +kernel
/-- Cell 12 at j = 3499: u = 7331 + 3499*8192 = 28671139, B = 16514576146, arrivals 180/226. -/
theorem cell12_arrivals :
    iter 180 16514576146 = 1 ∧ iter 226 148631185313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16514576146 ↔ P 148631185313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 16514576146 = iter 225 148631185313 := by
  decide +kernel
/-- Cell 13 at j = 3499: u = 3235 + 3499*16384 = 57330851, B = 33022570258, arrivals 246/246. -/
theorem cell13_arrivals :
    iter 246 33022570258 = 1 ∧ iter 246 297203132321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33022570258 ↔ P 297203132321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 78, value 442793. -/
theorem cell13_meet : iter 78 33022570258 = iter 78 297203132321 := by
  decide +kernel
/-- Cell 14 at j = 3499: u = 11427 + 3499*32768 = 114666659, B = 66047995666, arrivals 182/174. -/
theorem cell14_arrivals :
    iter 182 66047995666 = 1 ∧ iter 174 594431960993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66047995666 ↔ P 594431960993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 66047995666 = iter 181 594431960993 := by
  decide +kernel
/-- Cell 16 at j = 3499: u = 27811 + 3499*131072 = 458648739, B = 264181673746, arrivals 146/230. -/
theorem cell16_arrivals :
    iter 146 264181673746 = 1 ∧ iter 230 2377635063713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264181673746 ↔ P 2377635063713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 229, value 2. -/
theorem cell16_meet : iter 229 264181673746 = iter 229 2377635063713 := by
  decide +kernel
/-- Cell 17 at j = 3499: u = 224419 + 3499*262144 = 917466275, B = 528460574482, arrivals 112/223. -/
theorem cell17_arrivals :
    iter 112 528460574482 = 1 ∧ iter 223 4756145170337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528460574482 ↔ P 4756145170337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 528460574482 ≠ iter k 4756145170337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3499: u = 93347 + 3499*524288 = 1834577059, B = 1056716386066, arrivals 251/270. -/
theorem cell18_arrivals :
    iter 251 1056716386066 = 1 ∧ iter 270 9510447474593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056716386066 ↔ P 9510447474593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1056716386066 ≠ iter k 9510447474593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3499: u = 409824419 + 3499*452984832 = 1585403751587, B = 913192560914194, arrivals 237/237. -/
theorem cell28_arrivals :
    iter 237 913192560914194 = 1 ∧ iter 237 8218733048227745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913192560914194 ↔ P 8218733048227745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 214513122350. -/
theorem cell28_meet : iter 39 913192560914194 = iter 39 8218733048227745 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3499: [1, 2, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8062354 ≠ iter k 72561185 ∧
    iter k 16127506 ≠ iter k 145147553 ∧
    iter k 2064183058 ≠ iter k 18577647521 ∧
    iter k 4127682322 ≠ iter k 37149140897 ∧
    iter k 528460574482 ≠ iter k 4756145170337 ∧
    iter k 1056716386066 ≠ iter k 9510447474593 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3499
