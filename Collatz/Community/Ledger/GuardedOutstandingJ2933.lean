set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2933.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2933, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2933 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2933.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2933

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










/-- Cell 0 at j = 2933: u = 0 + 2933*2 = 5866, B = 3378898, arrivals 125/125. -/
theorem cell0_arrivals :
    iter 125 3378898 = 1 ∧ iter 125 30410081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3378898 ↔ P 30410081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 61, value 8147. -/
theorem cell0_meet : iter 61 3378898 = iter 61 30410081 := by
  decide +kernel
/-- Cell 1 at j = 2933: u = 1 + 2933*4 = 11733, B = 6758290, arrivals 202/91. -/
theorem cell1_arrivals :
    iter 202 6758290 = 1 ∧ iter 91 60824609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6758290 ↔ P 60824609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6758290 ≠ iter k 60824609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2933: u = 7 + 2933*8 = 23471, B = 13519378, arrivals 127/65. -/
theorem cell2_arrivals :
    iter 127 13519378 = 1 ∧ iter 65 121674401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13519378 ↔ P 121674401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13519378 = iter 126 121674401 := by
  decide +kernel
/-- Cell 3 at j = 2933: u = 11 + 2933*16 = 46939, B = 27036946, arrivals 112/131. -/
theorem cell3_arrivals :
    iter 112 27036946 = 1 ∧ iter 131 243332513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27036946 ↔ P 243332513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27036946 ≠ iter k 243332513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2933: u = 19 + 2933*32 = 93875, B = 54072082, arrivals 129/129. -/
theorem cell4_arrivals :
    iter 129 54072082 = 1 ∧ iter 129 486648737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54072082 ↔ P 486648737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 162767. -/
theorem cell4_meet : iter 48 54072082 = iter 48 486648737 := by
  decide +kernel
/-- Cell 5 at j = 2933: u = 3 + 2933*64 = 187715, B = 108123922, arrivals 168/168. -/
theorem cell5_arrivals :
    iter 168 108123922 = 1 ∧ iter 168 973115297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108123922 ↔ P 973115297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 10274915. -/
theorem cell5_meet : iter 24 108123922 = iter 24 973115297 := by
  decide +kernel
/-- Cell 6 at j = 2933: u = 99 + 2933*128 = 375523, B = 216301330, arrivals 188/169. -/
theorem cell6_arrivals :
    iter 188 216301330 = 1 ∧ iter 169 1946711969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216301330 ↔ P 1946711969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 216301330 ≠ iter k 1946711969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2933: u = 35 + 2933*256 = 750883, B = 432508690, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 432508690 = 1 ∧ iter 97 3892578209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432508690 ↔ P 3892578209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 69, value 36659. -/
theorem cell7_meet : iter 69 432508690 = iter 69 3892578209 := by
  decide +kernel
/-- Cell 8 at j = 2933: u = 419 + 2933*512 = 1502115, B = 865218322, arrivals 106/136. -/
theorem cell8_arrivals :
    iter 106 865218322 = 1 ∧ iter 136 7786964897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865218322 ↔ P 7786964897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 2. -/
theorem cell8_meet : iter 135 865218322 = iter 135 7786964897 := by
  decide +kernel
/-- Cell 9 at j = 2933: u = 675 + 2933*1024 = 3004067, B = 1730342674, arrivals 256/256. -/
theorem cell9_arrivals :
    iter 256 1730342674 = 1 ∧ iter 256 15573084065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1730342674 ↔ P 15573084065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 123324626. -/
theorem cell9_meet : iter 26 1730342674 = iter 26 15573084065 := by
  decide +kernel
/-- Cell 10 at j = 2933: u = 163 + 2933*2048 = 6006947, B = 3460001554, arrivals 154/211. -/
theorem cell10_arrivals :
    iter 154 3460001554 = 1 ∧ iter 211 31140013985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3460001554 ↔ P 31140013985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3460001554 ≠ iter k 31140013985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2933: u = 1187 + 2933*4096 = 12014755, B = 6920498962, arrivals 155/212. -/
theorem cell11_arrivals :
    iter 155 6920498962 = 1 ∧ iter 212 62284490657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6920498962 ↔ P 62284490657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6920498962 ≠ iter k 62284490657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2933: u = 7331 + 2933*8192 = 24034467, B = 13843853074, arrivals 183/137. -/
theorem cell12_arrivals :
    iter 183 13843853074 = 1 ∧ iter 137 124594677665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13843853074 ↔ P 124594677665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 13843853074 = iter 182 124594677665 := by
  decide +kernel
/-- Cell 13 at j = 2933: u = 3235 + 2933*16384 = 48057507, B = 27681124114, arrivals 214/176. -/
theorem cell13_arrivals :
    iter 214 27681124114 = 1 ∧ iter 176 249130117025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27681124114 ↔ P 249130117025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 27681124114 = iter 213 249130117025 := by
  decide +kernel
/-- Cell 14 at j = 2933: u = 11427 + 2933*32768 = 96119971, B = 55365103378, arrivals 215/204. -/
theorem cell14_arrivals :
    iter 215 55365103378 = 1 ∧ iter 204 498285930401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55365103378 ↔ P 498285930401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55365103378 ≠ iter k 498285930401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2933: u = 27811 + 2933*131072 = 384461987, B = 221450104594, arrivals 76/301. -/
theorem cell16_arrivals :
    iter 76 221450104594 = 1 ∧ iter 301 1993050941345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221450104594 ↔ P 1993050941345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 221450104594 ≠ iter k 1993050941345 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2933: u = 224419 + 2933*262144 = 769092771, B = 442997436178, arrivals 142/188. -/
theorem cell17_arrivals :
    iter 142 442997436178 = 1 ∧ iter 188 3986976925601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442997436178 ↔ P 3986976925601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 442997436178 = iter 187 3986976925601 := by
  decide +kernel
/-- Cell 18 at j = 2933: u = 93347 + 2933*524288 = 1537830051, B = 885790109458, arrivals 189/162. -/
theorem cell18_arrivals :
    iter 189 885790109458 = 1 ∧ iter 162 7972110985121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885790109458 ↔ P 7972110985121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 885790109458 ≠ iter k 7972110985121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2933: u = 409824419 + 2933*452984832 = 1329014336675, B = 765512257924882, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 765512257924882 = 1 ∧ iter 205 6889610321323937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765512257924882 ↔ P 6889610321323937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 21336342293. -/
theorem cell28_meet : iter 50 765512257924882 = iter 50 6889610321323937 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2933: [1, 3, 6, 10, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6758290 ≠ iter k 60824609 ∧
    iter k 27036946 ≠ iter k 243332513 ∧
    iter k 216301330 ≠ iter k 1946711969 ∧
    iter k 3460001554 ≠ iter k 31140013985 ∧
    iter k 6920498962 ≠ iter k 62284490657 ∧
    iter k 55365103378 ≠ iter k 498285930401 ∧
    iter k 221450104594 ≠ iter k 1993050941345 ∧
    iter k 885790109458 ≠ iter k 7972110985121 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2933
