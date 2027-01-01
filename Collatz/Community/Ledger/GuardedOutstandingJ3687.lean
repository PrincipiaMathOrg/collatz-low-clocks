set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3687.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3687, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3687 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3687.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3687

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










/-- Cell 0 at j = 3687: u = 0 + 3687*2 = 7374, B = 4247506, arrivals 187/73. -/
theorem cell0_arrivals :
    iter 187 4247506 = 1 ∧ iter 73 38227553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4247506 ↔ P 38227553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 186, value 2. -/
theorem cell0_meet : iter 186 4247506 = iter 186 38227553 := by
  decide +kernel
/-- Cell 1 at j = 3687: u = 1 + 3687*4 = 14749, B = 8495506, arrivals 74/215. -/
theorem cell1_arrivals :
    iter 74 8495506 = 1 ∧ iter 215 76459553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8495506 ↔ P 76459553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8495506 ≠ iter k 76459553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3687: u = 7 + 3687*8 = 29503, B = 16993810, arrivals 159/75. -/
theorem cell2_arrivals :
    iter 159 16993810 = 1 ∧ iter 75 152944289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16993810 ↔ P 152944289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 16993810 = iter 158 152944289 := by
  decide +kernel
/-- Cell 3 at j = 3687: u = 11 + 3687*16 = 59003, B = 33985810, arrivals 76/160. -/
theorem cell3_arrivals :
    iter 76 33985810 = 1 ∧ iter 160 305872289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33985810 ↔ P 305872289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 159, value 2. -/
theorem cell3_meet : iter 159 33985810 = iter 159 305872289 := by
  decide +kernel
/-- Cell 4 at j = 3687: u = 19 + 3687*32 = 118003, B = 67969810, arrivals 180/199. -/
theorem cell4_arrivals :
    iter 180 67969810 = 1 ∧ iter 199 611728289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67969810 ↔ P 611728289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67969810 ≠ iter k 611728289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3687: u = 3 + 3687*64 = 235971, B = 135919378, arrivals 181/181. -/
theorem cell5_arrivals :
    iter 181 135919378 = 1 ∧ iter 181 1223274401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135919378 ↔ P 1223274401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 2043398. -/
theorem cell5_meet : iter 33 135919378 = iter 33 1223274401 := by
  decide +kernel
/-- Cell 6 at j = 3687: u = 99 + 3687*128 = 472035, B = 271892242, arrivals 182/144. -/
theorem cell6_arrivals :
    iter 182 271892242 = 1 ∧ iter 144 2447030177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271892242 ↔ P 2447030177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 271892242 = iter 181 2447030177 := by
  decide +kernel
/-- Cell 7 at j = 3687: u = 35 + 3687*256 = 943907, B = 543690514, arrivals 183/80. -/
theorem cell7_arrivals :
    iter 183 543690514 = 1 ∧ iter 80 4893214625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543690514 ↔ P 4893214625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 543690514 ≠ iter k 4893214625 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3687: u = 419 + 3687*512 = 1888163, B = 1087581970, arrivals 81/222. -/
theorem cell8_arrivals :
    iter 81 1087581970 = 1 ∧ iter 222 9788237729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087581970 ↔ P 9788237729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1087581970 ≠ iter k 9788237729 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3687: u = 675 + 3687*1024 = 3776163, B = 2175069970, arrivals 147/109. -/
theorem cell9_arrivals :
    iter 147 2175069970 = 1 ∧ iter 109 19575629729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2175069970 ↔ P 19575629729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 2175069970 = iter 146 19575629729 := by
  decide +kernel
/-- Cell 10 at j = 3687: u = 163 + 3687*2048 = 7551139, B = 4349456146, arrivals 186/186. -/
theorem cell10_arrivals :
    iter 186 4349456146 = 1 ∧ iter 186 39145105313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4349456146 ↔ P 39145105313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 93, value 1298. -/
theorem cell10_meet : iter 93 4349456146 = iter 93 39145105313 := by
  decide +kernel
/-- Cell 11 at j = 3687: u = 1187 + 3687*4096 = 15103139, B = 8699408146, arrivals 168/187. -/
theorem cell11_arrivals :
    iter 168 8699408146 = 1 ∧ iter 187 78294673313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8699408146 ↔ P 78294673313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8699408146 ≠ iter k 78294673313 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3687: u = 7331 + 3687*8192 = 30211235, B = 17401671442, arrivals 188/226. -/
theorem cell12_arrivals :
    iter 188 17401671442 = 1 ∧ iter 226 156615042977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17401671442 ↔ P 156615042977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 17401671442 = iter 225 156615042977 := by
  decide +kernel
/-- Cell 13 at j = 3687: u = 3235 + 3687*16384 = 60411043, B = 34796760850, arrivals 116/116. -/
theorem cell13_arrivals :
    iter 116 34796760850 = 1 ∧ iter 116 313170847649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34796760850 ↔ P 313170847649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 71, value 245774. -/
theorem cell13_meet : iter 71 34796760850 = iter 71 313170847649 := by
  decide +kernel
/-- Cell 14 at j = 3687: u = 11427 + 3687*32768 = 120827043, B = 69596376850, arrivals 228/228. -/
theorem cell14_arrivals :
    iter 228 69596376850 = 1 ∧ iter 228 626367391649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69596376850 ↔ P 626367391649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 182. -/
theorem cell14_meet : iter 168 69596376850 = iter 168 626367391649 := by
  decide +kernel
/-- Cell 16 at j = 3687: u = 27811 + 3687*131072 = 483290275, B = 278375198482, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 278375198482 = 1 ∧ iter 192 2505376786337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278375198482 ↔ P 2505376786337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 545546. -/
theorem cell16_meet : iter 57 278375198482 = iter 57 2505376786337 := by
  decide +kernel
/-- Cell 17 at j = 3687: u = 224419 + 3687*262144 = 966749347, B = 556847623954, arrivals 185/231. -/
theorem cell17_arrivals :
    iter 185 556847623954 = 1 ∧ iter 231 5011628615585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556847623954 ↔ P 5011628615585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 556847623954 = iter 230 5011628615585 := by
  decide +kernel
/-- Cell 18 at j = 3687: u = 93347 + 3687*524288 = 1933143203, B = 1113490485010, arrivals 194/213. -/
theorem cell18_arrivals :
    iter 194 1113490485010 = 1 ∧ iter 213 10021414365089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113490485010 ↔ P 10021414365089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1113490485010 ≠ iter k 10021414365089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3687: u = 409824419 + 3687*452984832 = 1670564900003, B = 962245382401810, arrivals 283/237. -/
theorem cell28_arrivals :
    iter 283 962245382401810 = 1 ∧ iter 237 8660208441616289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962245382401810 ↔ P 8660208441616289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 282, value 2. -/
theorem cell28_meet : iter 282 962245382401810 = iter 282 8660208441616289 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3687: [1, 4, 7, 8, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8495506 ≠ iter k 76459553 ∧
    iter k 67969810 ≠ iter k 611728289 ∧
    iter k 543690514 ≠ iter k 4893214625 ∧
    iter k 1087581970 ≠ iter k 9788237729 ∧
    iter k 8699408146 ≠ iter k 78294673313 ∧
    iter k 1113490485010 ≠ iter k 10021414365089 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3687
