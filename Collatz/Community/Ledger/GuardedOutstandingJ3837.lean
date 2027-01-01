set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3837.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3837, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3837 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3837.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3837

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










/-- Cell 0 at j = 3837: u = 0 + 3837*2 = 7674, B = 4420306, arrivals 92/203. -/
theorem cell0_arrivals :
    iter 92 4420306 = 1 ∧ iter 203 39782753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4420306 ↔ P 39782753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4420306 ≠ iter k 39782753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3837: u = 1 + 3837*4 = 15349, B = 8841106, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 8841106 = 1 ∧ iter 101 79569953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8841106 ↔ P 79569953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 22457. -/
theorem cell1_meet : iter 53 8841106 = iter 53 79569953 := by
  decide +kernel
/-- Cell 2 at j = 3837: u = 7 + 3837*8 = 30703, B = 17685010, arrivals 83/186. -/
theorem cell2_arrivals :
    iter 83 17685010 = 1 ∧ iter 186 159165089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17685010 ↔ P 159165089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17685010 ≠ iter k 159165089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3837: u = 11 + 3837*16 = 61403, B = 35368210, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 35368210 = 1 ∧ iter 160 318313889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35368210 ↔ P 318313889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 4481345. -/
theorem cell3_meet : iter 22 35368210 = iter 22 318313889 := by
  decide +kernel
/-- Cell 4 at j = 3837: u = 19 + 3837*32 = 122803, B = 70734610, arrivals 69/169. -/
theorem cell4_arrivals :
    iter 69 70734610 = 1 ∧ iter 169 636611489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70734610 ↔ P 636611489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 70734610 = iter 168 636611489 := by
  decide +kernel
/-- Cell 5 at j = 3837: u = 3 + 3837*64 = 245571, B = 141448978, arrivals 208/162. -/
theorem cell5_arrivals :
    iter 208 141448978 = 1 ∧ iter 162 1273040801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141448978 ↔ P 1273040801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 207, value 2. -/
theorem cell5_meet : iter 207 141448978 = iter 207 1273040801 := by
  decide +kernel
/-- Cell 6 at j = 3837: u = 99 + 3837*128 = 491235, B = 282951442, arrivals 209/190. -/
theorem cell6_arrivals :
    iter 209 282951442 = 1 ∧ iter 190 2546562977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282951442 ↔ P 2546562977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 282951442 ≠ iter k 2546562977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3837: u = 35 + 3837*256 = 982307, B = 565808914, arrivals 134/210. -/
theorem cell7_arrivals :
    iter 134 565808914 = 1 ∧ iter 210 5092280225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565808914 ↔ P 5092280225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 209, value 2. -/
theorem cell7_meet : iter 209 565808914 = iter 209 5092280225 := by
  decide +kernel
/-- Cell 8 at j = 3837: u = 419 + 3837*512 = 1964963, B = 1131818770, arrivals 108/192. -/
theorem cell8_arrivals :
    iter 108 1131818770 = 1 ∧ iter 192 10186368929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131818770 ↔ P 10186368929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 191, value 2. -/
theorem cell8_meet : iter 191 1131818770 = iter 191 10186368929 := by
  decide +kernel
/-- Cell 9 at j = 3837: u = 675 + 3837*1024 = 3929763, B = 2263543570, arrivals 128/174. -/
theorem cell9_arrivals :
    iter 128 2263543570 = 1 ∧ iter 174 20371892129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2263543570 ↔ P 20371892129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 2263543570 = iter 173 20371892129 := by
  decide +kernel
/-- Cell 10 at j = 3837: u = 163 + 3837*2048 = 7858339, B = 4526403346, arrivals 175/259. -/
theorem cell10_arrivals :
    iter 175 4526403346 = 1 ∧ iter 259 40737630113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4526403346 ↔ P 40737630113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 258, value 2. -/
theorem cell10_meet : iter 258 4526403346 = iter 258 40737630113 := by
  decide +kernel
/-- Cell 11 at j = 3837: u = 1187 + 3837*4096 = 15717539, B = 9053302546, arrivals 130/176. -/
theorem cell11_arrivals :
    iter 130 9053302546 = 1 ∧ iter 176 81479722913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9053302546 ↔ P 81479722913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9053302546 = iter 175 81479722913 := by
  decide +kernel
/-- Cell 12 at j = 3837: u = 7331 + 3837*8192 = 31440035, B = 18109460242, arrivals 93/196. -/
theorem cell12_arrivals :
    iter 93 18109460242 = 1 ∧ iter 196 162985142177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18109460242 ↔ P 162985142177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18109460242 ≠ iter k 162985142177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3837: u = 3235 + 3837*16384 = 62868643, B = 36212338450, arrivals 216/216. -/
theorem cell13_arrivals :
    iter 216 36212338450 = 1 ∧ iter 216 325911046049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36212338450 ↔ P 325911046049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 1277408. -/
theorem cell13_meet : iter 56 36212338450 = iter 56 325911046049 := by
  decide +kernel
/-- Cell 14 at j = 3837: u = 11427 + 3837*32768 = 125742243, B = 72427532050, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 72427532050 = 1 ∧ iter 133 651847788449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72427532050 ↔ P 651847788449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 77, value 647444. -/
theorem cell14_meet : iter 77 72427532050 = iter 77 651847788449 := by
  decide +kernel
/-- Cell 16 at j = 3837: u = 27811 + 3837*131072 = 502951075, B = 289699819282, arrivals 200/211. -/
theorem cell16_arrivals :
    iter 200 289699819282 = 1 ∧ iter 211 2607298373537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289699819282 ↔ P 2607298373537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 289699819282 ≠ iter k 2607298373537 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3837: u = 224419 + 3837*262144 = 1006070947, B = 579496865554, arrivals 117/136. -/
theorem cell17_arrivals :
    iter 117 579496865554 = 1 ∧ iter 136 5215471789985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579496865554 ↔ P 5215471789985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 579496865554 ≠ iter k 5215471789985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3837: u = 93347 + 3837*524288 = 2011786403, B = 1158788968210, arrivals 83/175. -/
theorem cell18_arrivals :
    iter 83 1158788968210 = 1 ∧ iter 175 10429100713889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158788968210 ↔ P 10429100713889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1158788968210 = iter 174 10429100713889 := by
  decide +kernel
/-- Cell 28 at j = 3837: u = 409824419 + 3837*452984832 = 1738512624803, B = 1001383271886610, arrivals 123/188. -/
theorem cell28_arrivals :
    iter 123 1001383271886610 = 1 ∧ iter 188 9012449446979489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001383271886610 ↔ P 9012449446979489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1001383271886610 ≠ iter k 9012449446979489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3837: [0, 2, 6, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4420306 ≠ iter k 39782753 ∧
    iter k 17685010 ≠ iter k 159165089 ∧
    iter k 282951442 ≠ iter k 2546562977 ∧
    iter k 18109460242 ≠ iter k 162985142177 ∧
    iter k 289699819282 ≠ iter k 2607298373537 ∧
    iter k 579496865554 ≠ iter k 5215471789985 ∧
    iter k 1001383271886610 ≠ iter k 9012449446979489 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3837
