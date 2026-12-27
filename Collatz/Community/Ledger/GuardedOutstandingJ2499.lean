set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2499.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2499, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2499 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2499.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2499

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










/-- Cell 0 at j = 2499: u = 0 + 2499*2 = 4998, B = 2878930, arrivals 66/158. -/
theorem cell0_arrivals :
    iter 66 2878930 = 1 ∧ iter 158 25910369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2878930 ↔ P 25910369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 2878930 = iter 157 25910369 := by
  decide +kernel
/-- Cell 1 at j = 2499: u = 1 + 2499*4 = 9997, B = 5758354, arrivals 67/67. -/
theorem cell1_arrivals :
    iter 67 5758354 = 1 ∧ iter 67 51825185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5758354 ↔ P 51825185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 14429. -/
theorem cell1_meet : iter 34 5758354 = iter 34 51825185 := by
  decide +kernel
/-- Cell 2 at j = 2499: u = 7 + 2499*8 = 19999, B = 11519506, arrivals 84/225. -/
theorem cell2_arrivals :
    iter 84 11519506 = 1 ∧ iter 225 103675553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11519506 ↔ P 103675553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11519506 ≠ iter k 103675553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2499: u = 11 + 2499*16 = 39995, B = 23037202, arrivals 245/137. -/
theorem cell3_arrivals :
    iter 245 23037202 = 1 ∧ iter 137 207334817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23037202 ↔ P 207334817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 244, value 2. -/
theorem cell3_meet : iter 244 23037202 = iter 244 207334817 := by
  decide +kernel
/-- Cell 4 at j = 2499: u = 19 + 2499*32 = 79987, B = 46072594, arrivals 86/227. -/
theorem cell4_arrivals :
    iter 86 46072594 = 1 ∧ iter 227 414653345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46072594 ↔ P 414653345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46072594 ≠ iter k 414653345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2499: u = 3 + 2499*64 = 159939, B = 92124946, arrivals 163/144. -/
theorem cell5_arrivals :
    iter 163 92124946 = 1 ∧ iter 144 829124513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92124946 ↔ P 829124513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 92124946 ≠ iter k 829124513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2499: u = 99 + 2499*128 = 319971, B = 184303378, arrivals 156/137. -/
theorem cell6_arrivals :
    iter 156 184303378 = 1 ∧ iter 137 1658730401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184303378 ↔ P 1658730401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 184303378 ≠ iter k 1658730401 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2499: u = 35 + 2499*256 = 639779, B = 368512786, arrivals 141/184. -/
theorem cell7_arrivals :
    iter 141 368512786 = 1 ∧ iter 184 3316615073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368512786 ↔ P 3316615073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 368512786 ≠ iter k 3316615073 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2499: u = 419 + 2499*512 = 1279907, B = 737226514, arrivals 212/166. -/
theorem cell8_arrivals :
    iter 212 737226514 = 1 ∧ iter 166 6635038625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737226514 ↔ P 6635038625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 211, value 2. -/
theorem cell8_meet : iter 211 737226514 = iter 211 6635038625 := by
  decide +kernel
/-- Cell 9 at j = 2499: u = 675 + 2499*1024 = 2559651, B = 1474359058, arrivals 148/140. -/
theorem cell9_arrivals :
    iter 148 1474359058 = 1 ∧ iter 140 13269231521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1474359058 ↔ P 13269231521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 1474359058 = iter 147 13269231521 := by
  decide +kernel
/-- Cell 10 at j = 2499: u = 163 + 2499*2048 = 5118115, B = 2948034322, arrivals 168/233. -/
theorem cell10_arrivals :
    iter 168 2948034322 = 1 ∧ iter 233 26532308897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2948034322 ↔ P 26532308897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2948034322 ≠ iter k 26532308897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2499: u = 1187 + 2499*4096 = 10237091, B = 5896564498, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 5896564498 = 1 ∧ iter 145 53069080481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5896564498 ↔ P 53069080481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 99, value 180326. -/
theorem cell11_meet : iter 99 5896564498 = iter 99 53069080481 := by
  decide +kernel
/-- Cell 12 at j = 2499: u = 7331 + 2499*8192 = 20479139, B = 11795984146, arrivals 170/162. -/
theorem cell12_arrivals :
    iter 170 11795984146 = 1 ∧ iter 162 106163857313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11795984146 ↔ P 106163857313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 169, value 2. -/
theorem cell12_meet : iter 169 11795984146 = iter 169 106163857313 := by
  decide +kernel
/-- Cell 13 at j = 2499: u = 3235 + 2499*16384 = 40946851, B = 23585386258, arrivals 236/236. -/
theorem cell13_arrivals :
    iter 236 23585386258 = 1 ∧ iter 236 212268476321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23585386258 ↔ P 212268476321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 81, value 9606134. -/
theorem cell13_meet : iter 81 23585386258 = iter 81 212268476321 := by
  decide +kernel
/-- Cell 14 at j = 2499: u = 11427 + 2499*32768 = 81898659, B = 47173627666, arrivals 164/180. -/
theorem cell14_arrivals :
    iter 164 47173627666 = 1 ∧ iter 180 424562648993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47173627666 ↔ P 424562648993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 179, value 2. -/
theorem cell14_meet : iter 179 47173627666 = iter 179 424562648993 := by
  decide +kernel
/-- Cell 16 at j = 2499: u = 27811 + 2499*131072 = 327576739, B = 188684201746, arrivals 166/174. -/
theorem cell16_arrivals :
    iter 166 188684201746 = 1 ∧ iter 174 1698157815713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188684201746 ↔ P 1698157815713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 188684201746 = iter 173 1698157815713 := by
  decide +kernel
/-- Cell 17 at j = 2499: u = 224419 + 2499*262144 = 655322275, B = 377465630482, arrivals 175/148. -/
theorem cell17_arrivals :
    iter 175 377465630482 = 1 ∧ iter 148 3397190674337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377465630482 ↔ P 3397190674337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 377465630482 ≠ iter k 3397190674337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2499: u = 93347 + 2499*524288 = 1310289059, B = 754726498066, arrivals 195/222. -/
theorem cell18_arrivals :
    iter 195 754726498066 = 1 ∧ iter 222 6792538482593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754726498066 ↔ P 6792538482593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 754726498066 ≠ iter k 6792538482593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2499: u = 409824419 + 2499*452984832 = 1132418919587, B = 652273297682194, arrivals 241/246. -/
theorem cell28_arrivals :
    iter 241 652273297682194 = 1 ∧ iter 246 5870459679139745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652273297682194 ↔ P 5870459679139745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 652273297682194 ≠ iter k 5870459679139745 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2499: [2, 4, 5, 6, 7, 10, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11519506 ≠ iter k 103675553 ∧
    iter k 46072594 ≠ iter k 414653345 ∧
    iter k 92124946 ≠ iter k 829124513 ∧
    iter k 184303378 ≠ iter k 1658730401 ∧
    iter k 368512786 ≠ iter k 3316615073 ∧
    iter k 2948034322 ≠ iter k 26532308897 ∧
    iter k 377465630482 ≠ iter k 3397190674337 ∧
    iter k 754726498066 ≠ iter k 6792538482593 ∧
    iter k 652273297682194 ≠ iter k 5870459679139745 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2499
