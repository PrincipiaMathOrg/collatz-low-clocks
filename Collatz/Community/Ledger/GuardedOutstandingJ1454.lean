set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1454.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1454, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1454 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1454.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1454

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










/-- Cell 0 at j = 1454: u = 0 + 1454*2 = 2908, B = 1675090, arrivals 78/181. -/
theorem cell0_arrivals :
    iter 78 1675090 = 1 ∧ iter 181 15075809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1675090 ↔ P 15075809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1675090 ≠ iter k 15075809 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1454: u = 1 + 1454*4 = 5817, B = 3350674, arrivals 79/79. -/
theorem cell1_arrivals :
    iter 79 3350674 = 1 ∧ iter 79 30156065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3350674 ↔ P 30156065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 57, value 533. -/
theorem cell1_meet : iter 57 3350674 = iter 57 30156065 := by
  decide +kernel
/-- Cell 2 at j = 1454: u = 7 + 1454*8 = 11639, B = 6704146, arrivals 118/156. -/
theorem cell2_arrivals :
    iter 118 6704146 = 1 ∧ iter 156 60337313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6704146 ↔ P 60337313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 155, value 2. -/
theorem cell2_meet : iter 155 6704146 = iter 155 60337313 := by
  decide +kernel
/-- Cell 3 at j = 1454: u = 11 + 1454*16 = 23275, B = 13406482, arrivals 81/157. -/
theorem cell3_arrivals :
    iter 81 13406482 = 1 ∧ iter 157 120658337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13406482 ↔ P 120658337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 13406482 = iter 156 120658337 := by
  decide +kernel
/-- Cell 4 at j = 1454: u = 19 + 1454*32 = 46547, B = 26811154, arrivals 139/223. -/
theorem cell4_arrivals :
    iter 139 26811154 = 1 ∧ iter 223 241300385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26811154 ↔ P 241300385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 222, value 2. -/
theorem cell4_meet : iter 222 26811154 = iter 222 241300385 := by
  decide +kernel
/-- Cell 5 at j = 1454: u = 3 + 1454*64 = 93059, B = 53602066, arrivals 121/121. -/
theorem cell5_arrivals :
    iter 121 53602066 = 1 ∧ iter 121 482418593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53602066 ↔ P 482418593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 2417546. -/
theorem cell5_meet : iter 33 53602066 = iter 33 482418593 := by
  decide +kernel
/-- Cell 6 at j = 1454: u = 99 + 1454*128 = 186211, B = 107257618, arrivals 187/187. -/
theorem cell6_arrivals :
    iter 187 107257618 = 1 ∧ iter 187 965318561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107257618 ↔ P 965318561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 5690. -/
theorem cell6_meet : iter 141 107257618 = iter 141 965318561 := by
  decide +kernel
/-- Cell 7 at j = 1454: u = 35 + 1454*256 = 372259, B = 214421266, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 214421266 = 1 ∧ iter 85 1929791393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214421266 ↔ P 1929791393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 56, value 2522. -/
theorem cell7_meet : iter 56 214421266 = iter 56 1929791393 := by
  decide +kernel
/-- Cell 8 at j = 1454: u = 419 + 1454*512 = 744867, B = 429043474, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 429043474 = 1 ∧ iter 89 3861391265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429043474 ↔ P 3861391265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 48321893. -/
theorem cell8_meet : iter 19 429043474 = iter 19 3861391265 := by
  decide +kernel
/-- Cell 9 at j = 1454: u = 675 + 1454*1024 = 1489571, B = 857992978, arrivals 136/201. -/
theorem cell9_arrivals :
    iter 136 857992978 = 1 ∧ iter 201 7721936801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857992978 ↔ P 7721936801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 857992978 ≠ iter k 7721936801 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1454: u = 163 + 1454*2048 = 2977955, B = 1715302162, arrivals 191/172. -/
theorem cell10_arrivals :
    iter 191 1715302162 = 1 ∧ iter 172 15437719457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1715302162 ↔ P 15437719457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1715302162 ≠ iter k 15437719457 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1454: u = 1187 + 1454*4096 = 5956771, B = 3431100178, arrivals 89/173. -/
theorem cell11_arrivals :
    iter 89 3431100178 = 1 ∧ iter 173 30879901601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3431100178 ↔ P 30879901601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 172, value 2. -/
theorem cell11_meet : iter 172 3431100178 = iter 172 30879901601 := by
  decide +kernel
/-- Cell 12 at j = 1454: u = 7331 + 1454*8192 = 11918499, B = 6865055506, arrivals 128/128. -/
theorem cell12_arrivals :
    iter 128 6865055506 = 1 ∧ iter 128 61785499553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6865055506 ↔ P 61785499553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 55, value 484337. -/
theorem cell12_meet : iter 55 6865055506 = iter 55 61785499553 := by
  decide +kernel
/-- Cell 13 at j = 1454: u = 3235 + 1454*16384 = 23825571, B = 13723528978, arrivals 259/91. -/
theorem cell13_arrivals :
    iter 259 13723528978 = 1 ∧ iter 91 123511760801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13723528978 ↔ P 123511760801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 258, value 2. -/
theorem cell13_meet : iter 258 13723528978 = iter 258 123511760801 := by
  decide +kernel
/-- Cell 14 at j = 1454: u = 11427 + 1454*32768 = 47656099, B = 27449913106, arrivals 203/233. -/
theorem cell14_arrivals :
    iter 203 27449913106 = 1 ∧ iter 233 247049217953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27449913106 ↔ P 247049217953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 232, value 2. -/
theorem cell14_meet : iter 232 27449913106 = iter 232 247049217953 := by
  decide +kernel
/-- Cell 16 at j = 1454: u = 27811 + 1454*131072 = 190606499, B = 109789343506, arrivals 216/216. -/
theorem cell16_arrivals :
    iter 216 109789343506 = 1 ∧ iter 216 988104091553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109789343506 ↔ P 988104091553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 183395702. -/
theorem cell16_meet : iter 33 109789343506 = iter 33 988104091553 := by
  decide +kernel
/-- Cell 17 at j = 1454: u = 224419 + 1454*262144 = 381381795, B = 219675914002, arrivals 106/209. -/
theorem cell17_arrivals :
    iter 106 219675914002 = 1 ∧ iter 209 1977083226017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219675914002 ↔ P 1977083226017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 219675914002 ≠ iter k 1977083226017 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1454: u = 93347 + 1454*524288 = 762408099, B = 439147065106, arrivals 199/283. -/
theorem cell18_arrivals :
    iter 199 439147065106 = 1 ∧ iter 283 3952323585953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439147065106 ↔ P 3952323585953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 282, value 2. -/
theorem cell18_meet : iter 282 439147065106 = iter 282 3952323585953 := by
  decide +kernel
/-- Cell 28 at j = 1454: u = 409824419 + 1454*452984832 = 659049770147, B = 379612667604754, arrivals 204/185. -/
theorem cell28_arrivals :
    iter 204 379612667604754 = 1 ∧ iter 185 3416514008442785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379612667604754 ↔ P 3416514008442785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 379612667604754 ≠ iter k 3416514008442785 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1454: [0, 9, 10, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1675090 ≠ iter k 15075809 ∧
    iter k 857992978 ≠ iter k 7721936801 ∧
    iter k 1715302162 ≠ iter k 15437719457 ∧
    iter k 219675914002 ≠ iter k 1977083226017 ∧
    iter k 379612667604754 ≠ iter k 3416514008442785 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1454
