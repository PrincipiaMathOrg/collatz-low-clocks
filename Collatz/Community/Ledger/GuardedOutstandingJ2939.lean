set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2939.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2939, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2939 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2939.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2939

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










/-- Cell 0 at j = 2939: u = 0 + 2939*2 = 5878, B = 3385810, arrivals 60/182. -/
theorem cell0_arrivals :
    iter 60 3385810 = 1 ∧ iter 182 30472289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3385810 ↔ P 30472289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 181, value 2. -/
theorem cell0_meet : iter 181 3385810 = iter 181 30472289 := by
  decide +kernel
/-- Cell 1 at j = 2939: u = 1 + 2939*4 = 11757, B = 6772114, arrivals 107/91. -/
theorem cell1_arrivals :
    iter 107 6772114 = 1 ∧ iter 91 60949025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6772114 ↔ P 60949025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 6772114 = iter 106 60949025 := by
  decide +kernel
/-- Cell 2 at j = 2939: u = 7 + 2939*8 = 23519, B = 13547026, arrivals 108/146. -/
theorem cell2_arrivals :
    iter 108 13547026 = 1 ∧ iter 146 121923233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13547026 ↔ P 121923233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13547026 = iter 145 121923233 := by
  decide +kernel
/-- Cell 3 at j = 2939: u = 11 + 2939*16 = 47035, B = 27092242, arrivals 269/166. -/
theorem cell3_arrivals :
    iter 269 27092242 = 1 ∧ iter 166 243830177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27092242 ↔ P 243830177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27092242 ≠ iter k 243830177 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2939: u = 19 + 2939*32 = 94067, B = 54182674, arrivals 94/186. -/
theorem cell4_arrivals :
    iter 94 54182674 = 1 ∧ iter 186 487644065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54182674 ↔ P 487644065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 185, value 2. -/
theorem cell4_meet : iter 185 54182674 = iter 185 487644065 := by
  decide +kernel
/-- Cell 5 at j = 2939: u = 3 + 2939*64 = 188099, B = 108345106, arrivals 122/149. -/
theorem cell5_arrivals :
    iter 122 108345106 = 1 ∧ iter 149 975105953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108345106 ↔ P 975105953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108345106 ≠ iter k 975105953 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2939: u = 99 + 2939*128 = 376291, B = 216743698, arrivals 169/272. -/
theorem cell6_arrivals :
    iter 169 216743698 = 1 ∧ iter 272 1950693281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216743698 ↔ P 1950693281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 216743698 ≠ iter k 1950693281 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2939: u = 35 + 2939*256 = 752419, B = 433393426, arrivals 208/208. -/
theorem cell7_arrivals :
    iter 208 433393426 = 1 ∧ iter 208 3900540833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433393426 ↔ P 3900540833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 329479751. -/
theorem cell7_meet : iter 21 433393426 = iter 21 3900540833 := by
  decide +kernel
/-- Cell 8 at j = 2939: u = 419 + 2939*512 = 1505187, B = 866987794, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 866987794 = 1 ∧ iter 114 7802890145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866987794 ↔ P 7802890145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 90, value 692. -/
theorem cell8_meet : iter 90 866987794 = iter 90 7802890145 := by
  decide +kernel
/-- Cell 9 at j = 2939: u = 675 + 2939*1024 = 3010211, B = 1733881618, arrivals 115/191. -/
theorem cell9_arrivals :
    iter 115 1733881618 = 1 ∧ iter 191 15604934561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1733881618 ↔ P 15604934561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 190, value 2. -/
theorem cell9_meet : iter 190 1733881618 = iter 190 15604934561 := by
  decide +kernel
/-- Cell 10 at j = 2939: u = 163 + 2939*2048 = 6019235, B = 3467079442, arrivals 154/154. -/
theorem cell10_arrivals :
    iter 154 3467079442 = 1 ∧ iter 154 31203714977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3467079442 ↔ P 31203714977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 47, value 6957677. -/
theorem cell10_meet : iter 47 3467079442 = iter 47 31203714977 := by
  decide +kernel
/-- Cell 11 at j = 2939: u = 1187 + 2939*4096 = 12039331, B = 6934654738, arrivals 193/193. -/
theorem cell11_arrivals :
    iter 193 6934654738 = 1 ∧ iter 193 62411892641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6934654738 ↔ P 62411892641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 78191147. -/
theorem cell11_meet : iter 35 6934654738 = iter 35 62411892641 := by
  decide +kernel
/-- Cell 12 at j = 2939: u = 7331 + 2939*8192 = 24083619, B = 13872164626, arrivals 156/156. -/
theorem cell12_arrivals :
    iter 156 13872164626 = 1 ∧ iter 156 124849481633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13872164626 ↔ P 124849481633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 60, value 2477324. -/
theorem cell12_meet : iter 60 13872164626 = iter 60 124849481633 := by
  decide +kernel
/-- Cell 13 at j = 2939: u = 3235 + 2939*16384 = 48155811, B = 27737747218, arrivals 187/260. -/
theorem cell13_arrivals :
    iter 187 27737747218 = 1 ∧ iter 260 249639724961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27737747218 ↔ P 249639724961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27737747218 ≠ iter k 249639724961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2939: u = 11427 + 2939*32768 = 96316579, B = 55478349586, arrivals 120/204. -/
theorem cell14_arrivals :
    iter 120 55478349586 = 1 ∧ iter 204 499305146273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55478349586 ↔ P 499305146273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 55478349586 = iter 203 499305146273 := by
  decide +kernel
/-- Cell 16 at j = 2939: u = 27811 + 2939*131072 = 385248419, B = 221903089426, arrivals 106/106. -/
theorem cell16_arrivals :
    iter 106 221903089426 = 1 ∧ iter 106 1997127804833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221903089426 ↔ P 1997127804833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 439317524. -/
theorem cell16_meet : iter 28 221903089426 = iter 28 1997127804833 := by
  decide +kernel
/-- Cell 17 at j = 2939: u = 224419 + 2939*262144 = 770665635, B = 443903405842, arrivals 161/161. -/
theorem cell17_arrivals :
    iter 161 443903405842 = 1 ∧ iter 161 3995130652577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443903405842 ↔ P 3995130652577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 60, value 79273199. -/
theorem cell17_meet : iter 60 443903405842 = iter 60 3995130652577 := by
  decide +kernel
/-- Cell 18 at j = 2939: u = 93347 + 2939*524288 = 1540975779, B = 887602048786, arrivals 116/192. -/
theorem cell18_arrivals :
    iter 116 887602048786 = 1 ∧ iter 192 7988418439073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887602048786 ↔ P 7988418439073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 887602048786 = iter 191 7988418439073 := by
  decide +kernel
/-- Cell 28 at j = 2939: u = 409824419 + 2939*452984832 = 1331732245667, B = 767077773504274, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 767077773504274 = 1 ∧ iter 216 6903699961538465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767077773504274 ↔ P 6903699961538465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 204, value 416. -/
theorem cell28_meet : iter 204 767077773504274 = iter 204 6903699961538465 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2939: [3, 5, 6, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27092242 ≠ iter k 243830177 ∧
    iter k 108345106 ≠ iter k 975105953 ∧
    iter k 216743698 ≠ iter k 1950693281 ∧
    iter k 27737747218 ≠ iter k 249639724961 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2939
