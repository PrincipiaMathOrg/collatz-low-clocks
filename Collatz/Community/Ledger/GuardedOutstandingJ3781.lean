set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3781.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3781, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3781 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3781.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3781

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










/-- Cell 0 at j = 3781: u = 0 + 3781*2 = 7562, B = 4355794, arrivals 65/84. -/
theorem cell0_arrivals :
    iter 65 4355794 = 1 ∧ iter 84 39202145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4355794 ↔ P 39202145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4355794 ≠ iter k 39202145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3781: u = 1 + 3781*4 = 15125, B = 8712082, arrivals 120/307. -/
theorem cell1_arrivals :
    iter 120 8712082 = 1 ∧ iter 307 78408737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8712082 ↔ P 78408737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8712082 ≠ iter k 78408737 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3781: u = 7 + 3781*8 = 30255, B = 17426962, arrivals 205/121. -/
theorem cell2_arrivals :
    iter 205 17426962 = 1 ∧ iter 121 156842657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17426962 ↔ P 156842657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 204, value 2. -/
theorem cell2_meet : iter 204 17426962 = iter 204 156842657 := by
  decide +kernel
/-- Cell 3 at j = 3781: u = 11 + 3781*16 = 60507, B = 34852114, arrivals 141/179. -/
theorem cell3_arrivals :
    iter 141 34852114 = 1 ∧ iter 179 313669025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34852114 ↔ P 313669025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 34852114 = iter 178 313669025 := by
  decide +kernel
/-- Cell 4 at j = 3781: u = 19 + 3781*32 = 121011, B = 69702418, arrivals 123/123. -/
theorem cell4_arrivals :
    iter 123 69702418 = 1 ∧ iter 123 627321761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69702418 ↔ P 627321761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 105, value 101. -/
theorem cell4_meet : iter 105 69702418 = iter 105 627321761 := by
  decide +kernel
/-- Cell 5 at j = 3781: u = 3 + 3781*64 = 241987, B = 139384594, arrivals 189/189. -/
theorem cell5_arrivals :
    iter 189 139384594 = 1 ∧ iter 189 1254461345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139384594 ↔ P 1254461345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 80, value 340625. -/
theorem cell5_meet : iter 80 139384594 = iter 80 1254461345 := by
  decide +kernel
/-- Cell 6 at j = 3781: u = 99 + 3781*128 = 484067, B = 278822674, arrivals 163/228. -/
theorem cell6_arrivals :
    iter 163 278822674 = 1 ∧ iter 228 2509404065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278822674 ↔ P 2509404065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278822674 ≠ iter k 2509404065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3781: u = 35 + 3781*256 = 967971, B = 557551378, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 557551378 = 1 ∧ iter 137 5017962401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557551378 ↔ P 5017962401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 13245896. -/
theorem cell7_meet : iter 26 557551378 = iter 26 5017962401 := by
  decide +kernel
/-- Cell 8 at j = 3781: u = 419 + 3781*512 = 1936291, B = 1115303698, arrivals 92/211. -/
theorem cell8_arrivals :
    iter 92 1115303698 = 1 ∧ iter 211 10037733281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115303698 ↔ P 10037733281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1115303698 ≠ iter k 10037733281 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3781: u = 675 + 3781*1024 = 3872419, B = 2230513426, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2230513426 = 1 ∧ iter 155 20074620833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2230513426 ↔ P 20074620833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 2095832. -/
theorem cell9_meet : iter 37 2230513426 = iter 37 20074620833 := by
  decide +kernel
/-- Cell 10 at j = 3781: u = 163 + 3781*2048 = 7743651, B = 4460343058, arrivals 186/194. -/
theorem cell10_arrivals :
    iter 186 4460343058 = 1 ∧ iter 194 40143087521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4460343058 ↔ P 40143087521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4460343058 = iter 193 40143087521 := by
  decide +kernel
/-- Cell 11 at j = 3781: u = 1187 + 3781*4096 = 15488163, B = 8921181970, arrivals 130/149. -/
theorem cell11_arrivals :
    iter 130 8921181970 = 1 ∧ iter 149 80290637729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8921181970 ↔ P 80290637729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8921181970 ≠ iter k 80290637729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3781: u = 7331 + 3781*8192 = 30981283, B = 17845219090, arrivals 234/188. -/
theorem cell12_arrivals :
    iter 234 17845219090 = 1 ∧ iter 188 160606971809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17845219090 ↔ P 160606971809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 17845219090 = iter 233 160606971809 := by
  decide +kernel
/-- Cell 13 at j = 3781: u = 3235 + 3781*16384 = 61951139, B = 35683856146, arrivals 94/159. -/
theorem cell13_arrivals :
    iter 94 35683856146 = 1 ∧ iter 159 321154705313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35683856146 ↔ P 321154705313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35683856146 ≠ iter k 321154705313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3781: u = 11427 + 3781*32768 = 123907235, B = 71370567442, arrivals 198/228. -/
theorem cell14_arrivals :
    iter 198 71370567442 = 1 ∧ iter 228 642335106977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71370567442 ↔ P 642335106977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 227, value 2. -/
theorem cell14_meet : iter 227 71370567442 = iter 227 642335106977 := by
  decide +kernel
/-- Cell 16 at j = 3781: u = 27811 + 3781*131072 = 495611043, B = 285471960850, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 285471960850 = 1 ∧ iter 135 2569247647649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285471960850 ↔ P 2569247647649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 94, value 14195. -/
theorem cell16_meet : iter 94 285471960850 = iter 94 2569247647649 := by
  decide +kernel
/-- Cell 17 at j = 3781: u = 224419 + 3781*262144 = 991390883, B = 571041148690, arrivals 193/250. -/
theorem cell17_arrivals :
    iter 193 571041148690 = 1 ∧ iter 250 5139370338209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571041148690 ↔ P 5139370338209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 571041148690 ≠ iter k 5139370338209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3781: u = 93347 + 3781*524288 = 1982426275, B = 1141877534482, arrivals 102/278. -/
theorem cell18_arrivals :
    iter 102 1141877534482 = 1 ∧ iter 278 10276897810337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141877534482 ↔ P 10276897810337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 277, value 2. -/
theorem cell18_meet : iter 277 1141877534482 = iter 277 10276897810337 := by
  decide +kernel
/-- Cell 28 at j = 3781: u = 409824419 + 3781*452984832 = 1713145474211, B = 986771793145618, arrivals 226/245. -/
theorem cell28_arrivals :
    iter 226 986771793145618 = 1 ∧ iter 245 8880946138310561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986771793145618 ↔ P 8880946138310561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 986771793145618 ≠ iter k 8880946138310561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3781: [0, 1, 6, 8, 11, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4355794 ≠ iter k 39202145 ∧
    iter k 8712082 ≠ iter k 78408737 ∧
    iter k 278822674 ≠ iter k 2509404065 ∧
    iter k 1115303698 ≠ iter k 10037733281 ∧
    iter k 8921181970 ≠ iter k 80290637729 ∧
    iter k 35683856146 ≠ iter k 321154705313 ∧
    iter k 571041148690 ≠ iter k 5139370338209 ∧
    iter k 986771793145618 ≠ iter k 8880946138310561 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3781
