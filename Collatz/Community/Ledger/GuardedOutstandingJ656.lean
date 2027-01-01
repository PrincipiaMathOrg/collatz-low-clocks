set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 656.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 656, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 656 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 656.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ656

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










/-- Cell 0 at j = 656: u = 0 + 656*2 = 1312, B = 755794, arrivals 126/126. -/
theorem cell0_arrivals :
    iter 126 755794 = 1 ∧ iter 126 6802145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755794 ↔ P 6802145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 209. -/
theorem cell0_meet : iter 99 755794 = iter 99 6802145 := by
  decide +kernel
/-- Cell 1 at j = 656: u = 1 + 656*4 = 2625, B = 1512082, arrivals 146/92. -/
theorem cell1_arrivals :
    iter 146 1512082 = 1 ∧ iter 92 13608737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1512082 ↔ P 13608737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 1512082 = iter 145 13608737 := by
  decide +kernel
/-- Cell 2 at j = 656: u = 7 + 656*8 = 5255, B = 3026962, arrivals 128/147. -/
theorem cell2_arrivals :
    iter 128 3026962 = 1 ∧ iter 147 27242657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3026962 ↔ P 27242657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3026962 ≠ iter k 27242657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 656: u = 11 + 656*16 = 10507, B = 6052114, arrivals 91/159. -/
theorem cell3_arrivals :
    iter 91 6052114 = 1 ∧ iter 159 54469025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6052114 ↔ P 54469025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 6052114 = iter 158 54469025 := by
  decide +kernel
/-- Cell 4 at j = 656: u = 19 + 656*32 = 21011, B = 12102418, arrivals 149/111. -/
theorem cell4_arrivals :
    iter 149 12102418 = 1 ∧ iter 111 108921761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12102418 ↔ P 108921761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 12102418 = iter 148 108921761 := by
  decide +kernel
/-- Cell 5 at j = 656: u = 3 + 656*64 = 41987, B = 24184594, arrivals 66/161. -/
theorem cell5_arrivals :
    iter 66 24184594 = 1 ∧ iter 161 217661345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24184594 ↔ P 217661345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 24184594 ≠ iter k 217661345 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 656: u = 99 + 656*128 = 84067, B = 48422674, arrivals 124/97. -/
theorem cell6_arrivals :
    iter 124 48422674 = 1 ∧ iter 97 435804065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48422674 ↔ P 435804065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 48422674 ≠ iter k 435804065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 656: u = 35 + 656*256 = 167971, B = 96751378, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 96751378 = 1 ∧ iter 144 870762401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96751378 ↔ P 870762401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9686063. -/
theorem cell7_meet : iter 16 96751378 = iter 16 870762401 := by
  decide +kernel
/-- Cell 8 at j = 656: u = 419 + 656*512 = 336291, B = 193703698, arrivals 96/96. -/
theorem cell8_arrivals :
    iter 96 193703698 = 1 ∧ iter 96 1743333281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193703698 ↔ P 1743333281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 14544182. -/
theorem cell8_meet : iter 18 193703698 = iter 18 1743333281 := by
  decide +kernel
/-- Cell 9 at j = 656: u = 675 + 656*1024 = 672419, B = 387313426, arrivals 97/135. -/
theorem cell9_arrivals :
    iter 97 387313426 = 1 ∧ iter 135 3485820833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387313426 ↔ P 3485820833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 134, value 2. -/
theorem cell9_meet : iter 134 387313426 = iter 134 3485820833 := by
  decide +kernel
/-- Cell 10 at j = 656: u = 163 + 656*2048 = 1343651, B = 773943058, arrivals 136/166. -/
theorem cell10_arrivals :
    iter 136 773943058 = 1 ∧ iter 166 6965487521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773943058 ↔ P 6965487521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 165, value 2. -/
theorem cell10_meet : iter 165 773943058 = iter 165 6965487521 := by
  decide +kernel
/-- Cell 11 at j = 656: u = 1187 + 656*4096 = 2688163, B = 1548381970, arrivals 156/213. -/
theorem cell11_arrivals :
    iter 156 1548381970 = 1 ∧ iter 213 13935437729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1548381970 ↔ P 13935437729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1548381970 ≠ iter k 13935437729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 656: u = 7331 + 656*8192 = 5381283, B = 3099619090, arrivals 100/168. -/
theorem cell12_arrivals :
    iter 100 3099619090 = 1 ∧ iter 168 27896571809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3099619090 ↔ P 27896571809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 3099619090 = iter 167 27896571809 := by
  decide +kernel
/-- Cell 13 at j = 656: u = 3235 + 656*16384 = 10751139, B = 6192656146, arrivals 215/242. -/
theorem cell13_arrivals :
    iter 215 6192656146 = 1 ∧ iter 242 55733905313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6192656146 ↔ P 55733905313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6192656146 ≠ iter k 55733905313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 656: u = 11427 + 656*32768 = 21507235, B = 12388167442, arrivals 216/178. -/
theorem cell14_arrivals :
    iter 216 12388167442 = 1 ∧ iter 178 111493506977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12388167442 ↔ P 111493506977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 215, value 2. -/
theorem cell14_meet : iter 215 12388167442 = iter 215 111493506977 := by
  decide +kernel
/-- Cell 16 at j = 656: u = 27811 + 656*131072 = 86011043, B = 49542360850, arrivals 226/188. -/
theorem cell16_arrivals :
    iter 226 49542360850 = 1 ∧ iter 188 445881247649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49542360850 ↔ P 445881247649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 225, value 2. -/
theorem cell16_meet : iter 225 49542360850 = iter 225 445881247649 := by
  decide +kernel
/-- Cell 17 at j = 656: u = 224419 + 656*262144 = 172190883, B = 99181948690, arrivals 238/173. -/
theorem cell17_arrivals :
    iter 238 99181948690 = 1 ∧ iter 173 892637538209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99181948690 ↔ P 892637538209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 99181948690 ≠ iter k 892637538209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 656: u = 93347 + 656*524288 = 344026275, B = 198159134482, arrivals 220/247. -/
theorem cell18_arrivals :
    iter 220 198159134482 = 1 ∧ iter 247 1783432210337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198159134482 ↔ P 1783432210337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 198159134482 ≠ iter k 1783432210337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 656: u = 409824419 + 656*452984832 = 297567874211, B = 171399095545618, arrivals 244/244. -/
theorem cell28_arrivals :
    iter 244 171399095545618 = 1 ∧ iter 244 1542591859910561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171399095545618 ↔ P 1542591859910561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 14331696455. -/
theorem cell28_meet : iter 50 171399095545618 = iter 50 1542591859910561 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 656: [2, 5, 6, 11, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3026962 ≠ iter k 27242657 ∧
    iter k 24184594 ≠ iter k 217661345 ∧
    iter k 48422674 ≠ iter k 435804065 ∧
    iter k 1548381970 ≠ iter k 13935437729 ∧
    iter k 6192656146 ≠ iter k 55733905313 ∧
    iter k 99181948690 ≠ iter k 892637538209 ∧
    iter k 198159134482 ≠ iter k 1783432210337 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ656
