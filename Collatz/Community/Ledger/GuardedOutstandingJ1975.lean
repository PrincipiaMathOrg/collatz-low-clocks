set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1975.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1975, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1975 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1975.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1975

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










/-- Cell 0 at j = 1975: u = 0 + 1975*2 = 3950, B = 2275282, arrivals 137/137. -/
theorem cell0_arrivals :
    iter 137 2275282 = 1 ∧ iter 137 20477537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2275282 ↔ P 20477537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 56, value 19505. -/
theorem cell0_meet : iter 56 2275282 = iter 56 20477537 := by
  decide +kernel
/-- Cell 1 at j = 1975: u = 1 + 1975*4 = 7901, B = 4551058, arrivals 57/89. -/
theorem cell1_arrivals :
    iter 57 4551058 = 1 ∧ iter 89 40959521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4551058 ↔ P 40959521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 88, value 2. -/
theorem cell1_meet : iter 88 4551058 = iter 88 40959521 := by
  decide +kernel
/-- Cell 2 at j = 1975: u = 7 + 1975*8 = 15807, B = 9104914, arrivals 231/158. -/
theorem cell2_arrivals :
    iter 231 9104914 = 1 ∧ iter 158 81944225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9104914 ↔ P 81944225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9104914 ≠ iter k 81944225 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1975: u = 11 + 1975*16 = 31611, B = 18208018, arrivals 102/102. -/
theorem cell3_arrivals :
    iter 102 18208018 = 1 ∧ iter 102 163872161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18208018 ↔ P 163872161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 78, value 2198. -/
theorem cell3_meet : iter 78 18208018 = iter 78 163872161 := by
  decide +kernel
/-- Cell 4 at j = 1975: u = 19 + 1975*32 = 63219, B = 36414226, arrivals 103/168. -/
theorem cell4_arrivals :
    iter 103 36414226 = 1 ∧ iter 168 327728033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36414226 ↔ P 327728033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36414226 ≠ iter k 327728033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1975: u = 3 + 1975*64 = 126403, B = 72808210, arrivals 142/142. -/
theorem cell5_arrivals :
    iter 142 72808210 = 1 ∧ iter 142 655273889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72808210 ↔ P 655273889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 72, value 20828. -/
theorem cell5_meet : iter 72 72808210 = iter 72 655273889 := by
  decide +kernel
/-- Cell 6 at j = 1975: u = 99 + 1975*128 = 252899, B = 145669906, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 145669906 = 1 ∧ iter 170 1311029153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145669906 ↔ P 1311029153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 65, value 1777898. -/
theorem cell6_meet : iter 65 145669906 = iter 65 1311029153 := by
  decide +kernel
/-- Cell 7 at j = 1975: u = 35 + 1975*256 = 505635, B = 291245842, arrivals 236/190. -/
theorem cell7_arrivals :
    iter 236 291245842 = 1 ∧ iter 190 2621212577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291245842 ↔ P 2621212577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 235, value 2. -/
theorem cell7_meet : iter 235 291245842 = iter 235 2621212577 := by
  decide +kernel
/-- Cell 8 at j = 1975: u = 419 + 1975*512 = 1011619, B = 582692626, arrivals 172/107. -/
theorem cell8_arrivals :
    iter 172 582692626 = 1 ∧ iter 107 5244233633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582692626 ↔ P 5244233633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 582692626 ≠ iter k 5244233633 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1975: u = 675 + 1975*1024 = 2023075, B = 1165291282, arrivals 108/108. -/
theorem cell9_arrivals :
    iter 108 1165291282 = 1 ∧ iter 108 10487621537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165291282 ↔ P 10487621537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 57, value 61661. -/
theorem cell9_meet : iter 57 1165291282 = iter 57 10487621537 := by
  decide +kernel
/-- Cell 10 at j = 1975: u = 163 + 1975*2048 = 4044963, B = 2329898770, arrivals 147/239. -/
theorem cell10_arrivals :
    iter 147 2329898770 = 1 ∧ iter 239 20969088929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2329898770 ↔ P 20969088929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 238, value 2. -/
theorem cell10_meet : iter 238 2329898770 = iter 238 20969088929 := by
  decide +kernel
/-- Cell 11 at j = 1975: u = 1187 + 1975*4096 = 8090787, B = 4660293394, arrivals 240/99. -/
theorem cell11_arrivals :
    iter 240 4660293394 = 1 ∧ iter 99 41942640545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4660293394 ↔ P 41942640545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4660293394 ≠ iter k 41942640545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1975: u = 7331 + 1975*8192 = 16186531, B = 9323441938, arrivals 84/222. -/
theorem cell12_arrivals :
    iter 84 9323441938 = 1 ∧ iter 222 83910977441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9323441938 ↔ P 83910977441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 221, value 2. -/
theorem cell12_meet : iter 221 9323441938 = iter 221 83910977441 := by
  decide +kernel
/-- Cell 13 at j = 1975: u = 3235 + 1975*16384 = 32361635, B = 18640301842, arrivals 158/169. -/
theorem cell13_arrivals :
    iter 158 18640301842 = 1 ∧ iter 169 167762716577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18640301842 ↔ P 167762716577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18640301842 ≠ iter k 167762716577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1975: u = 11427 + 1975*32768 = 64728227, B = 37283458834, arrivals 243/197. -/
theorem cell14_arrivals :
    iter 243 37283458834 = 1 ∧ iter 197 335551129505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37283458834 ↔ P 335551129505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 242, value 2. -/
theorem cell14_meet : iter 242 37283458834 = iter 242 335551129505 := by
  decide +kernel
/-- Cell 16 at j = 1975: u = 27811 + 1975*131072 = 258895011, B = 149123526418, arrivals 191/191. -/
theorem cell16_arrivals :
    iter 191 149123526418 = 1 ∧ iter 191 1342111737761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149123526418 ↔ P 1342111737761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 249100805. -/
theorem cell16_meet : iter 33 149123526418 = iter 33 1342111737761 := by
  decide +kernel
/-- Cell 17 at j = 1975: u = 224419 + 1975*262144 = 517958819, B = 298344279826, arrivals 173/116. -/
theorem cell17_arrivals :
    iter 173 298344279826 = 1 ∧ iter 116 2685098518433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298344279826 ↔ P 2685098518433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 298344279826 ≠ iter k 2685098518433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1975: u = 93347 + 1975*524288 = 1035562147, B = 596483796754, arrivals 247/247. -/
theorem cell18_arrivals :
    iter 247 596483796754 = 1 ∧ iter 247 5368354170785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596483796754 ↔ P 5368354170785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 181, value 47. -/
theorem cell18_meet : iter 181 596483796754 = iter 181 5368354170785 := by
  decide +kernel
/-- Cell 28 at j = 1975: u = 409824419 + 1975*452984832 = 895054867619, B = 515551603748626, arrivals 168/317. -/
theorem cell28_arrivals :
    iter 168 515551603748626 = 1 ∧ iter 317 4639964433737633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515551603748626 ↔ P 4639964433737633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 515551603748626 ≠ iter k 4639964433737633 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1975: [2, 4, 8, 11, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9104914 ≠ iter k 81944225 ∧
    iter k 36414226 ≠ iter k 327728033 ∧
    iter k 582692626 ≠ iter k 5244233633 ∧
    iter k 4660293394 ≠ iter k 41942640545 ∧
    iter k 18640301842 ≠ iter k 167762716577 ∧
    iter k 298344279826 ≠ iter k 2685098518433 ∧
    iter k 515551603748626 ≠ iter k 4639964433737633 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1975
