set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3355.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3355, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3355 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3355.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3355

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










/-- Cell 0 at j = 3355: u = 0 + 3355*2 = 6710, B = 3865042, arrivals 141/141. -/
theorem cell0_arrivals :
    iter 141 3865042 = 1 ∧ iter 141 34785377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3865042 ↔ P 34785377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 47. -/
theorem cell0_meet : iter 75 3865042 = iter 75 34785377 := by
  decide +kernel
/-- Cell 1 at j = 3355: u = 1 + 3355*4 = 13421, B = 7730578, arrivals 142/85. -/
theorem cell1_arrivals :
    iter 142 7730578 = 1 ∧ iter 85 69575201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7730578 ↔ P 69575201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7730578 ≠ iter k 69575201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3355: u = 7 + 3355*8 = 26847, B = 15463954, arrivals 143/124. -/
theorem cell2_arrivals :
    iter 143 15463954 = 1 ∧ iter 124 139175585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15463954 ↔ P 139175585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15463954 ≠ iter k 139175585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3355: u = 11 + 3355*16 = 53691, B = 30926098, arrivals 228/155. -/
theorem cell3_arrivals :
    iter 228 30926098 = 1 ∧ iter 155 278334881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30926098 ↔ P 278334881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30926098 ≠ iter k 278334881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3355: u = 19 + 3355*32 = 107379, B = 61850386, arrivals 145/183. -/
theorem cell4_arrivals :
    iter 145 61850386 = 1 ∧ iter 183 556653473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61850386 ↔ P 556653473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 61850386 = iter 182 556653473 := by
  decide +kernel
/-- Cell 5 at j = 3355: u = 3 + 3355*64 = 214723, B = 123680530, arrivals 127/127. -/
theorem cell5_arrivals :
    iter 127 123680530 = 1 ∧ iter 127 1113124769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123680530 ↔ P 1113124769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 99, value 1262. -/
theorem cell5_meet : iter 99 123680530 = iter 99 1113124769 := by
  decide +kernel
/-- Cell 6 at j = 3355: u = 99 + 3355*128 = 429539, B = 247414546, arrivals 204/204. -/
theorem cell6_arrivals :
    iter 204 247414546 = 1 ∧ iter 204 2226730913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247414546 ↔ P 2226730913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 129, value 8201. -/
theorem cell6_meet : iter 129 247414546 = iter 129 2226730913 := by
  decide +kernel
/-- Cell 7 at j = 3355: u = 35 + 3355*256 = 858915, B = 494735122, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 494735122 = 1 ∧ iter 129 4452616097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494735122 ↔ P 4452616097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 110, value 200. -/
theorem cell7_meet : iter 110 494735122 = iter 110 4452616097 := by
  decide +kernel
/-- Cell 8 at j = 3355: u = 419 + 3355*512 = 1718179, B = 989671186, arrivals 92/111. -/
theorem cell8_arrivals :
    iter 92 989671186 = 1 ∧ iter 111 8907040673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989671186 ↔ P 8907040673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 989671186 ≠ iter k 8907040673 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3355: u = 675 + 3355*1024 = 3436195, B = 1979248402, arrivals 131/188. -/
theorem cell9_arrivals :
    iter 131 1979248402 = 1 ∧ iter 188 17813235617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1979248402 ↔ P 17813235617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1979248402 ≠ iter k 17813235617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3355: u = 163 + 3355*2048 = 6871203, B = 3957813010, arrivals 151/143. -/
theorem cell10_arrivals :
    iter 151 3957813010 = 1 ∧ iter 143 35620317089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3957813010 ↔ P 35620317089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3957813010 = iter 150 35620317089 := by
  decide +kernel
/-- Cell 11 at j = 3355: u = 1187 + 3355*4096 = 13743267, B = 7916121874, arrivals 133/182. -/
theorem cell11_arrivals :
    iter 133 7916121874 = 1 ∧ iter 182 71245096865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7916121874 ↔ P 71245096865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7916121874 ≠ iter k 71245096865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3355: u = 7331 + 3355*8192 = 27491491, B = 15835098898, arrivals 134/210. -/
theorem cell12_arrivals :
    iter 134 15835098898 = 1 ∧ iter 210 142515890081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15835098898 ↔ P 142515890081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 15835098898 = iter 209 142515890081 := by
  decide +kernel
/-- Cell 13 at j = 3355: u = 3235 + 3355*16384 = 54971555, B = 31663615762, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 31663615762 = 1 ∧ iter 135 284972541857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31663615762 ↔ P 284972541857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 77, value 849143. -/
theorem cell13_meet : iter 77 31663615762 = iter 77 284972541857 := by
  decide +kernel
/-- Cell 14 at j = 3355: u = 11427 + 3355*32768 = 109948067, B = 63330086674, arrivals 182/166. -/
theorem cell14_arrivals :
    iter 182 63330086674 = 1 ∧ iter 166 569970780065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63330086674 ↔ P 569970780065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 63330086674 = iter 181 569970780065 := by
  decide +kernel
/-- Cell 16 at j = 3355: u = 27811 + 3355*131072 = 439774371, B = 253310037778, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 253310037778 = 1 ∧ iter 168 2279790340001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253310037778 ↔ P 2279790340001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 501496121. -/
theorem cell16_meet : iter 28 253310037778 = iter 28 2279790340001 := by
  decide +kernel
/-- Cell 17 at j = 3355: u = 224419 + 3355*262144 = 879717539, B = 506717302546, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 506717302546 = 1 ∧ iter 139 4560455722913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506717302546 ↔ P 4560455722913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 47828. -/
theorem cell17_meet : iter 101 506717302546 = iter 101 4560455722913 := by
  decide +kernel
/-- Cell 18 at j = 3355: u = 93347 + 3355*524288 = 1759079587, B = 1013229842194, arrivals 251/189. -/
theorem cell18_arrivals :
    iter 251 1013229842194 = 1 ∧ iter 189 9119068579745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013229842194 ↔ P 9119068579745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1013229842194 = iter 250 9119068579745 := by
  decide +kernel
/-- Cell 28 at j = 3355: u = 409824419 + 3355*452984832 = 1520173935779, B = 875620187008786, arrivals 221/256. -/
theorem cell28_arrivals :
    iter 221 875620187008786 = 1 ∧ iter 256 7880581683079073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875620187008786 ↔ P 7880581683079073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 875620187008786 ≠ iter k 7880581683079073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3355: [1, 2, 3, 8, 9, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7730578 ≠ iter k 69575201 ∧
    iter k 15463954 ≠ iter k 139175585 ∧
    iter k 30926098 ≠ iter k 278334881 ∧
    iter k 989671186 ≠ iter k 8907040673 ∧
    iter k 1979248402 ≠ iter k 17813235617 ∧
    iter k 7916121874 ≠ iter k 71245096865 ∧
    iter k 875620187008786 ≠ iter k 7880581683079073 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3355
