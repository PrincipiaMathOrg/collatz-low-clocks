set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2292.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2292, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2292 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2292.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2292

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










/-- Cell 0 at j = 2292: u = 0 + 2292*2 = 4584, B = 2640466, arrivals 66/112. -/
theorem cell0_arrivals :
    iter 66 2640466 = 1 ∧ iter 112 23764193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2640466 ↔ P 23764193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 2640466 = iter 111 23764193 := by
  decide +kernel
/-- Cell 1 at j = 2292: u = 1 + 2292*4 = 9169, B = 5281426, arrivals 67/86. -/
theorem cell1_arrivals :
    iter 67 5281426 = 1 ∧ iter 86 47532833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5281426 ↔ P 47532833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5281426 ≠ iter k 47532833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2292: u = 7 + 2292*8 = 18343, B = 10565650, arrivals 171/152. -/
theorem cell2_arrivals :
    iter 171 10565650 = 1 ∧ iter 152 95090849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10565650 ↔ P 95090849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10565650 ≠ iter k 95090849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2292: u = 11 + 2292*16 = 36683, B = 21129490, arrivals 126/210. -/
theorem cell3_arrivals :
    iter 126 21129490 = 1 ∧ iter 210 190165409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21129490 ↔ P 190165409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 209, value 2. -/
theorem cell3_meet : iter 209 21129490 = iter 209 190165409 := by
  decide +kernel
/-- Cell 4 at j = 2292: u = 19 + 2292*32 = 73363, B = 42257170, arrivals 135/211. -/
theorem cell4_arrivals :
    iter 135 42257170 = 1 ∧ iter 211 380314529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42257170 ↔ P 380314529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 210, value 2. -/
theorem cell4_meet : iter 210 42257170 = iter 210 380314529 := by
  decide +kernel
/-- Cell 5 at j = 2292: u = 3 + 2292*64 = 146691, B = 84494098, arrivals 136/117. -/
theorem cell5_arrivals :
    iter 136 84494098 = 1 ∧ iter 117 760446881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84494098 ↔ P 760446881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84494098 ≠ iter k 760446881 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2292: u = 99 + 2292*128 = 293475, B = 169041682, arrivals 129/259. -/
theorem cell6_arrivals :
    iter 129 169041682 = 1 ∧ iter 259 1521375137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169041682 ↔ P 1521375137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 258, value 2. -/
theorem cell6_meet : iter 258 169041682 = iter 258 1521375137 := by
  decide +kernel
/-- Cell 7 at j = 2292: u = 35 + 2292*256 = 586787, B = 337989394, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 337989394 = 1 ∧ iter 92 3041904545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337989394 ↔ P 3041904545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33837104. -/
theorem cell7_meet : iter 16 337989394 = iter 16 3041904545 := by
  decide +kernel
/-- Cell 8 at j = 2292: u = 419 + 2292*512 = 1173923, B = 676179730, arrivals 215/215. -/
theorem cell8_arrivals :
    iter 215 676179730 = 1 ∧ iter 215 6085617569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676179730 ↔ P 6085617569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 52, value 3434771. -/
theorem cell8_meet : iter 52 676179730 = iter 52 6085617569 := by
  decide +kernel
/-- Cell 9 at j = 2292: u = 675 + 2292*1024 = 2347683, B = 1352265490, arrivals 140/159. -/
theorem cell9_arrivals :
    iter 140 1352265490 = 1 ∧ iter 159 12170389409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1352265490 ↔ P 12170389409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1352265490 ≠ iter k 12170389409 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2292: u = 163 + 2292*2048 = 4694179, B = 2703847186, arrivals 160/179. -/
theorem cell10_arrivals :
    iter 160 2703847186 = 1 ∧ iter 179 24334624673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2703847186 ↔ P 24334624673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2703847186 ≠ iter k 24334624673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2292: u = 1187 + 2292*4096 = 9389219, B = 5408190226, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 5408190226 = 1 ∧ iter 161 48673712033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5408190226 ↔ P 48673712033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 57103913. -/
theorem cell11_meet : iter 24 5408190226 = iter 24 48673712033 := by
  decide +kernel
/-- Cell 12 at j = 2292: u = 7331 + 2292*8192 = 18783395, B = 10819235602, arrivals 181/181. -/
theorem cell12_arrivals :
    iter 181 10819235602 = 1 ∧ iter 181 97373120417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10819235602 ↔ P 97373120417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 120, value 83846. -/
theorem cell12_meet : iter 120 10819235602 = iter 120 97373120417 := by
  decide +kernel
/-- Cell 13 at j = 2292: u = 3235 + 2292*16384 = 37555363, B = 21631889170, arrivals 163/144. -/
theorem cell13_arrivals :
    iter 163 21631889170 = 1 ∧ iter 144 194687002529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21631889170 ↔ P 194687002529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21631889170 ≠ iter k 194687002529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2292: u = 11427 + 2292*32768 = 75115683, B = 43266633490, arrivals 202/202. -/
theorem cell14_arrivals :
    iter 202 43266633490 = 1 ∧ iter 202 389399701409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43266633490 ↔ P 389399701409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 60981185. -/
theorem cell14_meet : iter 38 43266633490 = iter 38 389399701409 := by
  decide +kernel
/-- Cell 16 at j = 2292: u = 27811 + 2292*131072 = 300444835, B = 173056225042, arrivals 147/166. -/
theorem cell16_arrivals :
    iter 147 173056225042 = 1 ∧ iter 166 1557506025377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173056225042 ↔ P 1557506025377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 173056225042 ≠ iter k 1557506025377 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2292: u = 224419 + 2292*262144 = 601058467, B = 346209677074, arrivals 102/167. -/
theorem cell17_arrivals :
    iter 102 346209677074 = 1 ∧ iter 167 3115887093665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346209677074 ↔ P 3115887093665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 346209677074 ≠ iter k 3115887093665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2292: u = 93347 + 2292*524288 = 1201761443, B = 692214591250, arrivals 198/187. -/
theorem cell18_arrivals :
    iter 198 692214591250 = 1 ∧ iter 187 6229931321249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692214591250 ↔ P 6229931321249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 692214591250 ≠ iter k 6229931321249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2292: u = 409824419 + 2292*452984832 = 1038651059363, B = 598263010193170, arrivals 276/219. -/
theorem cell28_arrivals :
    iter 276 598263010193170 = 1 ∧ iter 219 5384367091738529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598263010193170 ↔ P 5384367091738529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 598263010193170 ≠ iter k 5384367091738529 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2292: [1, 2, 5, 9, 10, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5281426 ≠ iter k 47532833 ∧
    iter k 10565650 ≠ iter k 95090849 ∧
    iter k 84494098 ≠ iter k 760446881 ∧
    iter k 1352265490 ≠ iter k 12170389409 ∧
    iter k 2703847186 ≠ iter k 24334624673 ∧
    iter k 21631889170 ≠ iter k 194687002529 ∧
    iter k 173056225042 ≠ iter k 1557506025377 ∧
    iter k 346209677074 ≠ iter k 3115887093665 ∧
    iter k 692214591250 ≠ iter k 6229931321249 ∧
    iter k 598263010193170 ≠ iter k 5384367091738529 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2292
