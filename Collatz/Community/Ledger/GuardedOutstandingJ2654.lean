set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2654.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2654, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2654 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2654.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2654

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










/-- Cell 0 at j = 2654: u = 0 + 2654*2 = 5308, B = 3057490, arrivals 269/93. -/
theorem cell0_arrivals :
    iter 269 3057490 = 1 ∧ iter 93 27517409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3057490 ↔ P 27517409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 268, value 2. -/
theorem cell0_meet : iter 268 3057490 = iter 268 27517409 := by
  decide +kernel
/-- Cell 1 at j = 2654: u = 1 + 2654*4 = 10617, B = 6115474, arrivals 91/148. -/
theorem cell1_arrivals :
    iter 91 6115474 = 1 ∧ iter 148 55039265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6115474 ↔ P 55039265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6115474 ≠ iter k 55039265 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2654: u = 7 + 2654*8 = 21239, B = 12233746, arrivals 92/168. -/
theorem cell2_arrivals :
    iter 92 12233746 = 1 ∧ iter 168 110103713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12233746 ↔ P 110103713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 12233746 = iter 167 110103713 := by
  decide +kernel
/-- Cell 3 at j = 2654: u = 11 + 2654*16 = 42475, B = 24465682, arrivals 61/226. -/
theorem cell3_arrivals :
    iter 61 24465682 = 1 ∧ iter 226 220191137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24465682 ↔ P 220191137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24465682 ≠ iter k 220191137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2654: u = 19 + 2654*32 = 84947, B = 48929554, arrivals 151/62. -/
theorem cell4_arrivals :
    iter 151 48929554 = 1 ∧ iter 62 440365985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48929554 ↔ P 440365985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48929554 ≠ iter k 440365985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2654: u = 3 + 2654*64 = 169859, B = 97838866, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 97838866 = 1 ∧ iter 133 880549793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97838866 ↔ P 880549793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 3099179. -/
theorem cell5_meet : iter 24 97838866 = iter 24 880549793 := by
  decide +kernel
/-- Cell 6 at j = 2654: u = 99 + 2654*128 = 339811, B = 195731218, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 195731218 = 1 ∧ iter 134 1761580961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195731218 ↔ P 1761580961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 119, value 38. -/
theorem cell6_meet : iter 119 195731218 = iter 119 1761580961 := by
  decide +kernel
/-- Cell 7 at j = 2654: u = 35 + 2654*256 = 679459, B = 391368466, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 391368466 = 1 ∧ iter 100 3522316193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391368466 ↔ P 3522316193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 34, value 980633. -/
theorem cell7_meet : iter 34 391368466 = iter 34 3522316193 := by
  decide +kernel
/-- Cell 8 at j = 2654: u = 419 + 2654*512 = 1359267, B = 782937874, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 782937874 = 1 ∧ iter 174 7046440865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782937874 ↔ P 7046440865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 88179968. -/
theorem cell8_meet : iter 19 782937874 = iter 19 7046440865 := by
  decide +kernel
/-- Cell 9 at j = 2654: u = 675 + 2654*1024 = 2718371, B = 1565781778, arrivals 137/286. -/
theorem cell9_arrivals :
    iter 137 1565781778 = 1 ∧ iter 286 14092036001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1565781778 ↔ P 14092036001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1565781778 ≠ iter k 14092036001 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2654: u = 163 + 2654*2048 = 5435555, B = 3130879762, arrivals 279/165. -/
theorem cell10_arrivals :
    iter 279 3130879762 = 1 ∧ iter 165 28177917857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3130879762 ↔ P 28177917857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 278, value 2. -/
theorem cell10_meet : iter 278 3130879762 = iter 278 28177917857 := by
  decide +kernel
/-- Cell 11 at j = 2654: u = 1187 + 2654*4096 = 10871971, B = 6262255378, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 6262255378 = 1 ∧ iter 158 56360298401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6262255378 ↔ P 56360298401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 49591352. -/
theorem cell11_meet : iter 26 6262255378 = iter 26 56360298401 := by
  decide +kernel
/-- Cell 12 at j = 2654: u = 7331 + 2654*8192 = 21748899, B = 12527365906, arrivals 197/205. -/
theorem cell12_arrivals :
    iter 197 12527365906 = 1 ∧ iter 205 112746293153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12527365906 ↔ P 112746293153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 204, value 2. -/
theorem cell12_meet : iter 204 12527365906 = iter 204 112746293153 := by
  decide +kernel
/-- Cell 13 at j = 2654: u = 3235 + 2654*16384 = 43486371, B = 25048149778, arrivals 217/160. -/
theorem cell13_arrivals :
    iter 217 25048149778 = 1 ∧ iter 160 225433348001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25048149778 ↔ P 225433348001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25048149778 ≠ iter k 225433348001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2654: u = 11427 + 2654*32768 = 86977699, B = 50099154706, arrivals 169/145. -/
theorem cell14_arrivals :
    iter 169 50099154706 = 1 ∧ iter 145 450892392353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50099154706 ↔ P 450892392353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 50099154706 = iter 168 450892392353 := by
  decide +kernel
/-- Cell 16 at j = 2654: u = 27811 + 2654*131072 = 347892899, B = 200386309906, arrivals 144/171. -/
theorem cell16_arrivals :
    iter 144 200386309906 = 1 ∧ iter 171 1803476789153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200386309906 ↔ P 1803476789153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 200386309906 ≠ iter k 1803476789153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2654: u = 224419 + 2654*262144 = 695954595, B = 400869846802, arrivals 99/183. -/
theorem cell17_arrivals :
    iter 99 400869846802 = 1 ∧ iter 183 3607828621217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400869846802 ↔ P 3607828621217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 400869846802 = iter 182 3607828621217 := by
  decide +kernel
/-- Cell 18 at j = 2654: u = 93347 + 2654*524288 = 1391553699, B = 801534930706, arrivals 295/195. -/
theorem cell18_arrivals :
    iter 295 801534930706 = 1 ∧ iter 195 7213814376353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801534930706 ↔ P 7213814376353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 294, value 2. -/
theorem cell18_meet : iter 294 801534930706 = iter 294 7213814376353 := by
  decide +kernel
/-- Cell 28 at j = 2654: u = 409824419 + 2654*452984832 = 1202631568547, B = 692715783483154, arrivals 208/292. -/
theorem cell28_arrivals :
    iter 208 692715783483154 = 1 ∧ iter 292 6234442051348385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692715783483154 ↔ P 6234442051348385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 692715783483154 = iter 291 6234442051348385 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2654: [1, 3, 4, 9, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6115474 ≠ iter k 55039265 ∧
    iter k 24465682 ≠ iter k 220191137 ∧
    iter k 48929554 ≠ iter k 440365985 ∧
    iter k 1565781778 ≠ iter k 14092036001 ∧
    iter k 25048149778 ≠ iter k 225433348001 ∧
    iter k 200386309906 ≠ iter k 1803476789153 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2654
