set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3920.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3920, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3920 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3920.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3920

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










/-- Cell 0 at j = 3920: u = 0 + 3920*2 = 7840, B = 4515922, arrivals 62/138. -/
theorem cell0_arrivals :
    iter 62 4515922 = 1 ∧ iter 138 40643297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4515922 ↔ P 40643297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4515922 = iter 137 40643297 := by
  decide +kernel
/-- Cell 1 at j = 3920: u = 1 + 3920*4 = 15681, B = 9032338, arrivals 101/158. -/
theorem cell1_arrivals :
    iter 101 9032338 = 1 ∧ iter 158 81291041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9032338 ↔ P 81291041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9032338 ≠ iter k 81291041 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3920: u = 7 + 3920*8 = 31367, B = 18067474, arrivals 78/148. -/
theorem cell2_arrivals :
    iter 78 18067474 = 1 ∧ iter 148 162607265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18067474 ↔ P 162607265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 18067474 = iter 147 162607265 := by
  decide +kernel
/-- Cell 3 at j = 3920: u = 11 + 3920*16 = 62731, B = 36133138, arrivals 122/168. -/
theorem cell3_arrivals :
    iter 122 36133138 = 1 ∧ iter 168 325198241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36133138 ↔ P 325198241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 36133138 = iter 167 325198241 := by
  decide +kernel
/-- Cell 4 at j = 3920: u = 19 + 3920*32 = 125459, B = 72264466, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 72264466 = 1 ∧ iter 96 650380193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72264466 ↔ P 650380193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 2897111. -/
theorem cell4_meet : iter 30 72264466 = iter 30 650380193 := by
  decide +kernel
/-- Cell 5 at j = 3920: u = 3 + 3920*64 = 250883, B = 144508690, arrivals 97/113. -/
theorem cell5_arrivals :
    iter 97 144508690 = 1 ∧ iter 113 1300578209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144508690 ↔ P 1300578209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 144508690 = iter 112 1300578209 := by
  decide +kernel
/-- Cell 6 at j = 3920: u = 99 + 3920*128 = 501859, B = 289070866, arrivals 179/114. -/
theorem cell6_arrivals :
    iter 179 289070866 = 1 ∧ iter 114 2601637793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289070866 ↔ P 2601637793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 289070866 ≠ iter k 2601637793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3920: u = 35 + 3920*256 = 1003555, B = 578047762, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 578047762 = 1 ∧ iter 153 5202429857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578047762 ↔ P 5202429857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57870047. -/
theorem cell7_meet : iter 16 578047762 = iter 16 5202429857 := by
  decide +kernel
/-- Cell 8 at j = 3920: u = 419 + 3920*512 = 2007459, B = 1156296466, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1156296466 = 1 ∧ iter 154 10406668193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156296466 ↔ P 10406668193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 86820158. -/
theorem cell8_meet : iter 18 1156296466 = iter 18 10406668193 := by
  decide +kernel
/-- Cell 9 at j = 3920: u = 675 + 3920*1024 = 4014755, B = 2312498962, arrivals 136/239. -/
theorem cell9_arrivals :
    iter 136 2312498962 = 1 ∧ iter 239 20812490657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2312498962 ↔ P 20812490657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2312498962 ≠ iter k 20812490657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3920: u = 163 + 3920*2048 = 8028323, B = 4624314130, arrivals 167/259. -/
theorem cell10_arrivals :
    iter 167 4624314130 = 1 ∧ iter 259 41618827169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4624314130 ↔ P 41618827169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 258, value 2. -/
theorem cell10_meet : iter 258 4624314130 = iter 258 41618827169 := by
  decide +kernel
/-- Cell 11 at j = 3920: u = 1187 + 3920*4096 = 16057507, B = 9249124114, arrivals 111/203. -/
theorem cell11_arrivals :
    iter 111 9249124114 = 1 ∧ iter 203 83242117025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9249124114 ↔ P 83242117025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9249124114 = iter 202 83242117025 := by
  decide +kernel
/-- Cell 12 at j = 3920: u = 7331 + 3920*8192 = 32119971, B = 18501103378, arrivals 215/207. -/
theorem cell12_arrivals :
    iter 215 18501103378 = 1 ∧ iter 207 166509930401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18501103378 ↔ P 166509930401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 18501103378 = iter 214 166509930401 := by
  decide +kernel
/-- Cell 13 at j = 3920: u = 3235 + 3920*16384 = 64228515, B = 36995624722, arrivals 170/159. -/
theorem cell13_arrivals :
    iter 170 36995624722 = 1 ∧ iter 159 332960622497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36995624722 ↔ P 332960622497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36995624722 ≠ iter k 332960622497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3920: u = 11427 + 3920*32768 = 128461987, B = 73994104594, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 73994104594 = 1 ∧ iter 152 665946941345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73994104594 ↔ P 665946941345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 7830533. -/
theorem cell14_meet : iter 56 73994104594 = iter 56 665946941345 := by
  decide +kernel
/-- Cell 16 at j = 3920: u = 27811 + 3920*131072 = 513830051, B = 295966109458, arrivals 124/189. -/
theorem cell16_arrivals :
    iter 124 295966109458 = 1 ∧ iter 189 2663694985121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295966109458 ↔ P 2663694985121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 295966109458 ≠ iter k 2663694985121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3920: u = 224419 + 3920*262144 = 1027828899, B = 592029445906, arrivals 174/266. -/
theorem cell17_arrivals :
    iter 174 592029445906 = 1 ∧ iter 266 5328265013153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592029445906 ↔ P 5328265013153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 592029445906 = iter 265 5328265013153 := by
  decide +kernel
/-- Cell 18 at j = 3920: u = 93347 + 3920*524288 = 2055302307, B = 1183854128914, arrivals 164/164. -/
theorem cell18_arrivals :
    iter 164 1183854128914 = 1 ∧ iter 164 10654687160225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1183854128914 ↔ P 10654687160225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 86, value 15067937. -/
theorem cell18_meet : iter 86 1183854128914 = iter 86 10654687160225 := by
  decide +kernel
/-- Cell 28 at j = 3920: u = 409824419 + 3920*452984832 = 1776110365859, B = 1023039570734866, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 1023039570734866 = 1 ∧ iter 169 9207356136613793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023039570734866 ↔ P 9207356136613793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 154, value 38. -/
theorem cell28_meet : iter 154 1023039570734866 = iter 154 9207356136613793 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3920: [1, 6, 9, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9032338 ≠ iter k 81291041 ∧
    iter k 289070866 ≠ iter k 2601637793 ∧
    iter k 2312498962 ≠ iter k 20812490657 ∧
    iter k 36995624722 ≠ iter k 332960622497 ∧
    iter k 295966109458 ≠ iter k 2663694985121 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3920
