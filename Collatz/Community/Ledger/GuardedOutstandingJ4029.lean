set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4029.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4029, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4029 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4029.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4029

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










/-- Cell 0 at j = 4029: u = 0 + 4029*2 = 8058, B = 4641490, arrivals 70/146. -/
theorem cell0_arrivals :
    iter 70 4641490 = 1 ∧ iter 146 41773409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4641490 ↔ P 41773409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4641490 = iter 145 41773409 := by
  decide +kernel
/-- Cell 1 at j = 4029: u = 1 + 4029*4 = 16117, B = 9283474, arrivals 71/193. -/
theorem cell1_arrivals :
    iter 71 9283474 = 1 ∧ iter 193 83551265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9283474 ↔ P 83551265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 192, value 2. -/
theorem cell1_meet : iter 192 9283474 = iter 192 83551265 := by
  decide +kernel
/-- Cell 2 at j = 4029: u = 7 + 4029*8 = 32239, B = 18569746, arrivals 91/167. -/
theorem cell2_arrivals :
    iter 91 18569746 = 1 ∧ iter 167 167127713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18569746 ↔ P 167127713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18569746 = iter 166 167127713 := by
  decide +kernel
/-- Cell 3 at j = 4029: u = 11 + 4029*16 = 64475, B = 37137682, arrivals 149/111. -/
theorem cell3_arrivals :
    iter 149 37137682 = 1 ∧ iter 111 334239137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37137682 ↔ P 334239137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 37137682 = iter 148 334239137 := by
  decide +kernel
/-- Cell 4 at j = 4029: u = 19 + 4029*32 = 128947, B = 74273554, arrivals 215/150. -/
theorem cell4_arrivals :
    iter 215 74273554 = 1 ∧ iter 150 668461985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74273554 ↔ P 668461985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74273554 ≠ iter k 668461985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4029: u = 3 + 4029*64 = 257859, B = 148526866, arrivals 140/113. -/
theorem cell5_arrivals :
    iter 140 148526866 = 1 ∧ iter 113 1336741793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148526866 ↔ P 1336741793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148526866 ≠ iter k 1336741793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4029: u = 99 + 4029*128 = 515811, B = 297107218, arrivals 133/152. -/
theorem cell6_arrivals :
    iter 133 297107218 = 1 ∧ iter 152 2673964961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297107218 ↔ P 2673964961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 297107218 ≠ iter k 2673964961 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4029: u = 35 + 4029*256 = 1031459, B = 594120466, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 594120466 = 1 ∧ iter 145 5347084193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594120466 ↔ P 5347084193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 12546380. -/
theorem cell7_meet : iter 23 594120466 = iter 23 5347084193 := by
  decide +kernel
/-- Cell 8 at j = 4029: u = 419 + 4029*512 = 2063267, B = 1188441874, arrivals 135/219. -/
theorem cell8_arrivals :
    iter 135 1188441874 = 1 ∧ iter 219 10695976865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188441874 ↔ P 10695976865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 218, value 2. -/
theorem cell8_meet : iter 218 1188441874 = iter 218 10695976865 := by
  decide +kernel
/-- Cell 9 at j = 4029: u = 675 + 4029*1024 = 4126371, B = 2376789778, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2376789778 = 1 ∧ iter 155 21391108001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2376789778 ↔ P 21391108001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 18822008. -/
theorem cell9_meet : iter 26 2376789778 = iter 26 21391108001 := by
  decide +kernel
/-- Cell 10 at j = 4029: u = 163 + 4029*2048 = 8251555, B = 4752895762, arrivals 145/167. -/
theorem cell10_arrivals :
    iter 145 4752895762 = 1 ∧ iter 167 42776061857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4752895762 ↔ P 42776061857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4752895762 = iter 166 42776061857 := by
  decide +kernel
/-- Cell 11 at j = 4029: u = 1187 + 4029*4096 = 16503971, B = 9506287378, arrivals 149/146. -/
theorem cell11_arrivals :
    iter 149 9506287378 = 1 ∧ iter 146 85556586401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9506287378 ↔ P 85556586401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9506287378 ≠ iter k 85556586401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4029: u = 7331 + 4029*8192 = 33012899, B = 19015429906, arrivals 158/223. -/
theorem cell12_arrivals :
    iter 158 19015429906 = 1 ∧ iter 223 171138869153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19015429906 ↔ P 171138869153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19015429906 ≠ iter k 171138869153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4029: u = 3235 + 4029*16384 = 66014371, B = 38024277778, arrivals 159/151. -/
theorem cell13_arrivals :
    iter 159 38024277778 = 1 ∧ iter 151 342218500001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38024277778 ↔ P 342218500001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 38024277778 = iter 158 342218500001 := by
  decide +kernel
/-- Cell 14 at j = 4029: u = 11427 + 4029*32768 = 132033699, B = 76051410706, arrivals 168/152. -/
theorem cell14_arrivals :
    iter 168 76051410706 = 1 ∧ iter 152 684462696353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76051410706 ↔ P 684462696353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 76051410706 = iter 167 684462696353 := by
  decide +kernel
/-- Cell 16 at j = 4029: u = 27811 + 4029*131072 = 528116899, B = 304195333906, arrivals 124/151. -/
theorem cell16_arrivals :
    iter 124 304195333906 = 1 ∧ iter 151 2737758005153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304195333906 ↔ P 2737758005153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 304195333906 ≠ iter k 2737758005153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4029: u = 224419 + 4029*262144 = 1056402595, B = 608487894802, arrivals 155/182. -/
theorem cell17_arrivals :
    iter 155 608487894802 = 1 ∧ iter 182 5476391053217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608487894802 ↔ P 5476391053217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 608487894802 ≠ iter k 5476391053217 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4029: u = 93347 + 4029*524288 = 2112449699, B = 1216771026706, arrivals 126/175. -/
theorem cell18_arrivals :
    iter 126 1216771026706 = 1 ∧ iter 175 10950939240353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1216771026706 ↔ P 10950939240353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1216771026706 ≠ iter k 10950939240353 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4029: u = 409824419 + 4029*452984832 = 1825485712547, B = 1051479770427154, arrivals 215/318. -/
theorem cell28_arrivals :
    iter 215 1051479770427154 = 1 ∧ iter 318 9463317933844385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051479770427154 ↔ P 9463317933844385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1051479770427154 ≠ iter k 9463317933844385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 4029: [4, 5, 6, 11, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 74273554 ≠ iter k 668461985 ∧
    iter k 148526866 ≠ iter k 1336741793 ∧
    iter k 297107218 ≠ iter k 2673964961 ∧
    iter k 9506287378 ≠ iter k 85556586401 ∧
    iter k 19015429906 ≠ iter k 171138869153 ∧
    iter k 304195333906 ≠ iter k 2737758005153 ∧
    iter k 608487894802 ≠ iter k 5476391053217 ∧
    iter k 1216771026706 ≠ iter k 10950939240353 ∧
    iter k 1051479770427154 ≠ iter k 9463317933844385 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4029
