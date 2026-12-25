set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2029.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2029, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2029 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2029.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2029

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










/-- Cell 0 at j = 2029: u = 0 + 2029*2 = 4058, B = 2337490, arrivals 99/102. -/
theorem cell0_arrivals :
    iter 99 2337490 = 1 ∧ iter 102 21037409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2337490 ↔ P 21037409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2337490 ≠ iter k 21037409 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2029: u = 1 + 2029*4 = 8117, B = 4675474, arrivals 127/173. -/
theorem cell1_arrivals :
    iter 127 4675474 = 1 ∧ iter 173 42079265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4675474 ↔ P 42079265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 172, value 2. -/
theorem cell1_meet : iter 172 4675474 = iter 172 42079265 := by
  decide +kernel
/-- Cell 2 at j = 2029: u = 7 + 2029*8 = 16239, B = 9353746, arrivals 128/101. -/
theorem cell2_arrivals :
    iter 128 9353746 = 1 ∧ iter 101 84183713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9353746 ↔ P 84183713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9353746 ≠ iter k 84183713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2029: u = 11 + 2029*16 = 32475, B = 18705682, arrivals 194/194. -/
theorem cell3_arrivals :
    iter 194 18705682 = 1 ∧ iter 194 168351137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18705682 ↔ P 168351137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 47. -/
theorem cell3_meet : iter 128 18705682 = iter 128 168351137 := by
  decide +kernel
/-- Cell 4 at j = 2029: u = 19 + 2029*32 = 64947, B = 37409554, arrivals 149/130. -/
theorem cell4_arrivals :
    iter 149 37409554 = 1 ∧ iter 130 336685985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37409554 ↔ P 336685985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 37409554 ≠ iter k 336685985 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2029: u = 3 + 2029*64 = 129859, B = 74798866, arrivals 123/150. -/
theorem cell5_arrivals :
    iter 123 74798866 = 1 ∧ iter 150 673189793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74798866 ↔ P 673189793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74798866 ≠ iter k 673189793 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2029: u = 99 + 2029*128 = 259811, B = 149651218, arrivals 178/178. -/
theorem cell6_arrivals :
    iter 178 149651218 = 1 ∧ iter 178 1346860961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149651218 ↔ P 1346860961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 5062142. -/
theorem cell6_meet : iter 35 149651218 = iter 35 1346860961 := by
  decide +kernel
/-- Cell 7 at j = 2029: u = 35 + 2029*256 = 519459, B = 299208466, arrivals 152/133. -/
theorem cell7_arrivals :
    iter 152 299208466 = 1 ∧ iter 133 2692876193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299208466 ↔ P 2692876193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 299208466 ≠ iter k 2692876193 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2029: u = 419 + 2029*512 = 1039267, B = 598617874, arrivals 199/126. -/
theorem cell8_arrivals :
    iter 199 598617874 = 1 ∧ iter 126 5387560865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598617874 ↔ P 5387560865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 598617874 ≠ iter k 5387560865 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2029: u = 675 + 2029*1024 = 2078371, B = 1197141778, arrivals 200/200. -/
theorem cell9_arrivals :
    iter 200 1197141778 = 1 ∧ iter 200 10774276001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197141778 ↔ P 10774276001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 76, value 21404. -/
theorem cell9_meet : iter 76 1197141778 = iter 76 10774276001 := by
  decide +kernel
/-- Cell 10 at j = 2029: u = 163 + 2029*2048 = 4155555, B = 2393599762, arrivals 147/147. -/
theorem cell10_arrivals :
    iter 147 2393599762 = 1 ∧ iter 147 21542397857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2393599762 ↔ P 21542397857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 49, value 32423186. -/
theorem cell10_meet : iter 49 2393599762 = iter 49 21542397857 := by
  decide +kernel
/-- Cell 11 at j = 2029: u = 1187 + 2029*4096 = 8311971, B = 4787695378, arrivals 148/145. -/
theorem cell11_arrivals :
    iter 148 4787695378 = 1 ∧ iter 145 43089258401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4787695378 ↔ P 43089258401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4787695378 ≠ iter k 43089258401 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2029: u = 7331 + 2029*8192 = 16628899, B = 9578245906, arrivals 198/146. -/
theorem cell12_arrivals :
    iter 198 9578245906 = 1 ∧ iter 146 86204213153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9578245906 ↔ P 86204213153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 9578245906 = iter 197 86204213153 := by
  decide +kernel
/-- Cell 13 at j = 2029: u = 3235 + 2029*16384 = 33246371, B = 19149909778, arrivals 131/204. -/
theorem cell13_arrivals :
    iter 131 19149909778 = 1 ∧ iter 204 172349188001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19149909778 ↔ P 172349188001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19149909778 ≠ iter k 172349188001 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2029: u = 11427 + 2029*32768 = 66497699, B = 38302674706, arrivals 148/148. -/
theorem cell14_arrivals :
    iter 148 38302674706 = 1 ∧ iter 148 344724072353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38302674706 ↔ P 344724072353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 63, value 2565065. -/
theorem cell14_meet : iter 63 38302674706 = iter 63 344724072353 := by
  decide +kernel
/-- Cell 16 at j = 2029: u = 27811 + 2029*131072 = 265972899, B = 153200389906, arrivals 134/161. -/
theorem cell16_arrivals :
    iter 134 153200389906 = 1 ∧ iter 161 1378803509153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153200389906 ↔ P 1378803509153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 153200389906 ≠ iter k 1378803509153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2029: u = 224419 + 2029*262144 = 532114595, B = 306498006802, arrivals 119/203. -/
theorem cell17_arrivals :
    iter 119 306498006802 = 1 ∧ iter 203 2758482061217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306498006802 ↔ P 2758482061217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 202, value 2. -/
theorem cell17_meet : iter 202 306498006802 = iter 202 2758482061217 := by
  decide +kernel
/-- Cell 18 at j = 2029: u = 93347 + 2029*524288 = 1063873699, B = 612791250706, arrivals 120/120. -/
theorem cell18_arrivals :
    iter 120 612791250706 = 1 ∧ iter 120 5515121256353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612791250706 ↔ P 5515121256353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 113, value 128. -/
theorem cell18_meet : iter 113 612791250706 = iter 113 5515121256353 := by
  decide +kernel
/-- Cell 28 at j = 2029: u = 409824419 + 2029*452984832 = 919516048547, B = 529641243963154, arrivals 125/157. -/
theorem cell28_arrivals :
    iter 125 529641243963154 = 1 ∧ iter 157 4766771195668385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529641243963154 ↔ P 4766771195668385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 156, value 2. -/
theorem cell28_meet : iter 156 529641243963154 = iter 156 4766771195668385 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2029: [0, 2, 4, 5, 7, 8, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2337490 ≠ iter k 21037409 ∧
    iter k 9353746 ≠ iter k 84183713 ∧
    iter k 37409554 ≠ iter k 336685985 ∧
    iter k 74798866 ≠ iter k 673189793 ∧
    iter k 299208466 ≠ iter k 2692876193 ∧
    iter k 598617874 ≠ iter k 5387560865 ∧
    iter k 4787695378 ≠ iter k 43089258401 ∧
    iter k 19149909778 ≠ iter k 172349188001 ∧
    iter k 153200389906 ≠ iter k 1378803509153 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2029
