set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2959.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2959, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2959 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2959.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2959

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










/-- Cell 0 at j = 2959: u = 0 + 2959*2 = 5918, B = 3408850, arrivals 144/163. -/
theorem cell0_arrivals :
    iter 144 3408850 = 1 ∧ iter 163 30679649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3408850 ↔ P 30679649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3408850 ≠ iter k 30679649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2959: u = 1 + 2959*4 = 11837, B = 6818194, arrivals 183/145. -/
theorem cell1_arrivals :
    iter 183 6818194 = 1 ∧ iter 145 61363745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6818194 ↔ P 61363745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 182, value 2. -/
theorem cell1_meet : iter 182 6818194 = iter 182 61363745 := by
  decide +kernel
/-- Cell 2 at j = 2959: u = 7 + 2959*8 = 23679, B = 13639186, arrivals 92/165. -/
theorem cell2_arrivals :
    iter 92 13639186 = 1 ∧ iter 165 122752673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13639186 ↔ P 122752673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13639186 ≠ iter k 122752673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2959: u = 11 + 2959*16 = 47355, B = 27276562, arrivals 166/185. -/
theorem cell3_arrivals :
    iter 166 27276562 = 1 ∧ iter 185 245489057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27276562 ↔ P 245489057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27276562 ≠ iter k 245489057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2959: u = 19 + 2959*32 = 94707, B = 54551314, arrivals 94/148. -/
theorem cell4_arrivals :
    iter 94 54551314 = 1 ∧ iter 148 490961825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54551314 ↔ P 490961825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 54551314 = iter 147 490961825 := by
  decide +kernel
/-- Cell 5 at j = 2959: u = 3 + 2959*64 = 189379, B = 109082386, arrivals 260/168. -/
theorem cell5_arrivals :
    iter 260 109082386 = 1 ∧ iter 168 981741473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109082386 ↔ P 981741473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 259, value 2. -/
theorem cell5_meet : iter 259 109082386 = iter 259 981741473 := by
  decide +kernel
/-- Cell 6 at j = 2959: u = 99 + 2959*128 = 378851, B = 218218258, arrivals 145/188. -/
theorem cell6_arrivals :
    iter 145 218218258 = 1 ∧ iter 188 1963964321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218218258 ↔ P 1963964321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 218218258 ≠ iter k 1963964321 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2959: u = 35 + 2959*256 = 757539, B = 436342546, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 436342546 = 1 ∧ iter 189 3927082913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436342546 ↔ P 3927082913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 98287931. -/
theorem cell7_meet : iter 18 436342546 = iter 18 3927082913 := by
  decide +kernel
/-- Cell 8 at j = 2959: u = 419 + 2959*512 = 1515427, B = 872886034, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 872886034 = 1 ∧ iter 171 7855974305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872886034 ↔ P 7855974305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 4152161. -/
theorem cell8_meet : iter 41 872886034 = iter 41 7855974305 := by
  decide +kernel
/-- Cell 9 at j = 2959: u = 675 + 2959*1024 = 3030691, B = 1745678098, arrivals 96/99. -/
theorem cell9_arrivals :
    iter 96 1745678098 = 1 ∧ iter 99 15711102881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1745678098 ↔ P 15711102881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1745678098 ≠ iter k 15711102881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2959: u = 163 + 2959*2048 = 6060195, B = 3490672402, arrivals 97/181. -/
theorem cell10_arrivals :
    iter 97 3490672402 = 1 ∧ iter 181 31416051617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3490672402 ↔ P 31416051617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3490672402 = iter 180 31416051617 := by
  decide +kernel
/-- Cell 11 at j = 2959: u = 1187 + 2959*4096 = 12121251, B = 6981840658, arrivals 174/128. -/
theorem cell11_arrivals :
    iter 174 6981840658 = 1 ∧ iter 128 62836565921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6981840658 ↔ P 62836565921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 173, value 2. -/
theorem cell11_meet : iter 173 6981840658 = iter 173 62836565921 := by
  decide +kernel
/-- Cell 12 at j = 2959: u = 7331 + 2959*8192 = 24247459, B = 13966536466, arrivals 102/175. -/
theorem cell12_arrivals :
    iter 102 13966536466 = 1 ∧ iter 175 125698828193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13966536466 ↔ P 125698828193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13966536466 ≠ iter k 125698828193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2959: u = 3235 + 2959*16384 = 48483491, B = 27926490898, arrivals 157/138. -/
theorem cell13_arrivals :
    iter 157 27926490898 = 1 ∧ iter 138 251338418081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27926490898 ↔ P 251338418081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27926490898 ≠ iter k 251338418081 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2959: u = 11427 + 2959*32768 = 96971939, B = 55855836946, arrivals 196/196. -/
theorem cell14_arrivals :
    iter 196 55855836946 = 1 ∧ iter 196 502702532513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55855836946 ↔ P 502702532513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 46, value 24909005. -/
theorem cell14_meet : iter 46 55855836946 = iter 46 502702532513 := by
  decide +kernel
/-- Cell 16 at j = 2959: u = 27811 + 2959*131072 = 387869859, B = 223413038866, arrivals 103/155. -/
theorem cell16_arrivals :
    iter 103 223413038866 = 1 ∧ iter 155 2010717349793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223413038866 ↔ P 2010717349793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 223413038866 = iter 154 2010717349793 := by
  decide +kernel
/-- Cell 17 at j = 2959: u = 224419 + 2959*262144 = 775908515, B = 446923304722, arrivals 107/156. -/
theorem cell17_arrivals :
    iter 107 446923304722 = 1 ∧ iter 156 4022309742497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446923304722 ↔ P 4022309742497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 446923304722 ≠ iter k 4022309742497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2959: u = 93347 + 2959*524288 = 1551461539, B = 893641846546, arrivals 143/189. -/
theorem cell18_arrivals :
    iter 143 893641846546 = 1 ∧ iter 189 8042776618913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893641846546 ↔ P 8042776618913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 893641846546 = iter 188 8042776618913 := by
  decide +kernel
/-- Cell 28 at j = 2959: u = 409824419 + 2959*452984832 = 1340791942307, B = 772296158768914, arrivals 162/194. -/
theorem cell28_arrivals :
    iter 162 772296158768914 = 1 ∧ iter 194 6950665428920225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772296158768914 ↔ P 6950665428920225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 772296158768914 = iter 193 6950665428920225 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2959: [0, 2, 3, 6, 9, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3408850 ≠ iter k 30679649 ∧
    iter k 13639186 ≠ iter k 122752673 ∧
    iter k 27276562 ≠ iter k 245489057 ∧
    iter k 218218258 ≠ iter k 1963964321 ∧
    iter k 1745678098 ≠ iter k 15711102881 ∧
    iter k 13966536466 ≠ iter k 125698828193 ∧
    iter k 27926490898 ≠ iter k 251338418081 ∧
    iter k 446923304722 ≠ iter k 4022309742497 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2959
