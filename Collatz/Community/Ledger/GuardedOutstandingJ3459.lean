set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3459.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3459, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3459 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3459.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3459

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










/-- Cell 0 at j = 3459: u = 0 + 3459*2 = 6918, B = 3984850, arrivals 187/84. -/
theorem cell0_arrivals :
    iter 187 3984850 = 1 ∧ iter 84 35863649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3984850 ↔ P 35863649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3984850 ≠ iter k 35863649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3459: u = 1 + 3459*4 = 13837, B = 7970194, arrivals 188/188. -/
theorem cell1_arrivals :
    iter 188 7970194 = 1 ∧ iter 188 71731745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7970194 ↔ P 71731745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 47. -/
theorem cell1_meet : iter 122 7970194 = iter 122 71731745 := by
  decide +kernel
/-- Cell 2 at j = 3459: u = 7 + 3459*8 = 27679, B = 15943186, arrivals 170/113. -/
theorem cell2_arrivals :
    iter 170 15943186 = 1 ∧ iter 113 143488673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15943186 ↔ P 143488673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15943186 ≠ iter k 143488673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3459: u = 11 + 3459*16 = 55355, B = 31884562, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 31884562 = 1 ∧ iter 171 286961057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31884562 ↔ P 286961057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 68, value 16220. -/
theorem cell3_meet : iter 68 31884562 = iter 68 286961057 := by
  decide +kernel
/-- Cell 4 at j = 3459: u = 19 + 3459*32 = 110707, B = 63767314, arrivals 99/115. -/
theorem cell4_arrivals :
    iter 99 63767314 = 1 ∧ iter 115 573905825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63767314 ↔ P 573905825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 63767314 = iter 114 573905825 := by
  decide +kernel
/-- Cell 5 at j = 3459: u = 3 + 3459*64 = 221379, B = 127514386, arrivals 89/192. -/
theorem cell5_arrivals :
    iter 89 127514386 = 1 ∧ iter 192 1147629473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127514386 ↔ P 1147629473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127514386 ≠ iter k 1147629473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3459: u = 99 + 3459*128 = 442851, B = 255082258, arrivals 193/174. -/
theorem cell6_arrivals :
    iter 193 255082258 = 1 ∧ iter 174 2295740321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255082258 ↔ P 2295740321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 255082258 ≠ iter k 2295740321 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3459: u = 35 + 3459*256 = 885539, B = 510070546, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 510070546 = 1 ∧ iter 175 4590634913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510070546 ↔ P 4590634913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 79, value 3422. -/
theorem cell7_meet : iter 79 510070546 = iter 79 4590634913 := by
  decide +kernel
/-- Cell 8 at j = 3459: u = 419 + 3459*512 = 1771427, B = 1020342034, arrivals 103/176. -/
theorem cell8_arrivals :
    iter 103 1020342034 = 1 ∧ iter 176 9183078305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020342034 ↔ P 9183078305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1020342034 ≠ iter k 9183078305 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3459: u = 675 + 3459*1024 = 3542691, B = 2040590098, arrivals 177/177. -/
theorem cell9_arrivals :
    iter 177 2040590098 = 1 ∧ iter 177 18365310881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2040590098 ↔ P 18365310881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 44939. -/
theorem cell9_meet : iter 44 2040590098 = iter 44 18365310881 := by
  decide +kernel
/-- Cell 10 at j = 3459: u = 163 + 3459*2048 = 7084195, B = 4080496402, arrivals 178/243. -/
theorem cell10_arrivals :
    iter 178 4080496402 = 1 ∧ iter 243 36724467617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4080496402 ↔ P 36724467617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4080496402 ≠ iter k 36724467617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3459: u = 1187 + 3459*4096 = 14169251, B = 8161488658, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 8161488658 = 1 ∧ iter 198 73453397921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8161488658 ↔ P 73453397921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 73, value 31517462. -/
theorem cell11_meet : iter 73 8161488658 = iter 73 73453397921 := by
  decide +kernel
/-- Cell 12 at j = 3459: u = 7331 + 3459*8192 = 28343459, B = 16325832466, arrivals 123/199. -/
theorem cell12_arrivals :
    iter 123 16325832466 = 1 ∧ iter 199 146932492193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16325832466 ↔ P 146932492193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 16325832466 = iter 198 146932492193 := by
  decide +kernel
/-- Cell 13 at j = 3459: u = 3235 + 3459*16384 = 56675491, B = 32645082898, arrivals 208/162. -/
theorem cell13_arrivals :
    iter 208 32645082898 = 1 ∧ iter 162 293805746081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32645082898 ↔ P 293805746081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 32645082898 = iter 207 293805746081 := by
  decide +kernel
/-- Cell 14 at j = 3459: u = 11427 + 3459*32768 = 113355939, B = 65293020946, arrivals 201/201. -/
theorem cell14_arrivals :
    iter 201 65293020946 = 1 ∧ iter 201 587637188513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65293020946 ↔ P 587637188513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 69019337. -/
theorem cell14_meet : iter 40 65293020946 = iter 40 587637188513 := by
  decide +kernel
/-- Cell 16 at j = 3459: u = 27811 + 3459*131072 = 453405859, B = 261161774866, arrivals 165/203. -/
theorem cell16_arrivals :
    iter 165 261161774866 = 1 ∧ iter 203 2350455973793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261161774866 ↔ P 2350455973793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 261161774866 = iter 202 2350455973793 := by
  decide +kernel
/-- Cell 17 at j = 3459: u = 224419 + 3459*262144 = 906980515, B = 522420776722, arrivals 128/204. -/
theorem cell17_arrivals :
    iter 128 522420776722 = 1 ∧ iter 204 4701786990497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522420776722 ↔ P 4701786990497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 522420776722 = iter 203 4701786990497 := by
  decide +kernel
/-- Cell 18 at j = 3459: u = 93347 + 3459*524288 = 1813605539, B = 1044636790546, arrivals 140/205. -/
theorem cell18_arrivals :
    iter 140 1044636790546 = 1 ∧ iter 205 9401731114913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044636790546 ↔ P 9401731114913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1044636790546 ≠ iter k 9401731114913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3459: u = 409824419 + 3459*452984832 = 1567284358307, B = 902755790384914, arrivals 186/359. -/
theorem cell28_arrivals :
    iter 186 902755790384914 = 1 ∧ iter 359 8124802113464225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902755790384914 ↔ P 8124802113464225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 902755790384914 ≠ iter k 8124802113464225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3459: [0, 2, 5, 6, 8, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3984850 ≠ iter k 35863649 ∧
    iter k 15943186 ≠ iter k 143488673 ∧
    iter k 127514386 ≠ iter k 1147629473 ∧
    iter k 255082258 ≠ iter k 2295740321 ∧
    iter k 1020342034 ≠ iter k 9183078305 ∧
    iter k 4080496402 ≠ iter k 36724467617 ∧
    iter k 1044636790546 ≠ iter k 9401731114913 ∧
    iter k 902755790384914 ≠ iter k 8124802113464225 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3459
