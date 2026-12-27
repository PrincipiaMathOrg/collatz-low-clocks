set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2860.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2860, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2860 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2860.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2860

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










/-- Cell 0 at j = 2860: u = 0 + 2860*2 = 5720, B = 3294802, arrivals 82/136. -/
theorem cell0_arrivals :
    iter 82 3294802 = 1 ∧ iter 136 29653217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3294802 ↔ P 29653217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3294802 = iter 135 29653217 := by
  decide +kernel
/-- Cell 1 at j = 2860: u = 1 + 2860*4 = 11441, B = 6590098, arrivals 145/83. -/
theorem cell1_arrivals :
    iter 145 6590098 = 1 ∧ iter 83 59310881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6590098 ↔ P 59310881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 6590098 = iter 144 59310881 := by
  decide +kernel
/-- Cell 2 at j = 2860: u = 7 + 2860*8 = 22887, B = 13182994, arrivals 138/184. -/
theorem cell2_arrivals :
    iter 138 13182994 = 1 ∧ iter 184 118646945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13182994 ↔ P 118646945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 13182994 = iter 183 118646945 := by
  decide +kernel
/-- Cell 3 at j = 2860: u = 11 + 2860*16 = 45771, B = 26364178, arrivals 101/131. -/
theorem cell3_arrivals :
    iter 101 26364178 = 1 ∧ iter 131 237277601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26364178 ↔ P 237277601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 26364178 = iter 130 237277601 := by
  decide +kernel
/-- Cell 4 at j = 2860: u = 19 + 2860*32 = 91539, B = 52726546, arrivals 102/132. -/
theorem cell4_arrivals :
    iter 102 52726546 = 1 ∧ iter 132 474538913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52726546 ↔ P 474538913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 52726546 = iter 131 474538913 := by
  decide +kernel
/-- Cell 5 at j = 2860: u = 3 + 2860*64 = 183043, B = 105432850, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 105432850 = 1 ∧ iter 149 948895649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105432850 ↔ P 948895649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 7514390. -/
theorem cell5_meet : iter 26 105432850 = iter 26 948895649 := by
  decide +kernel
/-- Cell 6 at j = 2860: u = 99 + 2860*128 = 366179, B = 210919186, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 210919186 = 1 ∧ iter 131 1898272673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210919186 ↔ P 1898272673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 17816402. -/
theorem cell6_meet : iter 21 210919186 = iter 21 1898272673 := by
  decide +kernel
/-- Cell 7 at j = 2860: u = 35 + 2860*256 = 732195, B = 421744402, arrivals 189/189. -/
theorem cell7_arrivals :
    iter 189 421744402 = 1 ∧ iter 189 3795699617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421744402 ↔ P 3795699617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42222062. -/
theorem cell7_meet : iter 16 421744402 = iter 16 3795699617 := by
  decide +kernel
/-- Cell 8 at j = 2860: u = 419 + 2860*512 = 1464739, B = 843689746, arrivals 136/90. -/
theorem cell8_arrivals :
    iter 136 843689746 = 1 ∧ iter 90 7593207713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843689746 ↔ P 7593207713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 2. -/
theorem cell8_meet : iter 135 843689746 = iter 135 7593207713 := by
  decide +kernel
/-- Cell 9 at j = 2860: u = 675 + 2860*1024 = 2929315, B = 1687285522, arrivals 229/137. -/
theorem cell9_arrivals :
    iter 229 1687285522 = 1 ∧ iter 137 15185569697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1687285522 ↔ P 15185569697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 228, value 2. -/
theorem cell9_meet : iter 228 1687285522 = iter 228 15185569697 := by
  decide +kernel
/-- Cell 10 at j = 2860: u = 163 + 2860*2048 = 5857443, B = 3373887250, arrivals 89/222. -/
theorem cell10_arrivals :
    iter 89 3373887250 = 1 ∧ iter 222 30364985249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3373887250 ↔ P 30364985249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3373887250 ≠ iter k 30364985249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2860: u = 1187 + 2860*4096 = 11715747, B = 6748270354, arrivals 193/93. -/
theorem cell11_arrivals :
    iter 193 6748270354 = 1 ∧ iter 93 60734433185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6748270354 ↔ P 60734433185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 6748270354 = iter 192 60734433185 := by
  decide +kernel
/-- Cell 12 at j = 2860: u = 7331 + 2860*8192 = 23436451, B = 13499395858, arrivals 232/232. -/
theorem cell12_arrivals :
    iter 232 13499395858 = 1 ∧ iter 232 121494562721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13499395858 ↔ P 121494562721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 107, value 1175600. -/
theorem cell12_meet : iter 107 13499395858 = iter 107 121494562721 := by
  decide +kernel
/-- Cell 13 at j = 2860: u = 3235 + 2860*16384 = 46861475, B = 26992209682, arrivals 157/225. -/
theorem cell13_arrivals :
    iter 157 26992209682 = 1 ∧ iter 225 242929887137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26992209682 ↔ P 242929887137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 224, value 2. -/
theorem cell13_meet : iter 224 26992209682 = iter 224 242929887137 := by
  decide +kernel
/-- Cell 14 at j = 2860: u = 11427 + 2860*32768 = 93727907, B = 53987274514, arrivals 142/96. -/
theorem cell14_arrivals :
    iter 142 53987274514 = 1 ∧ iter 96 485885470625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53987274514 ↔ P 485885470625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 141, value 2. -/
theorem cell14_meet : iter 141 53987274514 = iter 141 485885470625 := by
  decide +kernel
/-- Cell 16 at j = 2860: u = 27811 + 2860*131072 = 374893731, B = 215938789138, arrivals 255/198. -/
theorem cell16_arrivals :
    iter 255 215938789138 = 1 ∧ iter 198 1943449102241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215938789138 ↔ P 1943449102241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 215938789138 ≠ iter k 1943449102241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2860: u = 224419 + 2860*262144 = 749956259, B = 431974805266, arrivals 99/237. -/
theorem cell17_arrivals :
    iter 99 431974805266 = 1 ∧ iter 237 3887773247393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431974805266 ↔ P 3887773247393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 236, value 2. -/
theorem cell17_meet : iter 236 431974805266 = iter 236 3887773247393 := by
  decide +kernel
/-- Cell 18 at j = 2860: u = 93347 + 2860*524288 = 1499557027, B = 863744847634, arrivals 154/230. -/
theorem cell18_arrivals :
    iter 154 863744847634 = 1 ∧ iter 230 7773703628705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863744847634 ↔ P 7773703628705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 863744847634 = iter 229 7773703628705 := by
  decide +kernel
/-- Cell 28 at j = 2860: u = 409824419 + 2860*452984832 = 1295946443939, B = 746465151708946, arrivals 167/205. -/
theorem cell28_arrivals :
    iter 167 746465151708946 = 1 ∧ iter 205 6718186365380513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746465151708946 ↔ P 6718186365380513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 204, value 2. -/
theorem cell28_meet : iter 204 746465151708946 = iter 204 6718186365380513 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2860: [10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3373887250 ≠ iter k 30364985249 ∧
    iter k 215938789138 ≠ iter k 1943449102241 :=
  ⟨cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2860
