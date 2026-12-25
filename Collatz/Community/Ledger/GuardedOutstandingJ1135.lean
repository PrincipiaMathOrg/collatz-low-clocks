set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1135.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1135, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1135 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1135.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1135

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










/-- Cell 0 at j = 1135: u = 0 + 1135*2 = 2270, B = 1307602, arrivals 68/122. -/
theorem cell0_arrivals :
    iter 68 1307602 = 1 ∧ iter 122 11768417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1307602 ↔ P 11768417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 1307602 = iter 121 11768417 := by
  decide +kernel
/-- Cell 1 at j = 1135: u = 1 + 1135*4 = 4541, B = 2615698, arrivals 142/142. -/
theorem cell1_arrivals :
    iter 142 2615698 = 1 ∧ iter 142 23541281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2615698 ↔ P 23541281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 2492. -/
theorem cell1_meet : iter 56 2615698 = iter 56 23541281 := by
  decide +kernel
/-- Cell 2 at j = 1135: u = 7 + 1135*8 = 9087, B = 5234194, arrivals 105/189. -/
theorem cell2_arrivals :
    iter 105 5234194 = 1 ∧ iter 189 47107745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5234194 ↔ P 47107745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 5234194 = iter 188 47107745 := by
  decide +kernel
/-- Cell 3 at j = 1135: u = 11 + 1135*16 = 18171, B = 10466578, arrivals 68/117. -/
theorem cell3_arrivals :
    iter 68 10466578 = 1 ∧ iter 117 94199201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10466578 ↔ P 94199201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10466578 ≠ iter k 94199201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1135: u = 19 + 1135*32 = 36339, B = 20931346, arrivals 172/72. -/
theorem cell4_arrivals :
    iter 172 20931346 = 1 ∧ iter 72 188382113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20931346 ↔ P 188382113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 20931346 = iter 171 188382113 := by
  decide +kernel
/-- Cell 5 at j = 1135: u = 3 + 1135*64 = 72643, B = 41842450, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 41842450 = 1 ∧ iter 111 376582049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41842450 ↔ P 376582049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 68, value 574523. -/
theorem cell5_meet : iter 68 41842450 = iter 68 376582049 := by
  decide +kernel
/-- Cell 6 at j = 1135: u = 99 + 1135*128 = 145379, B = 83738386, arrivals 120/166. -/
theorem cell6_arrivals :
    iter 120 83738386 = 1 ∧ iter 166 753645473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83738386 ↔ P 753645473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 83738386 = iter 165 753645473 := by
  decide +kernel
/-- Cell 7 at j = 1135: u = 35 + 1135*256 = 290595, B = 167382802, arrivals 213/213. -/
theorem cell7_arrivals :
    iter 213 167382802 = 1 ∧ iter 213 1506445217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167382802 ↔ P 1506445217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 37703657. -/
theorem cell7_meet : iter 18 167382802 = iter 18 1506445217 := by
  decide +kernel
/-- Cell 8 at j = 1135: u = 419 + 1135*512 = 581539, B = 334966546, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 334966546 = 1 ∧ iter 195 3014698913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334966546 ↔ P 3014698913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 104, value 2882. -/
theorem cell8_meet : iter 104 334966546 = iter 104 3014698913 := by
  decide +kernel
/-- Cell 9 at j = 1135: u = 675 + 1135*1024 = 1162915, B = 669839122, arrivals 131/112. -/
theorem cell9_arrivals :
    iter 131 669839122 = 1 ∧ iter 112 6028552097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669839122 ↔ P 6028552097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 669839122 ≠ iter k 6028552097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1135: u = 163 + 1135*2048 = 2324643, B = 1338994450, arrivals 132/140. -/
theorem cell10_arrivals :
    iter 132 1338994450 = 1 ∧ iter 140 12050950049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1338994450 ↔ P 12050950049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 1338994450 = iter 139 12050950049 := by
  decide +kernel
/-- Cell 11 at j = 1135: u = 1187 + 1135*4096 = 4650147, B = 2678484754, arrivals 114/152. -/
theorem cell11_arrivals :
    iter 114 2678484754 = 1 ∧ iter 152 24106362785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2678484754 ↔ P 24106362785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 2678484754 = iter 151 24106362785 := by
  decide +kernel
/-- Cell 12 at j = 1135: u = 7331 + 1135*8192 = 9305251, B = 5359824658, arrivals 115/218. -/
theorem cell12_arrivals :
    iter 115 5359824658 = 1 ∧ iter 218 48238421921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5359824658 ↔ P 48238421921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5359824658 ≠ iter k 48238421921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1135: u = 3235 + 1135*16384 = 18599075, B = 10713067282, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 10713067282 = 1 ∧ iter 143 96417605537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10713067282 ↔ P 96417605537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 17895458. -/
theorem cell13_meet : iter 33 10713067282 = iter 33 96417605537 := by
  decide +kernel
/-- Cell 14 at j = 1135: u = 11427 + 1135*32768 = 37203107, B = 21428989714, arrivals 144/182. -/
theorem cell14_arrivals :
    iter 144 21428989714 = 1 ∧ iter 182 192860907425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21428989714 ↔ P 192860907425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 21428989714 = iter 181 192860907425 := by
  decide +kernel
/-- Cell 16 at j = 1135: u = 27811 + 1135*131072 = 148794531, B = 85705649938, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 85705649938 = 1 ∧ iter 146 771350849441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85705649938 ↔ P 771350849441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 123, value 344. -/
theorem cell16_meet : iter 123 85705649938 = iter 123 771350849441 := by
  decide +kernel
/-- Cell 17 at j = 1135: u = 224419 + 1135*262144 = 297757859, B = 171508526866, arrivals 120/120. -/
theorem cell17_arrivals :
    iter 120 171508526866 = 1 ∧ iter 120 1543576741793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171508526866 ↔ P 1543576741793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 1344458. -/
theorem cell17_meet : iter 55 171508526866 = iter 55 1543576741793 := by
  decide +kernel
/-- Cell 18 at j = 1135: u = 93347 + 1135*524288 = 595160227, B = 342812290834, arrivals 148/186. -/
theorem cell18_arrivals :
    iter 148 342812290834 = 1 ∧ iter 186 3085310617505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342812290834 ↔ P 3085310617505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 342812290834 = iter 185 3085310617505 := by
  decide +kernel
/-- Cell 28 at j = 1135: u = 409824419 + 1135*452984832 = 514547608739, B = 296379422633746, arrivals 210/237. -/
theorem cell28_arrivals :
    iter 210 296379422633746 = 1 ∧ iter 237 2667414803703713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296379422633746 ↔ P 2667414803703713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 296379422633746 ≠ iter k 2667414803703713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1135: [3, 9, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10466578 ≠ iter k 94199201 ∧
    iter k 669839122 ≠ iter k 6028552097 ∧
    iter k 5359824658 ≠ iter k 48238421921 ∧
    iter k 296379422633746 ≠ iter k 2667414803703713 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1135
