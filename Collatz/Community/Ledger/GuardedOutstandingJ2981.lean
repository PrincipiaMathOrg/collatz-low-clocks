set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2981.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2981, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2981 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2981.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2981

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










/-- Cell 0 at j = 2981: u = 0 + 2981*2 = 5962, B = 3434194, arrivals 163/144. -/
theorem cell0_arrivals :
    iter 163 3434194 = 1 ∧ iter 144 30907745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3434194 ↔ P 30907745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3434194 ≠ iter k 30907745 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2981: u = 1 + 2981*4 = 11925, B = 6868882, arrivals 156/164. -/
theorem cell1_arrivals :
    iter 156 6868882 = 1 ∧ iter 164 61819937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6868882 ↔ P 61819937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 6868882 = iter 163 61819937 := by
  decide +kernel
/-- Cell 2 at j = 2981: u = 7 + 2981*8 = 23855, B = 13740562, arrivals 127/89. -/
theorem cell2_arrivals :
    iter 127 13740562 = 1 ∧ iter 89 123665057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13740562 ↔ P 123665057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13740562 = iter 126 123665057 := by
  decide +kernel
/-- Cell 3 at j = 2981: u = 11 + 2981*16 = 47707, B = 27479314, arrivals 82/166. -/
theorem cell3_arrivals :
    iter 82 27479314 = 1 ∧ iter 166 247313825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27479314 ↔ P 247313825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 27479314 = iter 165 247313825 := by
  decide +kernel
/-- Cell 4 at j = 2981: u = 19 + 2981*32 = 95411, B = 54956818, arrivals 167/186. -/
theorem cell4_arrivals :
    iter 167 54956818 = 1 ∧ iter 186 494611361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54956818 ↔ P 494611361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54956818 ≠ iter k 494611361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2981: u = 3 + 2981*64 = 190787, B = 109893394, arrivals 168/168. -/
theorem cell5_arrivals :
    iter 168 109893394 = 1 ∧ iter 168 989040545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109893394 ↔ P 989040545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 58, value 706502. -/
theorem cell5_meet : iter 58 109893394 = iter 58 989040545 := by
  decide +kernel
/-- Cell 6 at j = 2981: u = 99 + 2981*128 = 381667, B = 219840274, arrivals 169/131. -/
theorem cell6_arrivals :
    iter 169 219840274 = 1 ∧ iter 131 1978562465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219840274 ↔ P 1978562465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 219840274 = iter 168 1978562465 := by
  decide +kernel
/-- Cell 7 at j = 2981: u = 35 + 2981*256 = 763171, B = 439586578, arrivals 170/94. -/
theorem cell7_arrivals :
    iter 170 439586578 = 1 ∧ iter 94 3956279201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439586578 ↔ P 3956279201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 439586578 = iter 169 3956279201 := by
  decide +kernel
/-- Cell 8 at j = 2981: u = 419 + 2981*512 = 1526691, B = 879374098, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 879374098 = 1 ∧ iter 152 7914366881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879374098 ↔ P 7914366881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 3718244. -/
theorem cell8_meet : iter 38 879374098 = iter 38 7914366881 := by
  decide +kernel
/-- Cell 9 at j = 2981: u = 675 + 2981*1024 = 3053219, B = 1758654226, arrivals 153/191. -/
theorem cell9_arrivals :
    iter 153 1758654226 = 1 ∧ iter 191 15827888033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1758654226 ↔ P 15827888033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 190, value 2. -/
theorem cell9_meet : iter 190 1758654226 = iter 190 15827888033 := by
  decide +kernel
/-- Cell 10 at j = 2981: u = 163 + 2981*2048 = 6105251, B = 3516624658, arrivals 173/173. -/
theorem cell10_arrivals :
    iter 173 3516624658 = 1 ∧ iter 173 31649621921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3516624658 ↔ P 31649621921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 75, value 41915. -/
theorem cell10_meet : iter 75 3516624658 = iter 75 31649621921 := by
  decide +kernel
/-- Cell 11 at j = 2981: u = 1187 + 2981*4096 = 12211363, B = 7033745170, arrivals 174/136. -/
theorem cell11_arrivals :
    iter 174 7033745170 = 1 ∧ iter 136 63303706529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7033745170 ↔ P 63303706529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 173, value 2. -/
theorem cell11_meet : iter 173 7033745170 = iter 173 63303706529 := by
  decide +kernel
/-- Cell 12 at j = 2981: u = 7331 + 2981*8192 = 24427683, B = 14070345490, arrivals 99/137. -/
theorem cell12_arrivals :
    iter 99 14070345490 = 1 ∧ iter 137 126633109409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14070345490 ↔ P 126633109409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 136, value 2. -/
theorem cell12_meet : iter 136 14070345490 = iter 136 126633109409 := by
  decide +kernel
/-- Cell 13 at j = 2981: u = 3235 + 2981*16384 = 48843939, B = 28134108946, arrivals 149/176. -/
theorem cell13_arrivals :
    iter 149 28134108946 = 1 ∧ iter 176 253206980513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28134108946 ↔ P 253206980513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28134108946 ≠ iter k 253206980513 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2981: u = 11427 + 2981*32768 = 97692835, B = 56271073042, arrivals 166/101. -/
theorem cell14_arrivals :
    iter 166 56271073042 = 1 ∧ iter 101 506439657377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56271073042 ↔ P 506439657377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56271073042 ≠ iter k 506439657377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2981: u = 27811 + 2981*131072 = 390753443, B = 225073983250, arrivals 103/141. -/
theorem cell16_arrivals :
    iter 103 225073983250 = 1 ∧ iter 141 2025665849249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225073983250 ↔ P 2025665849249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 140, value 2. -/
theorem cell16_meet : iter 140 225073983250 = iter 140 2025665849249 := by
  decide +kernel
/-- Cell 17 at j = 2981: u = 224419 + 2981*262144 = 781675683, B = 450245193490, arrivals 142/245. -/
theorem cell17_arrivals :
    iter 142 450245193490 = 1 ∧ iter 245 4052206741409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450245193490 ↔ P 4052206741409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 450245193490 ≠ iter k 4052206741409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2981: u = 93347 + 2981*524288 = 1562995875, B = 900285624082, arrivals 170/173. -/
theorem cell18_arrivals :
    iter 170 900285624082 = 1 ∧ iter 173 8102570616737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900285624082 ↔ P 8102570616737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 900285624082 ≠ iter k 8102570616737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2981: u = 409824419 + 2981*452984832 = 1350757608611, B = 778036382560018, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 778036382560018 = 1 ∧ iter 232 7002327443040161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 778036382560018 ↔ P 7002327443040161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 5789306810. -/
theorem cell28_meet : iter 63 778036382560018 = iter 63 7002327443040161 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2981: [0, 4, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3434194 ≠ iter k 30907745 ∧
    iter k 54956818 ≠ iter k 494611361 ∧
    iter k 28134108946 ≠ iter k 253206980513 ∧
    iter k 56271073042 ≠ iter k 506439657377 ∧
    iter k 450245193490 ≠ iter k 4052206741409 ∧
    iter k 900285624082 ≠ iter k 8102570616737 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2981
