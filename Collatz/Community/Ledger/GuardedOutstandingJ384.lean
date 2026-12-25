set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 384.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 384, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 384 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 384.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ384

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










/-- Cell 0 at j = 384: u = 0 + 384*2 = 768, B = 442450, arrivals 65/141. -/
theorem cell0_arrivals :
    iter 65 442450 = 1 ∧ iter 141 3982049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442450 ↔ P 3982049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 442450 = iter 140 3982049 := by
  decide +kernel
/-- Cell 1 at j = 384: u = 1 + 384*4 = 1537, B = 885394, arrivals 226/169. -/
theorem cell1_arrivals :
    iter 226 885394 = 1 ∧ iter 169 7968545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885394 ↔ P 7968545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 885394 ≠ iter k 7968545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 384: u = 7 + 384*8 = 3079, B = 1773586, arrivals 67/113. -/
theorem cell2_arrivals :
    iter 67 1773586 = 1 ∧ iter 113 15962273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1773586 ↔ P 15962273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 1773586 = iter 112 15962273 := by
  decide +kernel
/-- Cell 3 at j = 384: u = 11 + 384*16 = 6155, B = 3545362, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 3545362 = 1 ∧ iter 87 31908257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3545362 ↔ P 31908257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 101189. -/
theorem cell3_meet : iter 40 3545362 = iter 40 31908257 := by
  decide +kernel
/-- Cell 4 at j = 384: u = 19 + 384*32 = 12307, B = 7088914, arrivals 83/172. -/
theorem cell4_arrivals :
    iter 83 7088914 = 1 ∧ iter 172 63800225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7088914 ↔ P 63800225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7088914 ≠ iter k 63800225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 384: u = 3 + 384*64 = 24579, B = 14157586, arrivals 119/70. -/
theorem cell5_arrivals :
    iter 119 14157586 = 1 ∧ iter 70 127418273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14157586 ↔ P 127418273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14157586 ≠ iter k 127418273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 384: u = 99 + 384*128 = 49251, B = 28368658, arrivals 63/185. -/
theorem cell6_arrivals :
    iter 63 28368658 = 1 ∧ iter 185 255317921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28368658 ↔ P 255317921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 2. -/
theorem cell6_meet : iter 184 28368658 = iter 184 255317921 := by
  decide +kernel
/-- Cell 7 at j = 384: u = 35 + 384*256 = 98339, B = 56643346, arrivals 56/56. -/
theorem cell7_arrivals :
    iter 56 56643346 = 1 ∧ iter 56 509790113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56643346 ↔ P 509790113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5670731. -/
theorem cell7_meet : iter 16 56643346 = iter 16 509790113 := by
  decide +kernel
/-- Cell 8 at j = 384: u = 419 + 384*512 = 197027, B = 113487634, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 113487634 = 1 ∧ iter 149 1021388705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113487634 ↔ P 1021388705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 8521184. -/
theorem cell8_meet : iter 18 113487634 = iter 18 1021388705 := by
  decide +kernel
/-- Cell 9 at j = 384: u = 675 + 384*1024 = 393891, B = 226881298, arrivals 93/150. -/
theorem cell9_arrivals :
    iter 93 226881298 = 1 ∧ iter 150 2041931681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226881298 ↔ P 2041931681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 226881298 ≠ iter k 2041931681 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 384: u = 163 + 384*2048 = 786595, B = 453078802, arrivals 75/173. -/
theorem cell10_arrivals :
    iter 75 453078802 = 1 ∧ iter 173 4077709217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453078802 ↔ P 4077709217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 453078802 = iter 172 4077709217 := by
  decide +kernel
/-- Cell 11 at j = 384: u = 1187 + 384*4096 = 1574051, B = 906653458, arrivals 152/114. -/
theorem cell11_arrivals :
    iter 152 906653458 = 1 ∧ iter 114 8159881121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906653458 ↔ P 8159881121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 906653458 = iter 151 8159881121 := by
  decide +kernel
/-- Cell 12 at j = 384: u = 7331 + 384*8192 = 3153059, B = 1816162066, arrivals 91/172. -/
theorem cell12_arrivals :
    iter 91 1816162066 = 1 ∧ iter 172 16345458593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1816162066 ↔ P 16345458593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1816162066 ≠ iter k 16345458593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 384: u = 3235 + 384*16384 = 6294691, B = 3625742098, arrivals 162/176. -/
theorem cell13_arrivals :
    iter 162 3625742098 = 1 ∧ iter 176 32631678881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3625742098 ↔ P 32631678881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 3625742098 = iter 175 32631678881 := by
  decide +kernel
/-- Cell 14 at j = 384: u = 11427 + 384*32768 = 12594339, B = 7254339346, arrivals 239/239. -/
theorem cell14_arrivals :
    iter 239 7254339346 = 1 ∧ iter 239 65289054113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7254339346 ↔ P 65289054113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 12494. -/
theorem cell14_meet : iter 119 7254339346 = iter 119 65289054113 := by
  decide +kernel
/-- Cell 16 at j = 384: u = 27811 + 384*131072 = 50359459, B = 29007048466, arrivals 203/184. -/
theorem cell16_arrivals :
    iter 203 29007048466 = 1 ∧ iter 184 261063436193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29007048466 ↔ P 261063436193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 29007048466 ≠ iter k 261063436193 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 384: u = 224419 + 384*262144 = 100887715, B = 58111323922, arrivals 96/96. -/
theorem cell17_arrivals :
    iter 96 58111323922 = 1 ∧ iter 96 523001915297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58111323922 ↔ P 523001915297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 75, value 8552. -/
theorem cell17_meet : iter 75 58111323922 = iter 75 523001915297 := by
  decide +kernel
/-- Cell 18 at j = 384: u = 93347 + 384*524288 = 201419939, B = 116017884946, arrivals 167/205. -/
theorem cell18_arrivals :
    iter 167 116017884946 = 1 ∧ iter 205 1044160964513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116017884946 ↔ P 1044160964513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 116017884946 = iter 204 1044160964513 := by
  decide +kernel
/-- Cell 28 at j = 384: u = 409824419 + 384*452984832 = 174355999907, B = 100429055946514, arrivals 256/229. -/
theorem cell28_arrivals :
    iter 256 100429055946514 = 1 ∧ iter 229 903861503518625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100429055946514 ↔ P 903861503518625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 100429055946514 ≠ iter k 903861503518625 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 384: [1, 4, 5, 9, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 885394 ≠ iter k 7968545 ∧
    iter k 7088914 ≠ iter k 63800225 ∧
    iter k 14157586 ≠ iter k 127418273 ∧
    iter k 226881298 ≠ iter k 2041931681 ∧
    iter k 1816162066 ≠ iter k 16345458593 ∧
    iter k 29007048466 ≠ iter k 261063436193 ∧
    iter k 100429055946514 ≠ iter k 903861503518625 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ384
