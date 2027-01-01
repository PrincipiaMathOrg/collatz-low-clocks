set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4183.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4183, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4183 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4183.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4183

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










/-- Cell 0 at j = 4183: u = 0 + 4183*2 = 8366, B = 4818898, arrivals 257/65. -/
theorem cell0_arrivals :
    iter 257 4818898 = 1 ∧ iter 65 43370081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4818898 ↔ P 43370081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 256, value 2. -/
theorem cell0_meet : iter 256 4818898 = iter 256 43370081 := by
  decide +kernel
/-- Cell 1 at j = 4183: u = 1 + 4183*4 = 16733, B = 9638290, arrivals 66/136. -/
theorem cell1_arrivals :
    iter 66 9638290 = 1 ∧ iter 136 86744609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9638290 ↔ P 86744609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 9638290 = iter 135 86744609 := by
  decide +kernel
/-- Cell 2 at j = 4183: u = 7 + 4183*8 = 33471, B = 19279378, arrivals 156/156. -/
theorem cell2_arrivals :
    iter 156 19279378 = 1 ∧ iter 156 173514401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19279378 ↔ P 173514401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 35, value 652151. -/
theorem cell2_meet : iter 35 19279378 = iter 35 173514401 := by
  decide +kernel
/-- Cell 3 at j = 4183: u = 11 + 4183*16 = 66939, B = 38556946, arrivals 176/176. -/
theorem cell3_arrivals :
    iter 176 38556946 = 1 ∧ iter 176 347012513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38556946 ↔ P 347012513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 440678. -/
theorem cell3_meet : iter 54 38556946 = iter 54 347012513 := by
  decide +kernel
/-- Cell 4 at j = 4183: u = 19 + 4183*32 = 133875, B = 77112082, arrivals 85/123. -/
theorem cell4_arrivals :
    iter 85 77112082 = 1 ∧ iter 123 694008737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77112082 ↔ P 694008737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 77112082 = iter 122 694008737 := by
  decide +kernel
/-- Cell 5 at j = 4183: u = 3 + 4183*64 = 267715, B = 154203922, arrivals 159/170. -/
theorem cell5_arrivals :
    iter 159 154203922 = 1 ∧ iter 170 1387835297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154203922 ↔ P 1387835297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 154203922 ≠ iter k 1387835297 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4183: u = 99 + 4183*128 = 535523, B = 308461330, arrivals 152/87. -/
theorem cell6_arrivals :
    iter 152 308461330 = 1 ∧ iter 87 2776151969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308461330 ↔ P 2776151969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 308461330 ≠ iter k 2776151969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4183: u = 35 + 4183*256 = 1070883, B = 616828690, arrivals 199/72. -/
theorem cell7_arrivals :
    iter 199 616828690 = 1 ∧ iter 72 5551458209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616828690 ↔ P 5551458209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 616828690 ≠ iter k 5551458209 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4183: u = 419 + 4183*512 = 2142115, B = 1233858322, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 1233858322 = 1 ∧ iter 97 11104724897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233858322 ↔ P 11104724897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 75, value 1640. -/
theorem cell8_meet : iter 75 1233858322 = iter 75 11104724897 := by
  decide +kernel
/-- Cell 9 at j = 4183: u = 675 + 4183*1024 = 4284067, B = 2467622674, arrivals 155/144. -/
theorem cell9_arrivals :
    iter 155 2467622674 = 1 ∧ iter 144 22208604065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2467622674 ↔ P 22208604065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2467622674 ≠ iter k 22208604065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4183: u = 163 + 4183*2048 = 8566947, B = 4934561554, arrivals 164/129. -/
theorem cell10_arrivals :
    iter 164 4934561554 = 1 ∧ iter 129 44411053985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4934561554 ↔ P 44411053985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4934561554 ≠ iter k 44411053985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4183: u = 1187 + 4183*4096 = 17134755, B = 9869618962, arrivals 230/146. -/
theorem cell11_arrivals :
    iter 230 9869618962 = 1 ∧ iter 146 88826570657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9869618962 ↔ P 88826570657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 229, value 2. -/
theorem cell11_meet : iter 229 9869618962 = iter 229 88826570657 := by
  decide +kernel
/-- Cell 12 at j = 4183: u = 7331 + 4183*8192 = 34274467, B = 19742093074, arrivals 250/147. -/
theorem cell12_arrivals :
    iter 250 19742093074 = 1 ∧ iter 147 177678837665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19742093074 ↔ P 177678837665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19742093074 ≠ iter k 177678837665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4183: u = 3235 + 4183*16384 = 68537507, B = 39477604114, arrivals 110/194. -/
theorem cell13_arrivals :
    iter 110 39477604114 = 1 ∧ iter 194 355298437025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39477604114 ↔ P 355298437025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 39477604114 = iter 193 355298437025 := by
  decide +kernel
/-- Cell 14 at j = 4183: u = 11427 + 4183*32768 = 137079971, B = 78958063378, arrivals 149/149. -/
theorem cell14_arrivals :
    iter 149 78958063378 = 1 ∧ iter 149 710622570401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78958063378 ↔ P 710622570401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 14100500. -/
theorem cell14_meet : iter 60 78958063378 = iter 60 710622570401 := by
  decide +kernel
/-- Cell 16 at j = 4183: u = 27811 + 4183*131072 = 548301987, B = 315821944594, arrivals 81/262. -/
theorem cell16_arrivals :
    iter 81 315821944594 = 1 ∧ iter 262 2842397501345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315821944594 ↔ P 2842397501345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 315821944594 ≠ iter k 2842397501345 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4183: u = 224419 + 4183*262144 = 1096772771, B = 631741116178, arrivals 190/201. -/
theorem cell17_arrivals :
    iter 190 631741116178 = 1 ∧ iter 201 5685670045601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631741116178 ↔ P 5685670045601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 631741116178 ≠ iter k 5685670045601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4183: u = 93347 + 4183*524288 = 2193190051, B = 1263277469458, arrivals 191/210. -/
theorem cell18_arrivals :
    iter 191 1263277469458 = 1 ∧ iter 210 11369497225121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1263277469458 ↔ P 11369497225121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1263277469458 ≠ iter k 11369497225121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4183: u = 409824419 + 4183*452984832 = 1895245376675, B = 1091661336964882, arrivals 245/188. -/
theorem cell28_arrivals :
    iter 245 1091661336964882 = 1 ∧ iter 188 9824952032683937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1091661336964882 ↔ P 9824952032683937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1091661336964882 ≠ iter k 9824952032683937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 4183: [5, 6, 7, 9, 10, 12, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 154203922 ≠ iter k 1387835297 ∧
    iter k 308461330 ≠ iter k 2776151969 ∧
    iter k 616828690 ≠ iter k 5551458209 ∧
    iter k 2467622674 ≠ iter k 22208604065 ∧
    iter k 4934561554 ≠ iter k 44411053985 ∧
    iter k 19742093074 ≠ iter k 177678837665 ∧
    iter k 315821944594 ≠ iter k 2842397501345 ∧
    iter k 631741116178 ≠ iter k 5685670045601 ∧
    iter k 1263277469458 ≠ iter k 11369497225121 ∧
    iter k 1091661336964882 ≠ iter k 9824952032683937 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4183
