set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2624.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2624, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2624 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2624.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2624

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










/-- Cell 0 at j = 2624: u = 0 + 2624*2 = 5248, B = 3022930, arrivals 90/128. -/
theorem cell0_arrivals :
    iter 90 3022930 = 1 ∧ iter 128 27206369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3022930 ↔ P 27206369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 3022930 = iter 127 27206369 := by
  decide +kernel
/-- Cell 1 at j = 2624: u = 1 + 2624*4 = 10497, B = 6046354, arrivals 91/167. -/
theorem cell1_arrivals :
    iter 91 6046354 = 1 ∧ iter 167 54417185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6046354 ↔ P 54417185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 166, value 2. -/
theorem cell1_meet : iter 166 6046354 = iter 166 54417185 := by
  decide +kernel
/-- Cell 2 at j = 2624: u = 7 + 2624*8 = 20999, B = 12095506, arrivals 214/141. -/
theorem cell2_arrivals :
    iter 214 12095506 = 1 ∧ iter 141 108859553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12095506 ↔ P 108859553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12095506 ≠ iter k 108859553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2624: u = 11 + 2624*16 = 41995, B = 24189202, arrivals 131/93. -/
theorem cell3_arrivals :
    iter 131 24189202 = 1 ∧ iter 93 217702817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24189202 ↔ P 217702817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 24189202 = iter 130 217702817 := by
  decide +kernel
/-- Cell 4 at j = 2624: u = 19 + 2624*32 = 83987, B = 48376594, arrivals 208/94. -/
theorem cell4_arrivals :
    iter 208 48376594 = 1 ∧ iter 94 435389345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48376594 ↔ P 435389345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 207, value 2. -/
theorem cell4_meet : iter 207 48376594 = iter 207 435389345 := by
  decide +kernel
/-- Cell 5 at j = 2624: u = 3 + 2624*64 = 167939, B = 96732946, arrivals 163/163. -/
theorem cell5_arrivals :
    iter 163 96732946 = 1 ∧ iter 163 870596513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96732946 ↔ P 870596513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 10894745. -/
theorem cell5_meet : iter 19 96732946 = iter 19 870596513 := by
  decide +kernel
/-- Cell 6 at j = 2624: u = 99 + 2624*128 = 335971, B = 193519378, arrivals 164/96. -/
theorem cell6_arrivals :
    iter 164 193519378 = 1 ∧ iter 96 1741674401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193519378 ↔ P 1741674401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 193519378 = iter 163 1741674401 := by
  decide +kernel
/-- Cell 7 at j = 2624: u = 35 + 2624*256 = 671779, B = 386944786, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 386944786 = 1 ∧ iter 97 3482503073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386944786 ↔ P 3482503073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38738171. -/
theorem cell7_meet : iter 16 386944786 = iter 16 3482503073 := by
  decide +kernel
/-- Cell 8 at j = 2624: u = 419 + 2624*512 = 1343907, B = 774090514, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 774090514 = 1 ∧ iter 128 6966814625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774090514 ↔ P 6966814625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 58122344. -/
theorem cell8_meet : iter 18 774090514 = iter 18 6966814625 := by
  decide +kernel
/-- Cell 9 at j = 2624: u = 675 + 2624*1024 = 2687651, B = 1548087058, arrivals 129/213. -/
theorem cell9_arrivals :
    iter 129 1548087058 = 1 ∧ iter 213 13932783521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1548087058 ↔ P 13932783521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 212, value 2. -/
theorem cell9_meet : iter 212 1548087058 = iter 212 13932783521 := by
  decide +kernel
/-- Cell 10 at j = 2624: u = 163 + 2624*2048 = 5374115, B = 3095490322, arrivals 100/138. -/
theorem cell10_arrivals :
    iter 100 3095490322 = 1 ∧ iter 138 27859412897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3095490322 ↔ P 27859412897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3095490322 = iter 137 27859412897 := by
  decide +kernel
/-- Cell 11 at j = 2624: u = 1187 + 2624*4096 = 10749091, B = 6191476498, arrivals 101/150. -/
theorem cell11_arrivals :
    iter 101 6191476498 = 1 ∧ iter 150 55723288481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6191476498 ↔ P 55723288481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6191476498 ≠ iter k 55723288481 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2624: u = 7331 + 2624*8192 = 21503139, B = 12385808146, arrivals 102/178. -/
theorem cell12_arrivals :
    iter 102 12385808146 = 1 ∧ iter 178 111472273313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12385808146 ↔ P 111472273313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 12385808146 = iter 177 111472273313 := by
  decide +kernel
/-- Cell 13 at j = 2624: u = 3235 + 2624*16384 = 42994851, B = 24765034258, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 24765034258 = 1 ∧ iter 152 222885308321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24765034258 ↔ P 222885308321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 35380739. -/
theorem cell13_meet : iter 57 24765034258 = iter 57 222885308321 := by
  decide +kernel
/-- Cell 14 at j = 2624: u = 11427 + 2624*32768 = 85994659, B = 49532923666, arrivals 142/245. -/
theorem cell14_arrivals :
    iter 142 49532923666 = 1 ∧ iter 245 445796312993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49532923666 ↔ P 445796312993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 49532923666 ≠ iter k 445796312993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2624: u = 27811 + 2624*131072 = 343960739, B = 198121385746, arrivals 155/247. -/
theorem cell16_arrivals :
    iter 155 198121385746 = 1 ∧ iter 247 1783092471713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198121385746 ↔ P 1783092471713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 246, value 2. -/
theorem cell16_meet : iter 246 198121385746 = iter 246 1783092471713 := by
  decide +kernel
/-- Cell 17 at j = 2624: u = 224419 + 2624*262144 = 688090275, B = 396339998482, arrivals 110/286. -/
theorem cell17_arrivals :
    iter 110 396339998482 = 1 ∧ iter 286 3567059986337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396339998482 ↔ P 3567059986337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 285, value 2. -/
theorem cell17_meet : iter 285 396339998482 = iter 285 3567059986337 := by
  decide +kernel
/-- Cell 18 at j = 2624: u = 93347 + 2624*524288 = 1375825059, B = 792475234066, arrivals 146/249. -/
theorem cell18_arrivals :
    iter 146 792475234066 = 1 ∧ iter 249 7132277106593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792475234066 ↔ P 7132277106593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 792475234066 ≠ iter k 7132277106593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2624: u = 409824419 + 2624*452984832 = 1189042023587, B = 684888205586194, arrivals 330/330. -/
theorem cell28_arrivals :
    iter 330 684888205586194 = 1 ∧ iter 330 6163993850275745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684888205586194 ↔ P 6163993850275745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 97, value 3102936185. -/
theorem cell28_meet : iter 97 684888205586194 = iter 97 6163993850275745 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2624: [2, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12095506 ≠ iter k 108859553 ∧
    iter k 6191476498 ≠ iter k 55723288481 ∧
    iter k 49532923666 ≠ iter k 445796312993 ∧
    iter k 792475234066 ≠ iter k 7132277106593 :=
  ⟨cell2_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2624
