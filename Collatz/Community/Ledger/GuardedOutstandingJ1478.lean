set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1478.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1478, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1478 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1478.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1478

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










/-- Cell 0 at j = 1478: u = 0 + 1478*2 = 2956, B = 1702738, arrivals 78/89. -/
theorem cell0_arrivals :
    iter 78 1702738 = 1 ∧ iter 89 15324641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1702738 ↔ P 15324641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1702738 ≠ iter k 15324641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1478: u = 1 + 1478*4 = 5913, B = 3405970, arrivals 117/144. -/
theorem cell1_arrivals :
    iter 117 3405970 = 1 ∧ iter 144 30653729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3405970 ↔ P 30653729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3405970 ≠ iter k 30653729 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1478: u = 7 + 1478*8 = 11831, B = 6814738, arrivals 88/210. -/
theorem cell2_arrivals :
    iter 88 6814738 = 1 ∧ iter 210 61332641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6814738 ↔ P 61332641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 209, value 2. -/
theorem cell2_meet : iter 209 6814738 = iter 209 61332641 := by
  decide +kernel
/-- Cell 3 at j = 1478: u = 11 + 1478*16 = 23659, B = 13627666, arrivals 165/165. -/
theorem cell3_arrivals :
    iter 165 13627666 = 1 ∧ iter 165 122648993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13627666 ↔ P 122648993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 1639016. -/
theorem cell3_meet : iter 30 13627666 = iter 30 122648993 := by
  decide +kernel
/-- Cell 4 at j = 1478: u = 19 + 1478*32 = 47315, B = 27253522, arrivals 82/82. -/
theorem cell4_arrivals :
    iter 82 27253522 = 1 ∧ iter 82 245281697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27253522 ↔ P 245281697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 273152. -/
theorem cell4_meet : iter 32 27253522 = iter 32 245281697 := by
  decide +kernel
/-- Cell 5 at j = 1478: u = 3 + 1478*64 = 94595, B = 54486802, arrivals 91/94. -/
theorem cell5_arrivals :
    iter 91 54486802 = 1 ∧ iter 94 490381217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54486802 ↔ P 490381217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 54486802 ≠ iter k 490381217 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1478: u = 99 + 1478*128 = 189283, B = 109027090, arrivals 168/130. -/
theorem cell6_arrivals :
    iter 168 109027090 = 1 ∧ iter 130 981243809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109027090 ↔ P 981243809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 167, value 2. -/
theorem cell6_meet : iter 167 109027090 = iter 167 981243809 := by
  decide +kernel
/-- Cell 7 at j = 1478: u = 35 + 1478*256 = 378403, B = 217960210, arrivals 131/66. -/
theorem cell7_arrivals :
    iter 131 217960210 = 1 ∧ iter 66 1961641889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217960210 ↔ P 1961641889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 217960210 ≠ iter k 1961641889 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1478: u = 419 + 1478*512 = 757155, B = 436121362, arrivals 170/170. -/
theorem cell8_arrivals :
    iter 170 436121362 = 1 ∧ iter 170 3925092257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436121362 ↔ P 3925092257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 56, value 46154. -/
theorem cell8_meet : iter 56 436121362 = iter 56 3925092257 := by
  decide +kernel
/-- Cell 9 at j = 1478: u = 675 + 1478*1024 = 1514147, B = 872148754, arrivals 133/133. -/
theorem cell9_arrivals :
    iter 133 872148754 = 1 ∧ iter 133 7849338785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872148754 ↔ P 7849338785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 92297. -/
theorem cell9_meet : iter 56 872148754 = iter 56 7849338785 := by
  decide +kernel
/-- Cell 10 at j = 1478: u = 163 + 1478*2048 = 3027107, B = 1743613714, arrivals 99/237. -/
theorem cell10_arrivals :
    iter 99 1743613714 = 1 ∧ iter 237 15692523425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1743613714 ↔ P 15692523425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 236, value 2. -/
theorem cell10_meet : iter 236 1743613714 = iter 236 15692523425 := by
  decide +kernel
/-- Cell 11 at j = 1478: u = 1187 + 1478*4096 = 6055075, B = 3487723282, arrivals 219/135. -/
theorem cell11_arrivals :
    iter 219 3487723282 = 1 ∧ iter 135 31389509537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3487723282 ↔ P 31389509537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 218, value 2. -/
theorem cell11_meet : iter 218 3487723282 = iter 218 31389509537 := by
  decide +kernel
/-- Cell 12 at j = 1478: u = 7331 + 1478*8192 = 12115107, B = 6978301714, arrivals 155/155. -/
theorem cell12_arrivals :
    iter 155 6978301714 = 1 ∧ iter 155 62804715425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6978301714 ↔ P 62804715425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 73, value 1370. -/
theorem cell12_meet : iter 73 6978301714 = iter 73 62804715425 := by
  decide +kernel
/-- Cell 13 at j = 1478: u = 3235 + 1478*16384 = 24218787, B = 13950021394, arrivals 102/102. -/
theorem cell13_arrivals :
    iter 102 13950021394 = 1 ∧ iter 102 125550192545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13950021394 ↔ P 125550192545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 10497998. -/
theorem cell13_meet : iter 50 13950021394 = iter 50 125550192545 := by
  decide +kernel
/-- Cell 14 at j = 1478: u = 11427 + 1478*32768 = 48442531, B = 27902897938, arrivals 222/152. -/
theorem cell14_arrivals :
    iter 222 27902897938 = 1 ∧ iter 152 251126081441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27902897938 ↔ P 251126081441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 221, value 2. -/
theorem cell14_meet : iter 221 27902897938 = iter 221 251126081441 := by
  decide +kernel
/-- Cell 16 at j = 1478: u = 27811 + 1478*131072 = 193752227, B = 111601282834, arrivals 178/235. -/
theorem cell16_arrivals :
    iter 178 111601282834 = 1 ∧ iter 235 1004411545505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111601282834 ↔ P 1004411545505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 111601282834 ≠ iter k 1004411545505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1478: u = 224419 + 1478*262144 = 387673251, B = 223299792658, arrivals 225/179. -/
theorem cell17_arrivals :
    iter 225 223299792658 = 1 ∧ iter 179 2009698133921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223299792658 ↔ P 2009698133921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 224, value 2. -/
theorem cell17_meet : iter 224 223299792658 = iter 224 2009698133921 := by
  decide +kernel
/-- Cell 18 at j = 1478: u = 93347 + 1478*524288 = 774991011, B = 446394822418, arrivals 329/310. -/
theorem cell18_arrivals :
    iter 329 446394822418 = 1 ∧ iter 310 4017553401761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446394822418 ↔ P 4017553401761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 446394822418 ≠ iter k 4017553401761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1478: u = 409824419 + 1478*452984832 = 669921406115, B = 385874729922322, arrivals 166/245. -/
theorem cell28_arrivals :
    iter 166 385874729922322 = 1 ∧ iter 245 3472872569300897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385874729922322 ↔ P 3472872569300897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 385874729922322 ≠ iter k 3472872569300897 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1478: [0, 1, 5, 7, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1702738 ≠ iter k 15324641 ∧
    iter k 3405970 ≠ iter k 30653729 ∧
    iter k 54486802 ≠ iter k 490381217 ∧
    iter k 217960210 ≠ iter k 1961641889 ∧
    iter k 111601282834 ≠ iter k 1004411545505 ∧
    iter k 446394822418 ≠ iter k 4017553401761 ∧
    iter k 385874729922322 ≠ iter k 3472872569300897 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1478
