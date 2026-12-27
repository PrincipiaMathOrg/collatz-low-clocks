set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2760.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2760, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2760 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2760.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2760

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










/-- Cell 0 at j = 2760: u = 0 + 2760*2 = 5520, B = 3179602, arrivals 98/155. -/
theorem cell0_arrivals :
    iter 98 3179602 = 1 ∧ iter 155 28616417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3179602 ↔ P 28616417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3179602 ≠ iter k 28616417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2760: u = 1 + 2760*4 = 11041, B = 6359698, arrivals 129/72. -/
theorem cell1_arrivals :
    iter 129 6359698 = 1 ∧ iter 72 57237281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6359698 ↔ P 57237281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6359698 ≠ iter k 57237281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2760: u = 7 + 2760*8 = 22087, B = 12722194, arrivals 73/157. -/
theorem cell2_arrivals :
    iter 73 12722194 = 1 ∧ iter 157 114499745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12722194 ↔ P 114499745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 12722194 = iter 156 114499745 := by
  decide +kernel
/-- Cell 3 at j = 2760: u = 11 + 2760*16 = 44171, B = 25442578, arrivals 112/177. -/
theorem cell3_arrivals :
    iter 112 25442578 = 1 ∧ iter 177 228983201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25442578 ↔ P 228983201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25442578 ≠ iter k 228983201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2760: u = 19 + 2760*32 = 88339, B = 50883346, arrivals 75/159. -/
theorem cell4_arrivals :
    iter 75 50883346 = 1 ∧ iter 159 457950113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50883346 ↔ P 457950113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 50883346 = iter 158 457950113 := by
  decide +kernel
/-- Cell 5 at j = 2760: u = 3 + 2760*64 = 176643, B = 101746450, arrivals 76/76. -/
theorem cell5_arrivals :
    iter 76 101746450 = 1 ∧ iter 76 915718049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101746450 ↔ P 915718049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 7251653. -/
theorem cell5_meet : iter 26 101746450 = iter 26 915718049 := by
  decide +kernel
/-- Cell 6 at j = 2760: u = 99 + 2760*128 = 353379, B = 203546386, arrivals 180/126. -/
theorem cell6_arrivals :
    iter 180 203546386 = 1 ∧ iter 126 1831917473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203546386 ↔ P 1831917473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 203546386 = iter 179 1831917473 := by
  decide +kernel
/-- Cell 7 at j = 2760: u = 35 + 2760*256 = 706595, B = 406998802, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 406998802 = 1 ∧ iter 124 3662989217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406998802 ↔ P 3662989217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40745837. -/
theorem cell7_meet : iter 16 406998802 = iter 16 3662989217 := by
  decide +kernel
/-- Cell 8 at j = 2760: u = 419 + 2760*512 = 1413539, B = 814198546, arrivals 79/79. -/
theorem cell8_arrivals :
    iter 79 814198546 = 1 ∧ iter 79 7327786913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814198546 ↔ P 7327786913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 61133843. -/
theorem cell8_meet : iter 18 814198546 = iter 18 7327786913 := by
  decide +kernel
/-- Cell 9 at j = 2760: u = 675 + 2760*1024 = 2826915, B = 1628303122, arrivals 183/183. -/
theorem cell9_arrivals :
    iter 183 1628303122 = 1 ∧ iter 183 14654728097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1628303122 ↔ P 14654728097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 4835504. -/
theorem cell9_meet : iter 29 1628303122 = iter 29 14654728097 := by
  decide +kernel
/-- Cell 10 at j = 2760: u = 163 + 2760*2048 = 5652643, B = 3255922450, arrivals 127/192. -/
theorem cell10_arrivals :
    iter 127 3255922450 = 1 ∧ iter 192 29303302049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3255922450 ↔ P 29303302049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3255922450 ≠ iter k 29303302049 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2760: u = 1187 + 2760*4096 = 11306147, B = 6512340754, arrivals 139/223. -/
theorem cell11_arrivals :
    iter 139 6512340754 = 1 ∧ iter 223 58611066785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6512340754 ↔ P 58611066785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 222, value 2. -/
theorem cell11_meet : iter 222 6512340754 = iter 222 58611066785 := by
  decide +kernel
/-- Cell 12 at j = 2760: u = 7331 + 2760*8192 = 22617251, B = 13027536658, arrivals 140/186. -/
theorem cell12_arrivals :
    iter 140 13027536658 = 1 ∧ iter 186 117247829921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13027536658 ↔ P 117247829921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 185, value 2. -/
theorem cell12_meet : iter 185 13027536658 = iter 185 117247829921 := by
  decide +kernel
/-- Cell 13 at j = 2760: u = 3235 + 2760*16384 = 45223075, B = 26048491282, arrivals 271/168. -/
theorem cell13_arrivals :
    iter 271 26048491282 = 1 ∧ iter 168 234436421537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26048491282 ↔ P 234436421537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26048491282 ≠ iter k 234436421537 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2760: u = 11427 + 2760*32768 = 90451107, B = 52099837714, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 52099837714 = 1 ∧ iter 169 468898539425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52099837714 ↔ P 468898539425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 106, value 4151. -/
theorem cell14_meet : iter 106 52099837714 = iter 106 468898539425 := by
  decide +kernel
/-- Cell 16 at j = 2760: u = 27811 + 2760*131072 = 361786531, B = 208389041938, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 208389041938 = 1 ∧ iter 133 1875501377441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208389041938 ↔ P 1875501377441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 31399778. -/
theorem cell16_meet : iter 65 208389041938 = iter 65 1875501377441 := by
  decide +kernel
/-- Cell 17 at j = 2760: u = 224419 + 2760*262144 = 723741859, B = 416875310866, arrivals 172/172. -/
theorem cell17_arrivals :
    iter 172 416875310866 = 1 ∧ iter 172 3751877797793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416875310866 ↔ P 3751877797793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 52286132. -/
theorem cell17_meet : iter 51 416875310866 = iter 51 3751877797793 := by
  decide +kernel
/-- Cell 18 at j = 2760: u = 93347 + 2760*524288 = 1447128227, B = 833545858834, arrivals 135/173. -/
theorem cell18_arrivals :
    iter 135 833545858834 = 1 ∧ iter 173 7501912729505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833545858834 ↔ P 7501912729505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 172, value 2. -/
theorem cell18_meet : iter 172 833545858834 = iter 172 7501912729505 := by
  decide +kernel
/-- Cell 28 at j = 2760: u = 409824419 + 2760*452984832 = 1250647960739, B = 720373225385746, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 720373225385746 = 1 ∧ iter 197 6483359028471713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720373225385746 ↔ P 6483359028471713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 225625301021. -/
theorem cell28_meet : iter 37 720373225385746 = iter 37 6483359028471713 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2760: [0, 1, 3, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3179602 ≠ iter k 28616417 ∧
    iter k 6359698 ≠ iter k 57237281 ∧
    iter k 25442578 ≠ iter k 228983201 ∧
    iter k 3255922450 ≠ iter k 29303302049 ∧
    iter k 26048491282 ≠ iter k 234436421537 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2760
