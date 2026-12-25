set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2357.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2357, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2357 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2357.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2357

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










/-- Cell 0 at j = 2357: u = 0 + 2357*2 = 4714, B = 2715346, arrivals 131/169. -/
theorem cell0_arrivals :
    iter 131 2715346 = 1 ∧ iter 169 24438113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2715346 ↔ P 24438113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2715346 = iter 168 24438113 := by
  decide +kernel
/-- Cell 1 at j = 2357: u = 1 + 2357*4 = 9429, B = 5431186, arrivals 170/151. -/
theorem cell1_arrivals :
    iter 170 5431186 = 1 ∧ iter 151 48880673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5431186 ↔ P 48880673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5431186 ≠ iter k 48880673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2357: u = 7 + 2357*8 = 18863, B = 10865170, arrivals 98/114. -/
theorem cell2_arrivals :
    iter 98 10865170 = 1 ∧ iter 114 97786529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10865170 ↔ P 97786529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 10865170 = iter 113 97786529 := by
  decide +kernel
/-- Cell 3 at j = 2357: u = 11 + 2357*16 = 37723, B = 21728530, arrivals 96/134. -/
theorem cell3_arrivals :
    iter 96 21728530 = 1 ∧ iter 134 195556769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21728530 ↔ P 195556769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 21728530 = iter 133 195556769 := by
  decide +kernel
/-- Cell 4 at j = 2357: u = 19 + 2357*32 = 75443, B = 43455250, arrivals 146/211. -/
theorem cell4_arrivals :
    iter 146 43455250 = 1 ∧ iter 211 391097249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43455250 ↔ P 391097249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 43455250 ≠ iter k 391097249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2357: u = 3 + 2357*64 = 150851, B = 86890258, arrivals 117/193. -/
theorem cell5_arrivals :
    iter 117 86890258 = 1 ∧ iter 193 782012321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86890258 ↔ P 782012321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 86890258 = iter 192 782012321 := by
  decide +kernel
/-- Cell 6 at j = 2357: u = 99 + 2357*128 = 301795, B = 173834002, arrivals 167/99. -/
theorem cell6_arrivals :
    iter 167 173834002 = 1 ∧ iter 99 1564506017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173834002 ↔ P 1564506017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 166, value 2. -/
theorem cell6_meet : iter 166 173834002 = iter 166 1564506017 := by
  decide +kernel
/-- Cell 7 at j = 2357: u = 35 + 2357*256 = 603427, B = 347574034, arrivals 119/138. -/
theorem cell7_arrivals :
    iter 119 347574034 = 1 ∧ iter 138 3128166305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347574034 ↔ P 3128166305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 347574034 ≠ iter k 3128166305 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2357: u = 419 + 2357*512 = 1207203, B = 695349010, arrivals 150/150. -/
theorem cell8_arrivals :
    iter 150 695349010 = 1 ∧ iter 150 6258141089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695349010 ↔ P 6258141089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 66078362. -/
theorem cell8_meet : iter 24 695349010 = iter 24 6258141089 := by
  decide +kernel
/-- Cell 9 at j = 2357: u = 675 + 2357*1024 = 2414243, B = 1390604050, arrivals 140/151. -/
theorem cell9_arrivals :
    iter 140 1390604050 = 1 ∧ iter 151 12515436449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1390604050 ↔ P 12515436449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1390604050 ≠ iter k 12515436449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2357: u = 163 + 2357*2048 = 4827299, B = 2780524306, arrivals 141/217. -/
theorem cell10_arrivals :
    iter 141 2780524306 = 1 ∧ iter 217 25024718753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2780524306 ↔ P 25024718753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 216, value 2. -/
theorem cell10_meet : iter 216 2780524306 = iter 216 25024718753 := by
  decide +kernel
/-- Cell 11 at j = 2357: u = 1187 + 2357*4096 = 9655459, B = 5561544466, arrivals 180/180. -/
theorem cell11_arrivals :
    iter 180 5561544466 = 1 ∧ iter 180 50053900193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5561544466 ↔ P 50053900193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 125417504. -/
theorem cell11_meet : iter 34 5561544466 = iter 34 50053900193 := by
  decide +kernel
/-- Cell 12 at j = 2357: u = 7331 + 2357*8192 = 19315875, B = 11125944082, arrivals 154/200. -/
theorem cell12_arrivals :
    iter 154 11125944082 = 1 ∧ iter 200 100133496737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11125944082 ↔ P 100133496737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 11125944082 = iter 199 100133496737 := by
  decide +kernel
/-- Cell 13 at j = 2357: u = 3235 + 2357*16384 = 38620323, B = 22245306130, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 22245306130 = 1 ∧ iter 144 200207755169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22245306130 ↔ P 200207755169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 3720125. -/
theorem cell13_meet : iter 49 22245306130 = iter 49 200207755169 := by
  decide +kernel
/-- Cell 14 at j = 2357: u = 11427 + 2357*32768 = 77245603, B = 44493467410, arrivals 156/164. -/
theorem cell14_arrivals :
    iter 156 44493467410 = 1 ∧ iter 164 400441206689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44493467410 ↔ P 400441206689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 2. -/
theorem cell14_meet : iter 163 44493467410 = iter 163 400441206689 := by
  decide +kernel
/-- Cell 16 at j = 2357: u = 27811 + 2357*131072 = 308964515, B = 177963560722, arrivals 166/147. -/
theorem cell16_arrivals :
    iter 166 177963560722 = 1 ∧ iter 147 1601672046497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177963560722 ↔ P 1601672046497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 177963560722 ≠ iter k 1601672046497 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2357: u = 224419 + 2357*262144 = 618097827, B = 356024348434, arrivals 110/159. -/
theorem cell17_arrivals :
    iter 110 356024348434 = 1 ∧ iter 159 3204219135905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356024348434 ↔ P 3204219135905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 356024348434 ≠ iter k 3204219135905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2357: u = 93347 + 2357*524288 = 1235840163, B = 711843933970, arrivals 149/187. -/
theorem cell18_arrivals :
    iter 149 711843933970 = 1 ∧ iter 187 6406595405729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711843933970 ↔ P 6406595405729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 711843933970 = iter 186 6406595405729 := by
  decide +kernel
/-- Cell 28 at j = 2357: u = 409824419 + 2357*452984832 = 1068095073443, B = 615222762303250, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 615222762303250 = 1 ∧ iter 211 5537004860729249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615222762303250 ↔ P 5537004860729249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 130213649558. -/
theorem cell28_meet : iter 55 615222762303250 = iter 55 5537004860729249 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2357: [1, 4, 7, 9, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5431186 ≠ iter k 48880673 ∧
    iter k 43455250 ≠ iter k 391097249 ∧
    iter k 347574034 ≠ iter k 3128166305 ∧
    iter k 1390604050 ≠ iter k 12515436449 ∧
    iter k 177963560722 ≠ iter k 1601672046497 ∧
    iter k 356024348434 ≠ iter k 3204219135905 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2357
