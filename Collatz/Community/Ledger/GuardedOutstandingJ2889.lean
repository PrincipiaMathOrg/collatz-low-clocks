set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2889.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2889, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2889 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2889.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2889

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










/-- Cell 0 at j = 2889: u = 0 + 2889*2 = 5778, B = 3328210, arrivals 109/109. -/
theorem cell0_arrivals :
    iter 109 3328210 = 1 ∧ iter 109 29953889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3328210 ↔ P 29953889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 52, value 5636. -/
theorem cell0_meet : iter 52 3328210 = iter 52 29953889 := by
  decide +kernel
/-- Cell 1 at j = 2889: u = 1 + 2889*4 = 11557, B = 6656914, arrivals 91/126. -/
theorem cell1_arrivals :
    iter 91 6656914 = 1 ∧ iter 126 59912225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6656914 ↔ P 59912225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6656914 ≠ iter k 59912225 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2889: u = 7 + 2889*8 = 23119, B = 13316626, arrivals 119/138. -/
theorem cell2_arrivals :
    iter 119 13316626 = 1 ∧ iter 138 119849633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13316626 ↔ P 119849633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13316626 ≠ iter k 119849633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2889: u = 11 + 2889*16 = 46235, B = 26631442, arrivals 112/112. -/
theorem cell3_arrivals :
    iter 112 26631442 = 1 ∧ iter 112 239682977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26631442 ↔ P 239682977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 2847107. -/
theorem cell3_meet : iter 27 26631442 = iter 27 239682977 := by
  decide +kernel
/-- Cell 4 at j = 2889: u = 19 + 2889*32 = 92467, B = 53261074, arrivals 140/129. -/
theorem cell4_arrivals :
    iter 140 53261074 = 1 ∧ iter 129 479349665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53261074 ↔ P 479349665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53261074 ≠ iter k 479349665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2889: u = 3 + 2889*64 = 184899, B = 106501906, arrivals 98/141. -/
theorem cell5_arrivals :
    iter 98 106501906 = 1 ∧ iter 141 958517153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106501906 ↔ P 958517153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 106501906 ≠ iter k 958517153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2889: u = 99 + 2889*128 = 369891, B = 213057298, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 213057298 = 1 ∧ iter 134 1917515681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213057298 ↔ P 1917515681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 35994017. -/
theorem cell6_meet : iter 20 213057298 = iter 20 1917515681 := by
  decide +kernel
/-- Cell 7 at j = 2889: u = 35 + 2889*256 = 739619, B = 426020626, arrivals 254/254. -/
theorem cell7_arrivals :
    iter 254 426020626 = 1 ∧ iter 254 3834185633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426020626 ↔ P 3834185633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 63975251. -/
theorem cell7_meet : iter 17 426020626 = iter 17 3834185633 := by
  decide +kernel
/-- Cell 8 at j = 2889: u = 419 + 2889*512 = 1479587, B = 852242194, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 852242194 = 1 ∧ iter 125 7670179745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852242194 ↔ P 7670179745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 47992754. -/
theorem cell8_meet : iter 20 852242194 = iter 20 7670179745 := by
  decide +kernel
/-- Cell 9 at j = 2889: u = 675 + 2889*1024 = 2959011, B = 1704390418, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 1704390418 = 1 ∧ iter 191 15339513761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1704390418 ↔ P 15339513761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 47990108. -/
theorem cell9_meet : iter 21 1704390418 = iter 21 15339513761 := by
  decide +kernel
/-- Cell 10 at j = 2889: u = 163 + 2889*2048 = 5916835, B = 3408097042, arrivals 119/135. -/
theorem cell10_arrivals :
    iter 119 3408097042 = 1 ∧ iter 135 30672873377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3408097042 ↔ P 30672873377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 3408097042 = iter 134 30672873377 := by
  decide +kernel
/-- Cell 11 at j = 2889: u = 1187 + 2889*4096 = 11834531, B = 6816689938, arrivals 136/204. -/
theorem cell11_arrivals :
    iter 136 6816689938 = 1 ∧ iter 204 61350209441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6816689938 ↔ P 61350209441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 2. -/
theorem cell11_meet : iter 203 6816689938 = iter 203 61350209441 := by
  decide +kernel
/-- Cell 12 at j = 2889: u = 7331 + 2889*8192 = 23674019, B = 13636235026, arrivals 194/156. -/
theorem cell12_arrivals :
    iter 194 13636235026 = 1 ∧ iter 156 122726115233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13636235026 ↔ P 122726115233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13636235026 = iter 193 122726115233 := by
  decide +kernel
/-- Cell 13 at j = 2889: u = 3235 + 2889*16384 = 47336611, B = 27265888018, arrivals 106/214. -/
theorem cell13_arrivals :
    iter 106 27265888018 = 1 ∧ iter 214 245392992161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27265888018 ↔ P 245392992161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 27265888018 = iter 213 245392992161 := by
  decide +kernel
/-- Cell 14 at j = 2889: u = 11427 + 2889*32768 = 94678179, B = 54534631186, arrivals 142/196. -/
theorem cell14_arrivals :
    iter 142 54534631186 = 1 ∧ iter 196 490811680673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54534631186 ↔ P 490811680673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 54534631186 = iter 195 490811680673 := by
  decide +kernel
/-- Cell 16 at j = 2889: u = 27811 + 2889*131072 = 378694819, B = 218128215826, arrivals 209/125. -/
theorem cell16_arrivals :
    iter 209 218128215826 = 1 ∧ iter 125 1963153942433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218128215826 ↔ P 1963153942433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 218128215826 = iter 208 1963153942433 := by
  decide +kernel
/-- Cell 17 at j = 2889: u = 224419 + 2889*262144 = 757558435, B = 436353658642, arrivals 180/226. -/
theorem cell17_arrivals :
    iter 180 436353658642 = 1 ∧ iter 226 3927182927777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436353658642 ↔ P 3927182927777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 225, value 2. -/
theorem cell17_meet : iter 225 436353658642 = iter 225 3927182927777 := by
  decide +kernel
/-- Cell 18 at j = 2889: u = 93347 + 2889*524288 = 1514761379, B = 872502554386, arrivals 111/111. -/
theorem cell18_arrivals :
    iter 111 872502554386 = 1 ∧ iter 111 7852522989473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872502554386 ↔ P 7852522989473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 104, value 128. -/
theorem cell18_meet : iter 104 872502554386 = iter 104 7852522989473 := by
  decide +kernel
/-- Cell 28 at j = 2889: u = 409824419 + 2889*452984832 = 1309083004067, B = 754031810342674, arrivals 232/232. -/
theorem cell28_arrivals :
    iter 232 754031810342674 = 1 ∧ iter 232 6786286293084065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754031810342674 ↔ P 6786286293084065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 797064893102. -/
theorem cell28_meet : iter 40 754031810342674 = iter 40 6786286293084065 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2889: [1, 2, 4, 5]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6656914 ≠ iter k 59912225 ∧
    iter k 13316626 ≠ iter k 119849633 ∧
    iter k 53261074 ≠ iter k 479349665 ∧
    iter k 106501906 ≠ iter k 958517153 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k⟩

end GuardedOutstandingJ2889
