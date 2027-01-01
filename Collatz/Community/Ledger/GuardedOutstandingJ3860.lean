set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3860.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3860, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3860 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3860.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3860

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










/-- Cell 0 at j = 3860: u = 0 + 3860*2 = 7720, B = 4446802, arrivals 230/111. -/
theorem cell0_arrivals :
    iter 230 4446802 = 1 ∧ iter 111 40021217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4446802 ↔ P 40021217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4446802 ≠ iter k 40021217 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3860: u = 1 + 3860*4 = 15441, B = 8894098, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8894098 = 1 ∧ iter 120 80046881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8894098 ↔ P 80046881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 47. -/
theorem cell1_meet : iter 54 8894098 = iter 54 80046881 := by
  decide +kernel
/-- Cell 2 at j = 3860: u = 7 + 3860*8 = 30887, B = 17790994, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 17790994 = 1 ∧ iter 113 160118945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17790994 ↔ P 160118945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 856865. -/
theorem cell2_meet : iter 44 17790994 = iter 44 160118945 := by
  decide +kernel
/-- Cell 3 at j = 3860: u = 11 + 3860*16 = 61771, B = 35580178, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 35580178 = 1 ∧ iter 114 320221601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35580178 ↔ P 320221601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 507746. -/
theorem cell3_meet : iter 41 35580178 = iter 41 320221601 := by
  decide +kernel
/-- Cell 4 at j = 3860: u = 19 + 3860*32 = 123539, B = 71158546, arrivals 115/115. -/
theorem cell4_arrivals :
    iter 115 71158546 = 1 ∧ iter 115 640426913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71158546 ↔ P 640426913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 281756. -/
theorem cell4_meet : iter 27 71158546 = iter 27 640426913 := by
  decide +kernel
/-- Cell 5 at j = 3860: u = 3 + 3860*64 = 247043, B = 142296850, arrivals 154/100. -/
theorem cell5_arrivals :
    iter 154 142296850 = 1 ∧ iter 100 1280671649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142296850 ↔ P 1280671649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 142296850 = iter 153 1280671649 := by
  decide +kernel
/-- Cell 6 at j = 3860: u = 99 + 3860*128 = 494179, B = 284647186, arrivals 101/87. -/
theorem cell6_arrivals :
    iter 101 284647186 = 1 ∧ iter 87 2561824673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284647186 ↔ P 2561824673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 100, value 2. -/
theorem cell6_meet : iter 100 284647186 = iter 100 2561824673 := by
  decide +kernel
/-- Cell 7 at j = 3860: u = 35 + 3860*256 = 988195, B = 569200402, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 569200402 = 1 ∧ iter 164 5122803617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569200402 ↔ P 5122803617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56984312. -/
theorem cell7_meet : iter 16 569200402 = iter 16 5122803617 := by
  decide +kernel
/-- Cell 8 at j = 3860: u = 419 + 3860*512 = 1976739, B = 1138601746, arrivals 119/89. -/
theorem cell8_arrivals :
    iter 119 1138601746 = 1 ∧ iter 89 10247415713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138601746 ↔ P 10247415713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 118, value 2. -/
theorem cell8_meet : iter 118 1138601746 = iter 118 10247415713 := by
  decide +kernel
/-- Cell 9 at j = 3860: u = 675 + 3860*1024 = 3953315, B = 2277109522, arrivals 212/212. -/
theorem cell9_arrivals :
    iter 212 2277109522 = 1 ∧ iter 212 20493985697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2277109522 ↔ P 20493985697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 121720259. -/
theorem cell9_meet : iter 28 2277109522 = iter 28 20493985697 := by
  decide +kernel
/-- Cell 10 at j = 3860: u = 163 + 3860*2048 = 7905443, B = 4553535250, arrivals 137/156. -/
theorem cell10_arrivals :
    iter 137 4553535250 = 1 ∧ iter 156 40981817249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4553535250 ↔ P 40981817249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4553535250 ≠ iter k 40981817249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3860: u = 1187 + 3860*4096 = 15811747, B = 9107566354, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 9107566354 = 1 ∧ iter 106 81968097185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9107566354 ↔ P 81968097185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 20284769. -/
theorem cell11_meet : iter 31 9107566354 = iter 31 81968097185 := by
  decide +kernel
/-- Cell 12 at j = 3860: u = 7331 + 3860*8192 = 31628451, B = 18217987858, arrivals 74/107. -/
theorem cell12_arrivals :
    iter 74 18217987858 = 1 ∧ iter 107 163961890721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18217987858 ↔ P 163961890721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18217987858 ≠ iter k 163961890721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3860: u = 3235 + 3860*16384 = 63245475, B = 36429393682, arrivals 108/178. -/
theorem cell13_arrivals :
    iter 108 36429393682 = 1 ∧ iter 178 327864543137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36429393682 ↔ P 327864543137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 36429393682 = iter 177 327864543137 := by
  decide +kernel
/-- Cell 14 at j = 3860: u = 11427 + 3860*32768 = 126495907, B = 72861642514, arrivals 152/141. -/
theorem cell14_arrivals :
    iter 152 72861642514 = 1 ∧ iter 141 655754782625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72861642514 ↔ P 655754782625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72861642514 ≠ iter k 655754782625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3860: u = 27811 + 3860*131072 = 505965731, B = 291436261138, arrivals 127/181. -/
theorem cell16_arrivals :
    iter 127 291436261138 = 1 ∧ iter 181 2622926350241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291436261138 ↔ P 2622926350241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 291436261138 = iter 180 2622926350241 := by
  decide +kernel
/-- Cell 17 at j = 3860: u = 224419 + 3860*262144 = 1012100259, B = 582969749266, arrivals 220/182. -/
theorem cell17_arrivals :
    iter 220 582969749266 = 1 ∧ iter 182 5246727743393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582969749266 ↔ P 5246727743393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 582969749266 = iter 219 5246727743393 := by
  decide +kernel
/-- Cell 18 at j = 3860: u = 93347 + 3860*524288 = 2023845027, B = 1165734735634, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1165734735634 = 1 ∧ iter 175 10491612620705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165734735634 ↔ P 10491612620705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 87, value 30530. -/
theorem cell18_meet : iter 87 1165734735634 = iter 87 10491612620705 := by
  decide +kernel
/-- Cell 28 at j = 3860: u = 409824419 + 3860*452984832 = 1748931275939, B = 1007384414940946, arrivals 272/272. -/
theorem cell28_arrivals :
    iter 272 1007384414940946 = 1 ∧ iter 272 9066459734468513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007384414940946 ↔ P 9066459734468513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 198, value 2826380. -/
theorem cell28_meet : iter 198 1007384414940946 = iter 198 9066459734468513 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3860: [0, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4446802 ≠ iter k 40021217 ∧
    iter k 4553535250 ≠ iter k 40981817249 ∧
    iter k 18217987858 ≠ iter k 163961890721 ∧
    iter k 72861642514 ≠ iter k 655754782625 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3860
