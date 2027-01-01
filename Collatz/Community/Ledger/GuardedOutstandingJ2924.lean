set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2924.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2924, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2924 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2924.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2924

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










/-- Cell 0 at j = 2924: u = 0 + 2924*2 = 5848, B = 3368530, arrivals 90/163. -/
theorem cell0_arrivals :
    iter 90 3368530 = 1 ∧ iter 163 30316769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3368530 ↔ P 30316769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3368530 ≠ iter k 30316769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2924: u = 1 + 2924*4 = 11697, B = 6737554, arrivals 107/99. -/
theorem cell1_arrivals :
    iter 107 6737554 = 1 ∧ iter 99 60637985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6737554 ↔ P 60637985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 6737554 = iter 106 60637985 := by
  decide +kernel
/-- Cell 2 at j = 2924: u = 7 + 2924*8 = 23399, B = 13477906, arrivals 127/108. -/
theorem cell2_arrivals :
    iter 127 13477906 = 1 ∧ iter 108 121301153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13477906 ↔ P 121301153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13477906 ≠ iter k 121301153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2924: u = 11 + 2924*16 = 46795, B = 26954002, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 26954002 = 1 ∧ iter 109 242586017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26954002 ↔ P 242586017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 86, value 344. -/
theorem cell3_meet : iter 86 26954002 = iter 86 242586017 := by
  decide +kernel
/-- Cell 4 at j = 2924: u = 19 + 2924*32 = 93587, B = 53906194, arrivals 148/140. -/
theorem cell4_arrivals :
    iter 148 53906194 = 1 ∧ iter 140 485155745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53906194 ↔ P 485155745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 53906194 = iter 147 485155745 := by
  decide +kernel
/-- Cell 5 at j = 2924: u = 3 + 2924*64 = 187139, B = 107792146, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 107792146 = 1 ∧ iter 141 970129313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107792146 ↔ P 970129313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 21365. -/
theorem cell5_meet : iter 44 107792146 = iter 44 970129313 := by
  decide +kernel
/-- Cell 6 at j = 2924: u = 99 + 2924*128 = 374371, B = 215637778, arrivals 180/161. -/
theorem cell6_arrivals :
    iter 180 215637778 = 1 ∧ iter 161 1940740001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215637778 ↔ P 1940740001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 215637778 ≠ iter k 1940740001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2924: u = 35 + 2924*256 = 748579, B = 431181586, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 431181586 = 1 ∧ iter 97 3880634273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431181586 ↔ P 3880634273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43166846. -/
theorem cell7_meet : iter 16 431181586 = iter 16 3880634273 := by
  decide +kernel
/-- Cell 8 at j = 2924: u = 419 + 2924*512 = 1497507, B = 862564114, arrivals 98/163. -/
theorem cell8_arrivals :
    iter 98 862564114 = 1 ∧ iter 163 7763077025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862564114 ↔ P 7763077025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 862564114 ≠ iter k 7763077025 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2924: u = 675 + 2924*1024 = 2994851, B = 1725034258, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1725034258 = 1 ∧ iter 115 15525308321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1725034258 ↔ P 15525308321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 51867965. -/
theorem cell9_meet : iter 32 1725034258 = iter 32 15525308321 := by
  decide +kernel
/-- Cell 10 at j = 2924: u = 163 + 2924*2048 = 5988515, B = 3449384722, arrivals 100/154. -/
theorem cell10_arrivals :
    iter 100 3449384722 = 1 ∧ iter 154 31044462497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3449384722 ↔ P 31044462497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 3449384722 = iter 153 31044462497 := by
  decide +kernel
/-- Cell 11 at j = 2924: u = 1187 + 2924*4096 = 11977891, B = 6899265298, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 6899265298 = 1 ∧ iter 109 62093387681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6899265298 ↔ P 62093387681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 1538372. -/
theorem cell11_meet : iter 47 6899265298 = iter 47 62093387681 := by
  decide +kernel
/-- Cell 12 at j = 2924: u = 7331 + 2924*8192 = 23960739, B = 13801385746, arrivals 118/194. -/
theorem cell12_arrivals :
    iter 118 13801385746 = 1 ∧ iter 194 124212471713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13801385746 ↔ P 124212471713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13801385746 = iter 193 124212471713 := by
  decide +kernel
/-- Cell 13 at j = 2924: u = 3235 + 2924*16384 = 47910051, B = 27596189458, arrivals 111/176. -/
theorem cell13_arrivals :
    iter 111 27596189458 = 1 ∧ iter 176 248365705121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27596189458 ↔ P 248365705121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27596189458 ≠ iter k 248365705121 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2924: u = 11427 + 2924*32768 = 95825059, B = 55195234066, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 55195234066 = 1 ∧ iter 158 496757106593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55195234066 ↔ P 496757106593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 63, value 1232111. -/
theorem cell14_meet : iter 63 55195234066 = iter 63 496757106593 := by
  decide +kernel
/-- Cell 16 at j = 2924: u = 27811 + 2924*131072 = 383282339, B = 220770627346, arrivals 263/263. -/
theorem cell16_arrivals :
    iter 263 220770627346 = 1 ∧ iter 263 1986935646113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220770627346 ↔ P 1986935646113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 553173689. -/
theorem cell16_meet : iter 34 220770627346 = iter 34 1986935646113 := by
  decide +kernel
/-- Cell 17 at j = 2924: u = 224419 + 2924*262144 = 766733475, B = 441638481682, arrivals 107/199. -/
theorem cell17_arrivals :
    iter 107 441638481682 = 1 ∧ iter 199 3974746335137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441638481682 ↔ P 3974746335137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 441638481682 = iter 198 3974746335137 := by
  decide +kernel
/-- Cell 18 at j = 2924: u = 93347 + 2924*524288 = 1533111459, B = 883072200466, arrivals 192/265. -/
theorem cell18_arrivals :
    iter 192 883072200466 = 1 ∧ iter 265 7947649804193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883072200466 ↔ P 7947649804193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 883072200466 ≠ iter k 7947649804193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2924: u = 409824419 + 2924*452984832 = 1324937473187, B = 763163984555794, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 763163984555794 = 1 ∧ iter 235 6868475861002145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 763163984555794 ↔ P 6868475861002145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 146, value 5203946. -/
theorem cell28_meet : iter 146 763163984555794 = iter 146 6868475861002145 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2924: [0, 2, 6, 8, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3368530 ≠ iter k 30316769 ∧
    iter k 13477906 ≠ iter k 121301153 ∧
    iter k 215637778 ≠ iter k 1940740001 ∧
    iter k 862564114 ≠ iter k 7763077025 ∧
    iter k 27596189458 ≠ iter k 248365705121 ∧
    iter k 883072200466 ≠ iter k 7947649804193 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2924
