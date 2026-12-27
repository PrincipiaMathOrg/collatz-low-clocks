set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3370.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3370, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3370 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3370.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3370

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










/-- Cell 0 at j = 3370: u = 0 + 3370*2 = 6740, B = 3882322, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 3882322 = 1 ∧ iter 95 34940897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3882322 ↔ P 34940897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 1245152. -/
theorem cell0_meet : iter 27 3882322 = iter 27 34940897 := by
  decide +kernel
/-- Cell 1 at j = 3370: u = 1 + 3370*4 = 13481, B = 7765138, arrivals 96/123. -/
theorem cell1_arrivals :
    iter 96 7765138 = 1 ∧ iter 123 69886241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7765138 ↔ P 69886241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7765138 ≠ iter k 69886241 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3370: u = 7 + 3370*8 = 26967, B = 15533074, arrivals 105/151. -/
theorem cell2_arrivals :
    iter 105 15533074 = 1 ∧ iter 151 139797665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15533074 ↔ P 139797665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 15533074 = iter 150 139797665 := by
  decide +kernel
/-- Cell 3 at j = 3370: u = 11 + 3370*16 = 53931, B = 31064338, arrivals 98/106. -/
theorem cell3_arrivals :
    iter 98 31064338 = 1 ∧ iter 106 279579041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31064338 ↔ P 279579041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 31064338 = iter 105 279579041 := by
  decide +kernel
/-- Cell 4 at j = 3370: u = 19 + 3370*32 = 107859, B = 62126866, arrivals 145/121. -/
theorem cell4_arrivals :
    iter 145 62126866 = 1 ∧ iter 121 559141793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62126866 ↔ P 559141793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 62126866 = iter 144 559141793 := by
  decide +kernel
/-- Cell 5 at j = 3370: u = 3 + 3370*64 = 215683, B = 124233490, arrivals 203/138. -/
theorem cell5_arrivals :
    iter 203 124233490 = 1 ∧ iter 138 1118101409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124233490 ↔ P 1118101409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 124233490 ≠ iter k 1118101409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3370: u = 99 + 3370*128 = 431459, B = 248520466, arrivals 74/74. -/
theorem cell6_arrivals :
    iter 74 248520466 = 1 ∧ iter 74 2236684193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248520466 ↔ P 2236684193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 20992592. -/
theorem cell6_meet : iter 21 248520466 = iter 21 2236684193 := by
  decide +kernel
/-- Cell 7 at j = 3370: u = 35 + 3370*256 = 862755, B = 496946962, arrivals 91/64. -/
theorem cell7_arrivals :
    iter 91 496946962 = 1 ∧ iter 64 4472522657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496946962 ↔ P 4472522657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 496946962 ≠ iter k 4472522657 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3370: u = 419 + 3370*512 = 1725859, B = 994094866, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 994094866 = 1 ∧ iter 141 8946853793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 994094866 ↔ P 8946853793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 251914394. -/
theorem cell8_meet : iter 21 994094866 = iter 21 8946853793 := by
  decide +kernel
/-- Cell 9 at j = 3370: u = 675 + 3370*1024 = 3451555, B = 1988095762, arrivals 104/131. -/
theorem cell9_arrivals :
    iter 104 1988095762 = 1 ∧ iter 131 17892861857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1988095762 ↔ P 17892861857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1988095762 ≠ iter k 17892861857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3370: u = 163 + 3370*2048 = 6901923, B = 3975507730, arrivals 151/143. -/
theorem cell10_arrivals :
    iter 151 3975507730 = 1 ∧ iter 143 35779569569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3975507730 ↔ P 35779569569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3975507730 = iter 150 35779569569 := by
  decide +kernel
/-- Cell 11 at j = 3370: u = 1187 + 3370*4096 = 13804707, B = 7951511314, arrivals 125/144. -/
theorem cell11_arrivals :
    iter 125 7951511314 = 1 ∧ iter 144 71563601825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7951511314 ↔ P 71563601825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7951511314 ≠ iter k 71563601825 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3370: u = 7331 + 3370*8192 = 27614371, B = 15905877778, arrivals 145/210. -/
theorem cell12_arrivals :
    iter 145 15905877778 = 1 ∧ iter 210 143152900001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15905877778 ↔ P 143152900001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15905877778 ≠ iter k 143152900001 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3370: u = 3235 + 3370*16384 = 55217315, B = 31805173522, arrivals 108/257. -/
theorem cell13_arrivals :
    iter 108 31805173522 = 1 ∧ iter 257 286246561697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31805173522 ↔ P 286246561697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31805173522 ≠ iter k 286246561697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3370: u = 11427 + 3370*32768 = 110439587, B = 63613202194, arrivals 201/231. -/
theorem cell14_arrivals :
    iter 201 63613202194 = 1 ∧ iter 231 572518819745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63613202194 ↔ P 572518819745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 63613202194 = iter 230 572518819745 := by
  decide +kernel
/-- Cell 16 at j = 3370: u = 27811 + 3370*131072 = 441740451, B = 254442499858, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 254442499858 = 1 ∧ iter 111 2289982498721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254442499858 ↔ P 2289982498721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 93, value 938. -/
theorem cell16_meet : iter 93 254442499858 = iter 93 2289982498721 := by
  decide +kernel
/-- Cell 17 at j = 3370: u = 224419 + 3370*262144 = 883649699, B = 508982226706, arrivals 150/326. -/
theorem cell17_arrivals :
    iter 150 508982226706 = 1 ∧ iter 326 4580840040353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508982226706 ↔ P 4580840040353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 325, value 2. -/
theorem cell17_meet : iter 325 508982226706 = iter 325 4580840040353 := by
  decide +kernel
/-- Cell 18 at j = 3370: u = 93347 + 3370*524288 = 1766943907, B = 1017759690514, arrivals 140/151. -/
theorem cell18_arrivals :
    iter 140 1017759690514 = 1 ∧ iter 151 9159837214625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017759690514 ↔ P 9159837214625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1017759690514 ≠ iter k 9159837214625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3370: u = 409824419 + 3370*452984832 = 1526968708259, B = 879533975957266, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 879533975957266 = 1 ∧ iter 240 7915805783615393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879533975957266 ↔ P 7915805783615393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 183, value 5636. -/
theorem cell28_meet : iter 183 879533975957266 = iter 183 7915805783615393 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3370: [1, 5, 7, 9, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7765138 ≠ iter k 69886241 ∧
    iter k 124233490 ≠ iter k 1118101409 ∧
    iter k 496946962 ≠ iter k 4472522657 ∧
    iter k 1988095762 ≠ iter k 17892861857 ∧
    iter k 7951511314 ≠ iter k 71563601825 ∧
    iter k 15905877778 ≠ iter k 143152900001 ∧
    iter k 31805173522 ≠ iter k 286246561697 ∧
    iter k 1017759690514 ≠ iter k 9159837214625 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3370
