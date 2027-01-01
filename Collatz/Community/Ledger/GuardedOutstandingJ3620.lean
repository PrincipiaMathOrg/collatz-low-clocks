set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3620.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3620, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3620 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3620.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3620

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










/-- Cell 0 at j = 3620: u = 0 + 3620*2 = 7240, B = 4170322, arrivals 76/233. -/
theorem cell0_arrivals :
    iter 76 4170322 = 1 ∧ iter 233 37532897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4170322 ↔ P 37532897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4170322 ≠ iter k 37532897 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3620: u = 1 + 3620*4 = 14481, B = 8341138, arrivals 39/207. -/
theorem cell1_arrivals :
    iter 39 8341138 = 1 ∧ iter 207 75070241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8341138 ↔ P 75070241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 206, value 2. -/
theorem cell1_meet : iter 206 8341138 = iter 206 75070241 := by
  decide +kernel
/-- Cell 2 at j = 3620: u = 7 + 3620*8 = 28967, B = 16685074, arrivals 78/140. -/
theorem cell2_arrivals :
    iter 78 16685074 = 1 ∧ iter 140 150165665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16685074 ↔ P 150165665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 16685074 = iter 139 150165665 := by
  decide +kernel
/-- Cell 3 at j = 3620: u = 11 + 3620*16 = 57931, B = 33368338, arrivals 122/109. -/
theorem cell3_arrivals :
    iter 122 33368338 = 1 ∧ iter 109 300315041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33368338 ↔ P 300315041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33368338 ≠ iter k 300315041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3620: u = 19 + 3620*32 = 115859, B = 66734866, arrivals 110/123. -/
theorem cell4_arrivals :
    iter 110 66734866 = 1 ∧ iter 123 600613793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66734866 ↔ P 600613793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66734866 ≠ iter k 600613793 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3620: u = 3 + 3620*64 = 231683, B = 133449490, arrivals 111/97. -/
theorem cell5_arrivals :
    iter 111 133449490 = 1 ∧ iter 97 1201045409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133449490 ↔ P 1201045409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 2. -/
theorem cell5_meet : iter 110 133449490 = iter 110 1201045409 := by
  decide +kernel
/-- Cell 6 at j = 3620: u = 99 + 3620*128 = 463459, B = 266952466, arrivals 82/82. -/
theorem cell6_arrivals :
    iter 82 266952466 = 1 ∧ iter 82 2402572193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266952466 ↔ P 2402572193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 22322. -/
theorem cell6_meet : iter 50 266952466 = iter 50 2402572193 := by
  decide +kernel
/-- Cell 7 at j = 3620: u = 35 + 3620*256 = 926755, B = 533810962, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 533810962 = 1 ∧ iter 99 4804298657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533810962 ↔ P 4804298657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53441372. -/
theorem cell7_meet : iter 16 533810962 = iter 16 4804298657 := by
  decide +kernel
/-- Cell 8 at j = 3620: u = 419 + 3620*512 = 1853859, B = 1067822866, arrivals 130/146. -/
theorem cell8_arrivals :
    iter 130 1067822866 = 1 ∧ iter 146 9610405793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067822866 ↔ P 9610405793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1067822866 = iter 145 9610405793 := by
  decide +kernel
/-- Cell 9 at j = 3620: u = 675 + 3620*1024 = 3707555, B = 2135551762, arrivals 115/147. -/
theorem cell9_arrivals :
    iter 115 2135551762 = 1 ∧ iter 147 19219965857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2135551762 ↔ P 19219965857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 2135551762 = iter 146 19219965857 := by
  decide +kernel
/-- Cell 10 at j = 3620: u = 163 + 3620*2048 = 7413923, B = 4270419730, arrivals 132/116. -/
theorem cell10_arrivals :
    iter 132 4270419730 = 1 ∧ iter 116 38433777569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4270419730 ↔ P 38433777569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 4270419730 = iter 131 38433777569 := by
  decide +kernel
/-- Cell 11 at j = 3620: u = 1187 + 3620*4096 = 14828707, B = 8541335314, arrivals 225/225. -/
theorem cell11_arrivals :
    iter 225 8541335314 = 1 ∧ iter 225 76872017825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8541335314 ↔ P 76872017825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 135279173. -/
theorem cell11_meet : iter 25 8541335314 = iter 25 76872017825 := by
  decide +kernel
/-- Cell 12 at j = 3620: u = 7331 + 3620*8192 = 29662371, B = 17085525778, arrivals 134/218. -/
theorem cell12_arrivals :
    iter 134 17085525778 = 1 ∧ iter 218 153769732001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17085525778 ↔ P 153769732001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 17085525778 = iter 217 153769732001 := by
  decide +kernel
/-- Cell 13 at j = 3620: u = 3235 + 3620*16384 = 59313315, B = 34164469522, arrivals 246/135. -/
theorem cell13_arrivals :
    iter 246 34164469522 = 1 ∧ iter 135 307480225697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34164469522 ↔ P 307480225697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34164469522 ≠ iter k 307480225697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3620: u = 11427 + 3620*32768 = 118631587, B = 68331794194, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 68331794194 = 1 ∧ iter 144 614986147745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68331794194 ↔ P 614986147745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 1640. -/
theorem cell14_meet : iter 122 68331794194 = iter 122 614986147745 := by
  decide +kernel
/-- Cell 16 at j = 3620: u = 27811 + 3620*131072 = 474508451, B = 273316867858, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 273316867858 = 1 ∧ iter 138 2459851810721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273316867858 ↔ P 2459851810721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 57848294. -/
theorem cell16_meet : iter 55 273316867858 = iter 55 2459851810721 := by
  decide +kernel
/-- Cell 17 at j = 3620: u = 224419 + 3620*262144 = 949185699, B = 546730962706, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 546730962706 = 1 ∧ iter 155 4920578664353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546730962706 ↔ P 4920578664353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 131, value 692. -/
theorem cell17_meet : iter 131 546730962706 = iter 131 4920578664353 := by
  decide +kernel
/-- Cell 18 at j = 3620: u = 93347 + 3620*524288 = 1898015907, B = 1093257162514, arrivals 148/140. -/
theorem cell18_arrivals :
    iter 148 1093257162514 = 1 ∧ iter 140 9839314462625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093257162514 ↔ P 9839314462625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 2. -/
theorem cell18_meet : iter 147 1093257162514 = iter 147 9839314462625 := by
  decide +kernel
/-- Cell 28 at j = 3620: u = 409824419 + 3620*452984832 = 1640214916259, B = 944763791765266, arrivals 321/321. -/
theorem cell28_arrivals :
    iter 321 944763791765266 = 1 ∧ iter 321 8502874125887393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944763791765266 ↔ P 8502874125887393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 125, value 941564. -/
theorem cell28_meet : iter 125 944763791765266 = iter 125 8502874125887393 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3620: [0, 3, 4, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4170322 ≠ iter k 37532897 ∧
    iter k 33368338 ≠ iter k 300315041 ∧
    iter k 66734866 ≠ iter k 600613793 ∧
    iter k 34164469522 ≠ iter k 307480225697 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3620
