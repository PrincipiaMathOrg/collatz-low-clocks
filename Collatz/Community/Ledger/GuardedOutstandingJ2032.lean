set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2032.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2032, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2032 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2032.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2032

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










/-- Cell 0 at j = 2032: u = 0 + 2032*2 = 4064, B = 2340946, arrivals 134/191. -/
theorem cell0_arrivals :
    iter 134 2340946 = 1 ∧ iter 191 21068513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2340946 ↔ P 21068513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2340946 ≠ iter k 21068513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2032: u = 1 + 2032*4 = 8129, B = 4682386, arrivals 70/119. -/
theorem cell1_arrivals :
    iter 70 4682386 = 1 ∧ iter 119 42141473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4682386 ↔ P 42141473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4682386 ≠ iter k 42141473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2032: u = 7 + 2032*8 = 16263, B = 9367570, arrivals 155/239. -/
theorem cell2_arrivals :
    iter 155 9367570 = 1 ∧ iter 239 84308129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9367570 ↔ P 84308129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 238, value 2. -/
theorem cell2_meet : iter 238 9367570 = iter 238 84308129 := by
  decide +kernel
/-- Cell 3 at j = 2032: u = 11 + 2032*16 = 32523, B = 18733330, arrivals 129/194. -/
theorem cell3_arrivals :
    iter 129 18733330 = 1 ∧ iter 194 168599969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18733330 ↔ P 168599969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18733330 ≠ iter k 168599969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2032: u = 19 + 2032*32 = 65043, B = 37464850, arrivals 106/106. -/
theorem cell4_arrivals :
    iter 106 37464850 = 1 ∧ iter 106 337183649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37464850 ↔ P 337183649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 601472. -/
theorem cell4_meet : iter 44 37464850 = iter 44 337183649 := by
  decide +kernel
/-- Cell 5 at j = 2032: u = 3 + 2032*64 = 130051, B = 74909458, arrivals 93/93. -/
theorem cell5_arrivals :
    iter 93 74909458 = 1 ∧ iter 93 674185121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74909458 ↔ P 674185121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 6327623. -/
theorem cell5_meet : iter 21 74909458 = iter 21 674185121 := by
  decide +kernel
/-- Cell 6 at j = 2032: u = 99 + 2032*128 = 260195, B = 149872402, arrivals 162/162. -/
theorem cell6_arrivals :
    iter 162 149872402 = 1 ∧ iter 162 1348851617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149872402 ↔ P 1348851617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 3045215. -/
theorem cell6_meet : iter 50 149872402 = iter 50 1348851617 := by
  decide +kernel
/-- Cell 7 at j = 2032: u = 35 + 2032*256 = 520227, B = 299650834, arrivals 198/198. -/
theorem cell7_arrivals :
    iter 198 299650834 = 1 ∧ iter 198 2696857505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299650834 ↔ P 2696857505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29998919. -/
theorem cell7_meet : iter 16 299650834 = iter 16 2696857505 := by
  decide +kernel
/-- Cell 8 at j = 2032: u = 419 + 2032*512 = 1040803, B = 599502610, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 599502610 = 1 ∧ iter 142 5395523489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599502610 ↔ P 5395523489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 45013466. -/
theorem cell8_meet : iter 18 599502610 = iter 18 5395523489 := by
  decide +kernel
/-- Cell 9 at j = 2032: u = 675 + 2032*1024 = 2081443, B = 1198911250, arrivals 127/111. -/
theorem cell9_arrivals :
    iter 127 1198911250 = 1 ∧ iter 111 10790201249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1198911250 ↔ P 10790201249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 126, value 2. -/
theorem cell9_meet : iter 126 1198911250 = iter 126 10790201249 := by
  decide +kernel
/-- Cell 10 at j = 2032: u = 163 + 2032*2048 = 4161699, B = 2397138706, arrivals 144/112. -/
theorem cell10_arrivals :
    iter 144 2397138706 = 1 ∧ iter 112 21574248353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2397138706 ↔ P 21574248353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2397138706 = iter 143 21574248353 := by
  decide +kernel
/-- Cell 11 at j = 2032: u = 1187 + 2032*4096 = 8324259, B = 4794773266, arrivals 113/183. -/
theorem cell11_arrivals :
    iter 113 4794773266 = 1 ∧ iter 183 43152959393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4794773266 ↔ P 43152959393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 4794773266 = iter 182 43152959393 := by
  decide +kernel
/-- Cell 12 at j = 2032: u = 7331 + 2032*8192 = 16653475, B = 9592401682, arrivals 130/146. -/
theorem cell12_arrivals :
    iter 130 9592401682 = 1 ∧ iter 146 86331615137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9592401682 ↔ P 86331615137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 9592401682 = iter 145 86331615137 := by
  decide +kernel
/-- Cell 13 at j = 2032: u = 3235 + 2032*16384 = 33295523, B = 19178221330, arrivals 231/166. -/
theorem cell13_arrivals :
    iter 231 19178221330 = 1 ∧ iter 166 172603991969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19178221330 ↔ P 172603991969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19178221330 ≠ iter k 172603991969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2032: u = 11427 + 2032*32768 = 66596003, B = 38359297810, arrivals 243/200. -/
theorem cell14_arrivals :
    iter 243 38359297810 = 1 ∧ iter 200 345233680289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38359297810 ↔ P 345233680289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38359297810 ≠ iter k 345233680289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2032: u = 27811 + 2032*131072 = 266366115, B = 153426882322, arrivals 169/272. -/
theorem cell16_arrivals :
    iter 169 153426882322 = 1 ∧ iter 272 1380841940897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153426882322 ↔ P 1380841940897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 153426882322 ≠ iter k 1380841940897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2032: u = 224419 + 2032*262144 = 532901027, B = 306950991634, arrivals 208/151. -/
theorem cell17_arrivals :
    iter 208 306950991634 = 1 ∧ iter 151 2762558924705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306950991634 ↔ P 2762558924705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 306950991634 ≠ iter k 2762558924705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2032: u = 93347 + 2032*524288 = 1065446563, B = 613697220370, arrivals 106/220. -/
theorem cell18_arrivals :
    iter 106 613697220370 = 1 ∧ iter 220 5523274983329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613697220370 ↔ P 5523274983329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 219, value 2. -/
theorem cell18_meet : iter 219 613697220370 = iter 219 5523274983329 := by
  decide +kernel
/-- Cell 28 at j = 2032: u = 409824419 + 2032*452984832 = 920875003043, B = 530424001752850, arrivals 298/298. -/
theorem cell28_arrivals :
    iter 298 530424001752850 = 1 ∧ iter 298 4773816015775649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530424001752850 ↔ P 4773816015775649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 421947839. -/
theorem cell28_meet : iter 90 530424001752850 = iter 90 4773816015775649 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2032: [0, 1, 3, 13, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2340946 ≠ iter k 21068513 ∧
    iter k 4682386 ≠ iter k 42141473 ∧
    iter k 18733330 ≠ iter k 168599969 ∧
    iter k 19178221330 ≠ iter k 172603991969 ∧
    iter k 38359297810 ≠ iter k 345233680289 ∧
    iter k 153426882322 ≠ iter k 1380841940897 ∧
    iter k 306950991634 ≠ iter k 2762558924705 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2032
