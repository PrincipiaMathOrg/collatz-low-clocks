set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1493.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1493, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1493 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1493.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1493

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










/-- Cell 0 at j = 1493: u = 0 + 1493*2 = 2986, B = 1720018, arrivals 89/89. -/
theorem cell0_arrivals :
    iter 89 1720018 = 1 ∧ iter 89 15480161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1720018 ↔ P 15480161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 6221. -/
theorem cell0_meet : iter 62 1720018 = iter 62 15480161 := by
  decide +kernel
/-- Cell 1 at j = 1493: u = 1 + 1493*4 = 5973, B = 3440530, arrivals 79/79. -/
theorem cell1_arrivals :
    iter 79 3440530 = 1 ∧ iter 79 30964769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3440530 ↔ P 30964769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 116381. -/
theorem cell1_meet : iter 35 3440530 = iter 35 30964769 := by
  decide +kernel
/-- Cell 2 at j = 1493: u = 7 + 1493*8 = 11951, B = 6883858, arrivals 126/164. -/
theorem cell2_arrivals :
    iter 126 6883858 = 1 ∧ iter 164 61954721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6883858 ↔ P 61954721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 163, value 2. -/
theorem cell2_meet : iter 163 6883858 = iter 163 61954721 := by
  decide +kernel
/-- Cell 3 at j = 1493: u = 11 + 1493*16 = 23899, B = 13765906, arrivals 127/81. -/
theorem cell3_arrivals :
    iter 127 13765906 = 1 ∧ iter 81 123893153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13765906 ↔ P 123893153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 13765906 = iter 126 123893153 := by
  decide +kernel
/-- Cell 4 at j = 1493: u = 19 + 1493*32 = 47795, B = 27530002, arrivals 93/93. -/
theorem cell4_arrivals :
    iter 93 27530002 = 1 ∧ iter 93 247770017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27530002 ↔ P 247770017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 62, value 11063. -/
theorem cell4_meet : iter 62 27530002 = iter 62 247770017 := by
  decide +kernel
/-- Cell 5 at j = 1493: u = 3 + 1493*64 = 95555, B = 55039762, arrivals 91/94. -/
theorem cell5_arrivals :
    iter 91 55039762 = 1 ∧ iter 94 495357857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55039762 ↔ P 495357857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55039762 ≠ iter k 495357857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1493: u = 99 + 1493*128 = 191203, B = 110133010, arrivals 130/92. -/
theorem cell6_arrivals :
    iter 130 110133010 = 1 ∧ iter 92 991197089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110133010 ↔ P 991197089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 129, value 2. -/
theorem cell6_meet : iter 129 110133010 = iter 129 991197089 := by
  decide +kernel
/-- Cell 7 at j = 1493: u = 35 + 1493*256 = 382243, B = 220172050, arrivals 96/150. -/
theorem cell7_arrivals :
    iter 96 220172050 = 1 ∧ iter 150 1981548449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220172050 ↔ P 1981548449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 149, value 2. -/
theorem cell7_meet : iter 149 220172050 = iter 149 1981548449 := by
  decide +kernel
/-- Cell 8 at j = 1493: u = 419 + 1493*512 = 764835, B = 440545042, arrivals 94/197. -/
theorem cell8_arrivals :
    iter 94 440545042 = 1 ∧ iter 197 3964905377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440545042 ↔ P 3964905377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 440545042 ≠ iter k 3964905377 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1493: u = 675 + 1493*1024 = 1529507, B = 880996114, arrivals 95/95. -/
theorem cell9_arrivals :
    iter 95 880996114 = 1 ∧ iter 95 7928965025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880996114 ↔ P 7928965025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 18604496. -/
theorem cell9_meet : iter 23 880996114 = iter 23 7928965025 := by
  decide +kernel
/-- Cell 10 at j = 1493: u = 163 + 1493*2048 = 3057827, B = 1761308434, arrivals 153/153. -/
theorem cell10_arrivals :
    iter 153 1761308434 = 1 ∧ iter 153 15851775905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1761308434 ↔ P 15851775905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 50, value 441821. -/
theorem cell10_meet : iter 50 1761308434 = iter 50 15851775905 := by
  decide +kernel
/-- Cell 11 at j = 1493: u = 1187 + 1493*4096 = 6116515, B = 3523112722, arrivals 200/238. -/
theorem cell11_arrivals :
    iter 200 3523112722 = 1 ∧ iter 238 31708014497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3523112722 ↔ P 31708014497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 237, value 2. -/
theorem cell11_meet : iter 237 3523112722 = iter 237 31708014497 := by
  decide +kernel
/-- Cell 12 at j = 1493: u = 7331 + 1493*8192 = 12237987, B = 7049080594, arrivals 101/239. -/
theorem cell12_arrivals :
    iter 101 7049080594 = 1 ∧ iter 239 63441725345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7049080594 ↔ P 63441725345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 238, value 2. -/
theorem cell12_meet : iter 238 7049080594 = iter 238 63441725345 := by
  decide +kernel
/-- Cell 13 at j = 1493: u = 3235 + 1493*16384 = 24464547, B = 14091579154, arrivals 202/91. -/
theorem cell13_arrivals :
    iter 202 14091579154 = 1 ∧ iter 91 126824212385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14091579154 ↔ P 126824212385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14091579154 ≠ iter k 126824212385 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1493: u = 11427 + 1493*32768 = 48934051, B = 28186013458, arrivals 279/279. -/
theorem cell14_arrivals :
    iter 279 28186013458 = 1 ∧ iter 279 253674121121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28186013458 ↔ P 253674121121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 15100553. -/
theorem cell14_meet : iter 60 28186013458 = iter 60 253674121121 := by
  decide +kernel
/-- Cell 16 at j = 1493: u = 27811 + 1493*131072 = 195718307, B = 112733744914, arrivals 70/159. -/
theorem cell16_arrivals :
    iter 70 112733744914 = 1 ∧ iter 159 1014603704225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112733744914 ↔ P 1014603704225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 112733744914 ≠ iter k 1014603704225 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1493: u = 224419 + 1493*262144 = 391605411, B = 225564716818, arrivals 141/103. -/
theorem cell17_arrivals :
    iter 141 225564716818 = 1 ∧ iter 103 2030082451361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225564716818 ↔ P 2030082451361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 140, value 2. -/
theorem cell17_meet : iter 140 225564716818 = iter 140 2030082451361 := by
  decide +kernel
/-- Cell 18 at j = 1493: u = 93347 + 1493*524288 = 782855331, B = 450924670738, arrivals 169/207. -/
theorem cell18_arrivals :
    iter 169 450924670738 = 1 ∧ iter 207 4058322036641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450924670738 ↔ P 4058322036641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 206, value 2. -/
theorem cell18_meet : iter 206 450924670738 = iter 206 4058322036641 := by
  decide +kernel
/-- Cell 28 at j = 1493: u = 409824419 + 1493*452984832 = 676716178595, B = 389788518870802, arrivals 288/315. -/
theorem cell28_arrivals :
    iter 288 389788518870802 = 1 ∧ iter 315 3508096669837217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389788518870802 ↔ P 3508096669837217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 389788518870802 ≠ iter k 3508096669837217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1493: [5, 8, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 55039762 ≠ iter k 495357857 ∧
    iter k 440545042 ≠ iter k 3964905377 ∧
    iter k 14091579154 ≠ iter k 126824212385 ∧
    iter k 112733744914 ≠ iter k 1014603704225 ∧
    iter k 389788518870802 ≠ iter k 3508096669837217 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1493
