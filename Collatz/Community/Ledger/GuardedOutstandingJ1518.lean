set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1518.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1518, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1518 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1518.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1518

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










/-- Cell 0 at j = 1518: u = 0 + 1518*2 = 3036, B = 1748818, arrivals 105/170. -/
theorem cell0_arrivals :
    iter 105 1748818 = 1 ∧ iter 170 15739361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1748818 ↔ P 15739361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1748818 ≠ iter k 15739361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1518: u = 1 + 1518*4 = 6073, B = 3498130, arrivals 79/41. -/
theorem cell1_arrivals :
    iter 79 3498130 = 1 ∧ iter 41 31483169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3498130 ↔ P 31483169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 2. -/
theorem cell1_meet : iter 78 3498130 = iter 78 31483169 := by
  decide +kernel
/-- Cell 2 at j = 1518: u = 7 + 1518*8 = 12151, B = 6999058, arrivals 102/80. -/
theorem cell2_arrivals :
    iter 102 6999058 = 1 ∧ iter 80 62991521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6999058 ↔ P 62991521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 6999058 = iter 101 62991521 := by
  decide +kernel
/-- Cell 3 at j = 1518: u = 11 + 1518*16 = 24299, B = 13996306, arrivals 81/103. -/
theorem cell3_arrivals :
    iter 81 13996306 = 1 ∧ iter 103 125966753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13996306 ↔ P 125966753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 13996306 = iter 102 125966753 := by
  decide +kernel
/-- Cell 4 at j = 1518: u = 19 + 1518*32 = 48595, B = 27990802, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 27990802 = 1 ∧ iter 120 251917217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27990802 ↔ P 251917217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 57, value 13331. -/
theorem cell4_meet : iter 57 27990802 = iter 57 251917217 := by
  decide +kernel
/-- Cell 5 at j = 1518: u = 3 + 1518*64 = 97155, B = 55961362, arrivals 110/83. -/
theorem cell5_arrivals :
    iter 110 55961362 = 1 ∧ iter 83 503652257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55961362 ↔ P 503652257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55961362 ≠ iter k 503652257 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1518: u = 99 + 1518*128 = 194403, B = 111976210, arrivals 168/106. -/
theorem cell6_arrivals :
    iter 168 111976210 = 1 ∧ iter 106 1007785889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111976210 ↔ P 1007785889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 167, value 2. -/
theorem cell6_meet : iter 167 111976210 = iter 167 1007785889 := by
  decide +kernel
/-- Cell 7 at j = 1518: u = 35 + 1518*256 = 388643, B = 223858450, arrivals 107/93. -/
theorem cell7_arrivals :
    iter 107 223858450 = 1 ∧ iter 93 2014726049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223858450 ↔ P 2014726049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 106, value 2. -/
theorem cell7_meet : iter 106 223858450 = iter 106 2014726049 := by
  decide +kernel
/-- Cell 8 at j = 1518: u = 419 + 1518*512 = 777635, B = 447917842, arrivals 86/86. -/
theorem cell8_arrivals :
    iter 86 447917842 = 1 ∧ iter 86 4031260577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447917842 ↔ P 4031260577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 50447657. -/
theorem cell8_meet : iter 19 447917842 = iter 19 4031260577 := by
  decide +kernel
/-- Cell 9 at j = 1518: u = 675 + 1518*1024 = 1555107, B = 895741714, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 895741714 = 1 ∧ iter 109 8061675425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895741714 ↔ P 8061675425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 82, value 20270. -/
theorem cell9_meet : iter 82 895741714 = iter 82 8061675425 := by
  decide +kernel
/-- Cell 10 at j = 1518: u = 163 + 1518*2048 = 3109027, B = 1790799634, arrivals 96/180. -/
theorem cell10_arrivals :
    iter 96 1790799634 = 1 ∧ iter 180 16117196705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1790799634 ↔ P 16117196705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 1790799634 = iter 179 16117196705 := by
  decide +kernel
/-- Cell 11 at j = 1518: u = 1187 + 1518*4096 = 6218915, B = 3582095122, arrivals 116/89. -/
theorem cell11_arrivals :
    iter 116 3582095122 = 1 ∧ iter 89 32238856097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3582095122 ↔ P 32238856097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3582095122 ≠ iter k 32238856097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1518: u = 7331 + 1518*8192 = 12442787, B = 7167045394, arrivals 112/239. -/
theorem cell12_arrivals :
    iter 112 7167045394 = 1 ∧ iter 239 64503408545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7167045394 ↔ P 64503408545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7167045394 ≠ iter k 64503408545 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1518: u = 3235 + 1518*16384 = 24874147, B = 14327508754, arrivals 113/113. -/
theorem cell13_arrivals :
    iter 113 14327508754 = 1 ∧ iter 113 128947578785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14327508754 ↔ P 128947578785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 22717784. -/
theorem cell13_meet : iter 41 14327508754 = iter 41 128947578785 := by
  decide +kernel
/-- Cell 14 at j = 1518: u = 11427 + 1518*32768 = 49753251, B = 28657872658, arrivals 92/92. -/
theorem cell14_arrivals :
    iter 92 28657872658 = 1 ∧ iter 92 257920853921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28657872658 ↔ P 257920853921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 70, value 1667. -/
theorem cell14_meet : iter 70 28657872658 = iter 70 257920853921 := by
  decide +kernel
/-- Cell 16 at j = 1518: u = 27811 + 1518*131072 = 198995107, B = 114621181714, arrivals 262/132. -/
theorem cell16_arrivals :
    iter 262 114621181714 = 1 ∧ iter 132 1031590635425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114621181714 ↔ P 1031590635425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 261, value 2. -/
theorem cell16_meet : iter 261 114621181714 = iter 261 1031590635425 := by
  decide +kernel
/-- Cell 17 at j = 1518: u = 224419 + 1518*262144 = 398159011, B = 229339590418, arrivals 117/206. -/
theorem cell17_arrivals :
    iter 117 229339590418 = 1 ∧ iter 206 2064056313761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229339590418 ↔ P 2064056313761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 229339590418 ≠ iter k 2064056313761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1518: u = 93347 + 1518*524288 = 795962531, B = 458474417938, arrivals 245/96. -/
theorem cell18_arrivals :
    iter 245 458474417938 = 1 ∧ iter 96 4126269761441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458474417938 ↔ P 4126269761441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 458474417938 ≠ iter k 4126269761441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1518: u = 409824419 + 1518*452984832 = 688040799395, B = 396311500451602, arrivals 250/250. -/
theorem cell28_arrivals :
    iter 250 396311500451602 = 1 ∧ iter 250 3566803504064417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396311500451602 ↔ P 3566803504064417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 2211691754. -/
theorem cell28_meet : iter 65 396311500451602 = iter 65 3566803504064417 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1518: [0, 5, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1748818 ≠ iter k 15739361 ∧
    iter k 55961362 ≠ iter k 503652257 ∧
    iter k 3582095122 ≠ iter k 32238856097 ∧
    iter k 7167045394 ≠ iter k 64503408545 ∧
    iter k 229339590418 ≠ iter k 2064056313761 ∧
    iter k 458474417938 ≠ iter k 4126269761441 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1518
