set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3551.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3551, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3551 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3551.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3551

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










/-- Cell 0 at j = 3551: u = 0 + 3551*2 = 7102, B = 4090834, arrivals 187/111. -/
theorem cell0_arrivals :
    iter 187 4090834 = 1 ∧ iter 111 36817505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4090834 ↔ P 36817505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 186, value 2. -/
theorem cell0_meet : iter 186 4090834 = iter 186 36817505 := by
  decide +kernel
/-- Cell 1 at j = 3551: u = 1 + 3551*4 = 14205, B = 8182162, arrivals 77/112. -/
theorem cell1_arrivals :
    iter 77 8182162 = 1 ∧ iter 112 73639457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8182162 ↔ P 73639457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8182162 ≠ iter k 73639457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3551: u = 7 + 3551*8 = 28415, B = 16367122, arrivals 75/132. -/
theorem cell2_arrivals :
    iter 75 16367122 = 1 ∧ iter 132 147304097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16367122 ↔ P 147304097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16367122 ≠ iter k 147304097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3551: u = 11 + 3551*16 = 56827, B = 32732434, arrivals 76/106. -/
theorem cell3_arrivals :
    iter 76 32732434 = 1 ∧ iter 106 294591905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32732434 ↔ P 294591905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 32732434 = iter 105 294591905 := by
  decide +kernel
/-- Cell 4 at j = 3551: u = 19 + 3551*32 = 113651, B = 65463058, arrivals 77/80. -/
theorem cell4_arrivals :
    iter 77 65463058 = 1 ∧ iter 80 589167521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65463058 ↔ P 589167521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65463058 ≠ iter k 589167521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3551: u = 3 + 3551*64 = 227267, B = 130905874, arrivals 200/200. -/
theorem cell5_arrivals :
    iter 200 130905874 = 1 ∧ iter 200 1178152865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130905874 ↔ P 1178152865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 1868087. -/
theorem cell5_meet : iter 41 130905874 = iter 41 1178152865 := by
  decide +kernel
/-- Cell 6 at j = 3551: u = 99 + 3551*128 = 454627, B = 261865234, arrivals 82/155. -/
theorem cell6_arrivals :
    iter 82 261865234 = 1 ∧ iter 155 2356787105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261865234 ↔ P 2356787105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 261865234 ≠ iter k 2356787105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3551: u = 35 + 3551*256 = 909091, B = 523636498, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 523636498 = 1 ∧ iter 83 4712728481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523636498 ↔ P 4712728481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 117951248. -/
theorem cell7_meet : iter 18 523636498 = iter 18 4712728481 := by
  decide +kernel
/-- Cell 8 at j = 3551: u = 419 + 3551*512 = 1818531, B = 1047473938, arrivals 157/133. -/
theorem cell8_arrivals :
    iter 157 1047473938 = 1 ∧ iter 133 9427265441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047473938 ↔ P 9427265441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 1047473938 = iter 156 9427265441 := by
  decide +kernel
/-- Cell 9 at j = 3551: u = 675 + 3551*1024 = 3636899, B = 2094853906, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2094853906 = 1 ∧ iter 120 18853685153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2094853906 ↔ P 18853685153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 16589333. -/
theorem cell9_meet : iter 26 2094853906 = iter 26 18853685153 := by
  decide +kernel
/-- Cell 10 at j = 3551: u = 163 + 3551*2048 = 7272611, B = 4189024018, arrivals 151/140. -/
theorem cell10_arrivals :
    iter 151 4189024018 = 1 ∧ iter 140 37701216161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4189024018 ↔ P 37701216161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4189024018 ≠ iter k 37701216161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3551: u = 1187 + 3551*4096 = 14546083, B = 8378543890, arrivals 114/217. -/
theorem cell11_arrivals :
    iter 114 8378543890 = 1 ∧ iter 217 75406895009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8378543890 ↔ P 75406895009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8378543890 ≠ iter k 75406895009 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3551: u = 7331 + 3551*8192 = 29097123, B = 16759942930, arrivals 115/153. -/
theorem cell12_arrivals :
    iter 115 16759942930 = 1 ∧ iter 153 150839486369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16759942930 ↔ P 150839486369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 16759942930 = iter 152 150839486369 := by
  decide +kernel
/-- Cell 13 at j = 3551: u = 3235 + 3551*16384 = 58182819, B = 33513303826, arrivals 208/170. -/
theorem cell13_arrivals :
    iter 208 33513303826 = 1 ∧ iter 170 301619734433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33513303826 ↔ P 301619734433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 33513303826 = iter 207 301619734433 := by
  decide +kernel
/-- Cell 14 at j = 3551: u = 11427 + 3551*32768 = 116370595, B = 67029462802, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 67029462802 = 1 ∧ iter 155 603265165217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67029462802 ↔ P 603265165217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 92, value 13331. -/
theorem cell14_meet : iter 92 67029462802 = iter 92 603265165217 := by
  decide +kernel
/-- Cell 16 at j = 3551: u = 27811 + 3551*131072 = 465464483, B = 268107542290, arrivals 127/222. -/
theorem cell16_arrivals :
    iter 127 268107542290 = 1 ∧ iter 222 2412967880609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268107542290 ↔ P 2412967880609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 268107542290 ≠ iter k 2412967880609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3551: u = 224419 + 3551*262144 = 931097763, B = 536312311570, arrivals 158/269. -/
theorem cell17_arrivals :
    iter 158 536312311570 = 1 ∧ iter 269 4826810804129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536312311570 ↔ P 4826810804129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 536312311570 ≠ iter k 4826810804129 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3551: u = 93347 + 3551*524288 = 1861840035, B = 1072419860242, arrivals 159/213. -/
theorem cell18_arrivals :
    iter 159 1072419860242 = 1 ∧ iter 213 9651778742177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072419860242 ↔ P 9651778742177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1072419860242 = iter 212 9651778742177 := by
  decide +kernel
/-- Cell 28 at j = 3551: u = 409824419 + 3551*452984832 = 1608958962851, B = 926760362602258, arrivals 229/321. -/
theorem cell28_arrivals :
    iter 229 926760362602258 = 1 ∧ iter 321 8340843263420321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926760362602258 ↔ P 8340843263420321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 320, value 2. -/
theorem cell28_meet : iter 320 926760362602258 = iter 320 8340843263420321 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3551: [1, 2, 4, 6, 10, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8182162 ≠ iter k 73639457 ∧
    iter k 16367122 ≠ iter k 147304097 ∧
    iter k 65463058 ≠ iter k 589167521 ∧
    iter k 261865234 ≠ iter k 2356787105 ∧
    iter k 4189024018 ≠ iter k 37701216161 ∧
    iter k 8378543890 ≠ iter k 75406895009 ∧
    iter k 268107542290 ≠ iter k 2412967880609 ∧
    iter k 536312311570 ≠ iter k 4826810804129 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3551
