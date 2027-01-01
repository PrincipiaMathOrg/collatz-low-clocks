set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4186.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4186, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4186 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4186.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4186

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










/-- Cell 0 at j = 4186: u = 0 + 4186*2 = 8372, B = 4822354, arrivals 127/127. -/
theorem cell0_arrivals :
    iter 127 4822354 = 1 ∧ iter 127 43401185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4822354 ↔ P 43401185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 50, value 32663. -/
theorem cell0_meet : iter 50 4822354 = iter 50 43401185 := by
  decide +kernel
/-- Cell 1 at j = 4186: u = 1 + 4186*4 = 16745, B = 9645202, arrivals 128/98. -/
theorem cell1_arrivals :
    iter 128 9645202 = 1 ∧ iter 98 86806817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9645202 ↔ P 86806817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9645202 = iter 127 86806817 := by
  decide +kernel
/-- Cell 2 at j = 4186: u = 7 + 4186*8 = 33495, B = 19293202, arrivals 53/137. -/
theorem cell2_arrivals :
    iter 53 19293202 = 1 ∧ iter 137 173638817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19293202 ↔ P 173638817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 19293202 = iter 136 173638817 := by
  decide +kernel
/-- Cell 3 at j = 4186: u = 11 + 4186*16 = 66987, B = 38584594, arrivals 84/84. -/
theorem cell3_arrivals :
    iter 84 38584594 = 1 ∧ iter 84 347261345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38584594 ↔ P 347261345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 7333316. -/
theorem cell3_meet : iter 23 38584594 = iter 23 347261345 := by
  decide +kernel
/-- Cell 4 at j = 4186: u = 19 + 4186*32 = 133971, B = 77167378, arrivals 139/177. -/
theorem cell4_arrivals :
    iter 139 77167378 = 1 ∧ iter 177 694506401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77167378 ↔ P 694506401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 77167378 = iter 176 694506401 := by
  decide +kernel
/-- Cell 5 at j = 4186: u = 3 + 4186*64 = 267907, B = 154314514, arrivals 132/178. -/
theorem cell5_arrivals :
    iter 132 154314514 = 1 ∧ iter 178 1388830625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154314514 ↔ P 1388830625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 154314514 = iter 177 1388830625 := by
  decide +kernel
/-- Cell 6 at j = 4186: u = 99 + 4186*128 = 535907, B = 308682514, arrivals 141/152. -/
theorem cell6_arrivals :
    iter 141 308682514 = 1 ∧ iter 152 2778142625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308682514 ↔ P 2778142625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 308682514 ≠ iter k 2778142625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4186: u = 35 + 4186*256 = 1071651, B = 617271058, arrivals 156/104. -/
theorem cell7_arrivals :
    iter 156 617271058 = 1 ∧ iter 104 5555439521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617271058 ↔ P 5555439521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 155, value 2. -/
theorem cell7_meet : iter 155 617271058 = iter 155 5555439521 := by
  decide +kernel
/-- Cell 8 at j = 4186: u = 419 + 4186*512 = 2143651, B = 1234743058, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 1234743058 = 1 ∧ iter 105 11112687521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234743058 ↔ P 11112687521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 704018810. -/
theorem cell8_meet : iter 23 1234743058 = iter 23 11112687521 := by
  decide +kernel
/-- Cell 9 at j = 4186: u = 675 + 4186*1024 = 4287139, B = 2469392146, arrivals 266/106. -/
theorem cell9_arrivals :
    iter 266 2469392146 = 1 ∧ iter 106 22224529313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2469392146 ↔ P 22224529313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 265, value 2. -/
theorem cell9_meet : iter 265 2469392146 = iter 265 22224529313 := by
  decide +kernel
/-- Cell 10 at j = 4186: u = 163 + 4186*2048 = 8573091, B = 4938100498, arrivals 183/267. -/
theorem cell10_arrivals :
    iter 183 4938100498 = 1 ∧ iter 267 44442904481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4938100498 ↔ P 44442904481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 266, value 2. -/
theorem cell10_meet : iter 266 4938100498 = iter 266 44442904481 := by
  decide +kernel
/-- Cell 11 at j = 4186: u = 1187 + 4186*4096 = 17147043, B = 9876696850, arrivals 108/268. -/
theorem cell11_arrivals :
    iter 108 9876696850 = 1 ∧ iter 268 88890271649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9876696850 ↔ P 88890271649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 267, value 2. -/
theorem cell11_meet : iter 267 9876696850 = iter 267 88890271649 := by
  decide +kernel
/-- Cell 12 at j = 4186: u = 7331 + 4186*8192 = 34299043, B = 19756248850, arrivals 109/109. -/
theorem cell12_arrivals :
    iter 109 19756248850 = 1 ∧ iter 109 177806239649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19756248850 ↔ P 177806239649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 48, value 734195. -/
theorem cell12_meet : iter 48 19756248850 = iter 48 177806239649 := by
  decide +kernel
/-- Cell 13 at j = 4186: u = 3235 + 4186*16384 = 68586659, B = 39505915666, arrivals 148/175. -/
theorem cell13_arrivals :
    iter 148 39505915666 = 1 ∧ iter 175 355553240993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39505915666 ↔ P 355553240993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39505915666 ≠ iter k 355553240993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4186: u = 11427 + 4186*32768 = 137178275, B = 79014686482, arrivals 160/149. -/
theorem cell14_arrivals :
    iter 160 79014686482 = 1 ∧ iter 149 711132178337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79014686482 ↔ P 711132178337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 79014686482 ≠ iter k 711132178337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4186: u = 27811 + 4186*131072 = 548695203, B = 316048437010, arrivals 143/178. -/
theorem cell16_arrivals :
    iter 143 316048437010 = 1 ∧ iter 178 2844435933089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316048437010 ↔ P 2844435933089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 316048437010 ≠ iter k 2844435933089 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4186: u = 224419 + 4186*262144 = 1097559203, B = 632194101010, arrivals 114/263. -/
theorem cell17_arrivals :
    iter 114 632194101010 = 1 ∧ iter 263 5689746909089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632194101010 ↔ P 5689746909089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 632194101010 ≠ iter k 5689746909089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4186: u = 93347 + 4186*524288 = 2194762915, B = 1264183439122, arrivals 180/180. -/
theorem cell18_arrivals :
    iter 180 1264183439122 = 1 ∧ iter 180 11377650952097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1264183439122 ↔ P 11377650952097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 1651655. -/
theorem cell18_meet : iter 56 1264183439122 = iter 56 11377650952097 := by
  decide +kernel
/-- Cell 28 at j = 4186: u = 409824419 + 4186*452984832 = 1896604331171, B = 1092444094754578, arrivals 185/242. -/
theorem cell28_arrivals :
    iter 185 1092444094754578 = 1 ∧ iter 242 9831996852791201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092444094754578 ↔ P 9831996852791201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1092444094754578 ≠ iter k 9831996852791201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 4186: [6, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 308682514 ≠ iter k 2778142625 ∧
    iter k 39505915666 ≠ iter k 355553240993 ∧
    iter k 79014686482 ≠ iter k 711132178337 ∧
    iter k 316048437010 ≠ iter k 2844435933089 ∧
    iter k 632194101010 ≠ iter k 5689746909089 ∧
    iter k 1092444094754578 ≠ iter k 9831996852791201 :=
  ⟨cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4186
