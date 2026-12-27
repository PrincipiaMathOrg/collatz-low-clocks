set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2083.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2083, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2083 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2083.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2083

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










/-- Cell 0 at j = 2083: u = 0 + 2083*2 = 4166, B = 2399698, arrivals 126/153. -/
theorem cell0_arrivals :
    iter 126 2399698 = 1 ∧ iter 153 21597281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2399698 ↔ P 21597281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2399698 ≠ iter k 21597281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2083: u = 1 + 2083*4 = 8333, B = 4799890, arrivals 89/127. -/
theorem cell1_arrivals :
    iter 89 4799890 = 1 ∧ iter 127 43199009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4799890 ↔ P 43199009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 4799890 = iter 126 43199009 := by
  decide +kernel
/-- Cell 2 at j = 2083: u = 7 + 2083*8 = 16671, B = 9602578, arrivals 101/101. -/
theorem cell2_arrivals :
    iter 101 9602578 = 1 ∧ iter 101 86423201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9602578 ↔ P 86423201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 86717. -/
theorem cell2_meet : iter 48 9602578 = iter 48 86423201 := by
  decide +kernel
/-- Cell 3 at j = 2083: u = 11 + 2083*16 = 33339, B = 19203346, arrivals 118/137. -/
theorem cell3_arrivals :
    iter 118 19203346 = 1 ∧ iter 137 172830113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19203346 ↔ P 172830113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19203346 ≠ iter k 172830113 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2083: u = 19 + 2083*32 = 66675, B = 38404882, arrivals 138/203. -/
theorem cell4_arrivals :
    iter 138 38404882 = 1 ∧ iter 203 345643937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38404882 ↔ P 345643937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38404882 ≠ iter k 345643937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2083: u = 3 + 2083*64 = 133315, B = 76789522, arrivals 131/142. -/
theorem cell5_arrivals :
    iter 131 76789522 = 1 ∧ iter 142 691105697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76789522 ↔ P 691105697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76789522 ≠ iter k 691105697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2083: u = 99 + 2083*128 = 266723, B = 153632530, arrivals 140/86. -/
theorem cell6_arrivals :
    iter 140 153632530 = 1 ∧ iter 86 1382692769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153632530 ↔ P 1382692769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 153632530 = iter 139 1382692769 := by
  decide +kernel
/-- Cell 7 at j = 2083: u = 35 + 2083*256 = 533283, B = 307171090, arrivals 141/133. -/
theorem cell7_arrivals :
    iter 141 307171090 = 1 ∧ iter 133 2764539809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307171090 ↔ P 2764539809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 140, value 2. -/
theorem cell7_meet : iter 140 307171090 = iter 140 2764539809 := by
  decide +kernel
/-- Cell 8 at j = 2083: u = 419 + 2083*512 = 1066915, B = 614543122, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 614543122 = 1 ∧ iter 142 5530888097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614543122 ↔ P 5530888097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 92, value 9902. -/
theorem cell8_meet : iter 92 614543122 = iter 92 5530888097 := by
  decide +kernel
/-- Cell 9 at j = 2083: u = 675 + 2083*1024 = 2133667, B = 1228992274, arrivals 124/157. -/
theorem cell9_arrivals :
    iter 124 1228992274 = 1 ∧ iter 157 11060930465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228992274 ↔ P 11060930465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1228992274 ≠ iter k 11060930465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2083: u = 163 + 2083*2048 = 4266147, B = 2457300754, arrivals 106/247. -/
theorem cell10_arrivals :
    iter 106 2457300754 = 1 ∧ iter 247 22115706785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2457300754 ↔ P 22115706785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2457300754 ≠ iter k 22115706785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2083: u = 1187 + 2083*4096 = 8533155, B = 4915097362, arrivals 145/159. -/
theorem cell11_arrivals :
    iter 145 4915097362 = 1 ∧ iter 159 44235876257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4915097362 ↔ P 44235876257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 158, value 2. -/
theorem cell11_meet : iter 158 4915097362 = iter 158 44235876257 := by
  decide +kernel
/-- Cell 12 at j = 2083: u = 7331 + 2083*8192 = 17071267, B = 9833049874, arrivals 111/127. -/
theorem cell12_arrivals :
    iter 111 9833049874 = 1 ∧ iter 127 88497448865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9833049874 ↔ P 88497448865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 126, value 2. -/
theorem cell12_meet : iter 126 9833049874 = iter 126 88497448865 := by
  decide +kernel
/-- Cell 13 at j = 2083: u = 3235 + 2083*16384 = 34131107, B = 19659517714, arrivals 150/147. -/
theorem cell13_arrivals :
    iter 150 19659517714 = 1 ∧ iter 147 176935659425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19659517714 ↔ P 176935659425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19659517714 ≠ iter k 176935659425 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2083: u = 11427 + 2083*32768 = 68267171, B = 39321890578, arrivals 186/151. -/
theorem cell14_arrivals :
    iter 186 39321890578 = 1 ∧ iter 151 353897015201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39321890578 ↔ P 353897015201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39321890578 ≠ iter k 353897015201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2083: u = 27811 + 2083*131072 = 273050787, B = 157277253394, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 157277253394 = 1 ∧ iter 123 1415495280545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157277253394 ↔ P 1415495280545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 467059655. -/
theorem cell16_meet : iter 29 157277253394 = iter 29 1415495280545 := by
  decide +kernel
/-- Cell 17 at j = 2083: u = 224419 + 2083*262144 = 546270371, B = 314651733778, arrivals 132/254. -/
theorem cell17_arrivals :
    iter 132 314651733778 = 1 ∧ iter 254 2831865604001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314651733778 ↔ P 2831865604001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 253, value 2. -/
theorem cell17_meet : iter 253 314651733778 = iter 253 2831865604001 := by
  decide +kernel
/-- Cell 18 at j = 2083: u = 93347 + 2083*524288 = 1092185251, B = 629098704658, arrivals 255/166. -/
theorem cell18_arrivals :
    iter 255 629098704658 = 1 ∧ iter 166 5661888341921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629098704658 ↔ P 5661888341921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 629098704658 ≠ iter k 5661888341921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2083: u = 409824419 + 2083*452984832 = 943977229475, B = 543730884177682, arrivals 168/168. -/
theorem cell28_arrivals :
    iter 168 543730884177682 = 1 ∧ iter 168 4893577957599137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543730884177682 ↔ P 4893577957599137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 19180364996. -/
theorem cell28_meet : iter 56 543730884177682 = iter 56 4893577957599137 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2083: [0, 3, 4, 5, 9, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2399698 ≠ iter k 21597281 ∧
    iter k 19203346 ≠ iter k 172830113 ∧
    iter k 38404882 ≠ iter k 345643937 ∧
    iter k 76789522 ≠ iter k 691105697 ∧
    iter k 1228992274 ≠ iter k 11060930465 ∧
    iter k 2457300754 ≠ iter k 22115706785 ∧
    iter k 19659517714 ≠ iter k 176935659425 ∧
    iter k 39321890578 ≠ iter k 353897015201 ∧
    iter k 629098704658 ≠ iter k 5661888341921 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2083
