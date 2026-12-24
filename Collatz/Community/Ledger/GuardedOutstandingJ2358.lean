set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2358.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2358, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2358 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2358.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2358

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










/-- Cell 0 at j = 2358: u = 0 + 2358*2 = 4716, B = 2716498, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 2716498 = 1 ∧ iter 93 24448481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2716498 ↔ P 24448481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 692. -/
theorem cell0_meet : iter 69 2716498 = iter 69 24448481 := by
  decide +kernel
/-- Cell 1 at j = 2358: u = 1 + 2358*4 = 9433, B = 5433490, arrivals 132/78. -/
theorem cell1_arrivals :
    iter 132 5433490 = 1 ∧ iter 78 48901409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5433490 ↔ P 48901409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5433490 = iter 131 48901409 := by
  decide +kernel
/-- Cell 2 at j = 2358: u = 7 + 2358*8 = 18871, B = 10869778, arrivals 152/125. -/
theorem cell2_arrivals :
    iter 152 10869778 = 1 ∧ iter 125 97828001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10869778 ↔ P 97828001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10869778 ≠ iter k 97828001 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2358: u = 11 + 2358*16 = 37739, B = 21737746, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 21737746 = 1 ∧ iter 134 195639713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21737746 ↔ P 195639713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 110423. -/
theorem cell3_meet : iter 52 21737746 = iter 52 195639713 := by
  decide +kernel
/-- Cell 4 at j = 2358: u = 19 + 2358*32 = 75475, B = 43473682, arrivals 154/100. -/
theorem cell4_arrivals :
    iter 154 43473682 = 1 ∧ iter 100 391263137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43473682 ↔ P 391263137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 43473682 = iter 153 391263137 := by
  decide +kernel
/-- Cell 5 at j = 2358: u = 3 + 2358*64 = 150915, B = 86927122, arrivals 155/136. -/
theorem cell5_arrivals :
    iter 155 86927122 = 1 ∧ iter 136 782344097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86927122 ↔ P 782344097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86927122 ≠ iter k 782344097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2358: u = 99 + 2358*128 = 301923, B = 173907730, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 173907730 = 1 ∧ iter 148 1565169569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173907730 ↔ P 1565169569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 51, value 5300363. -/
theorem cell6_meet : iter 51 173907730 = iter 51 1565169569 := by
  decide +kernel
/-- Cell 7 at j = 2358: u = 35 + 2358*256 = 603683, B = 347721490, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 347721490 = 1 ∧ iter 138 3129493409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347721490 ↔ P 3129493409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 62, value 1257464. -/
theorem cell7_meet : iter 62 347721490 = iter 62 3129493409 := by
  decide +kernel
/-- Cell 8 at j = 2358: u = 419 + 2358*512 = 1207715, B = 695643922, arrivals 139/158. -/
theorem cell8_arrivals :
    iter 139 695643922 = 1 ∧ iter 158 6260795297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695643922 ↔ P 6260795297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 695643922 ≠ iter k 6260795297 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2358: u = 675 + 2358*1024 = 2415267, B = 1391193874, arrivals 205/216. -/
theorem cell9_arrivals :
    iter 205 1391193874 = 1 ∧ iter 216 12520744865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1391193874 ↔ P 12520744865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1391193874 ≠ iter k 12520744865 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2358: u = 163 + 2358*2048 = 4829347, B = 2781703954, arrivals 141/152. -/
theorem cell10_arrivals :
    iter 141 2781703954 = 1 ∧ iter 152 25035335585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2781703954 ↔ P 25035335585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2781703954 ≠ iter k 25035335585 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2358: u = 1187 + 2358*4096 = 9659555, B = 5563903762, arrivals 107/142. -/
theorem cell11_arrivals :
    iter 107 5563903762 = 1 ∧ iter 142 50075133857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5563903762 ↔ P 50075133857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5563903762 ≠ iter k 50075133857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2358: u = 7331 + 2358*8192 = 19324067, B = 11130662674, arrivals 219/219. -/
theorem cell12_arrivals :
    iter 219 11130662674 = 1 ∧ iter 219 100175964065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11130662674 ↔ P 100175964065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 68, value 1886798. -/
theorem cell12_meet : iter 68 11130662674 = iter 68 100175964065 := by
  decide +kernel
/-- Cell 13 at j = 2358: u = 3235 + 2358*16384 = 38636707, B = 22254743314, arrivals 220/220. -/
theorem cell13_arrivals :
    iter 220 22254743314 = 1 ∧ iter 220 200292689825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22254743314 ↔ P 200292689825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 41821931. -/
theorem cell13_meet : iter 36 22254743314 = iter 36 200292689825 := by
  decide +kernel
/-- Cell 14 at j = 2358: u = 11427 + 2358*32768 = 77278371, B = 44512341778, arrivals 156/145. -/
theorem cell14_arrivals :
    iter 156 44512341778 = 1 ∧ iter 145 400611076001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44512341778 ↔ P 400611076001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44512341778 ≠ iter k 400611076001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2358: u = 27811 + 2358*131072 = 309095587, B = 178039058194, arrivals 147/185. -/
theorem cell16_arrivals :
    iter 147 178039058194 = 1 ∧ iter 185 1602351523745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178039058194 ↔ P 1602351523745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 184, value 2. -/
theorem cell16_meet : iter 184 178039058194 = iter 184 1602351523745 := by
  decide +kernel
/-- Cell 17 at j = 2358: u = 224419 + 2358*262144 = 618359971, B = 356175343378, arrivals 148/289. -/
theorem cell17_arrivals :
    iter 148 356175343378 = 1 ∧ iter 289 3205578090401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356175343378 ↔ P 3205578090401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 356175343378 ≠ iter k 3205578090401 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2358: u = 93347 + 2358*524288 = 1236364451, B = 712145923858, arrivals 114/114. -/
theorem cell18_arrivals :
    iter 114 712145923858 = 1 ∧ iter 114 6409313314721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712145923858 ↔ P 6409313314721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 13232612. -/
theorem cell18_meet : iter 49 712145923858 = iter 49 6409313314721 := by
  decide +kernel
/-- Cell 28 at j = 2358: u = 409824419 + 2358*452984832 = 1068548058275, B = 615483681566482, arrivals 238/211. -/
theorem cell28_arrivals :
    iter 238 615483681566482 = 1 ∧ iter 211 5539353134098337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615483681566482 ↔ P 5539353134098337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 615483681566482 ≠ iter k 5539353134098337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2358: [2, 5, 8, 9, 10, 11, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10869778 ≠ iter k 97828001 ∧
    iter k 86927122 ≠ iter k 782344097 ∧
    iter k 695643922 ≠ iter k 6260795297 ∧
    iter k 1391193874 ≠ iter k 12520744865 ∧
    iter k 2781703954 ≠ iter k 25035335585 ∧
    iter k 5563903762 ≠ iter k 50075133857 ∧
    iter k 44512341778 ≠ iter k 400611076001 ∧
    iter k 356175343378 ≠ iter k 3205578090401 ∧
    iter k 615483681566482 ≠ iter k 5539353134098337 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2358
