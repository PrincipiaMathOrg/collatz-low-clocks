set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 465.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 465, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 465 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 465.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ465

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










/-- Cell 0 at j = 465: u = 0 + 465*2 = 930, B = 535762, arrivals 89/135. -/
theorem cell0_arrivals :
    iter 89 535762 = 1 ∧ iter 135 4821857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535762 ↔ P 4821857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 535762 = iter 134 4821857 := by
  decide +kernel
/-- Cell 1 at j = 465: u = 1 + 465*4 = 1861, B = 1072018, arrivals 98/98. -/
theorem cell1_arrivals :
    iter 98 1072018 = 1 ∧ iter 98 9648161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072018 ↔ P 9648161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 173. -/
theorem cell1_meet : iter 76 1072018 = iter 76 9648161 := by
  decide +kernel
/-- Cell 2 at j = 465: u = 7 + 465*8 = 3727, B = 2146834, arrivals 83/156. -/
theorem cell2_arrivals :
    iter 83 2146834 = 1 ∧ iter 156 19321505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2146834 ↔ P 19321505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2146834 ≠ iter k 19321505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 465: u = 11 + 465*16 = 7451, B = 4291858, arrivals 119/100. -/
theorem cell3_arrivals :
    iter 119 4291858 = 1 ∧ iter 100 38626721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4291858 ↔ P 38626721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4291858 ≠ iter k 38626721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 465: u = 19 + 465*32 = 14899, B = 8581906, arrivals 158/101. -/
theorem cell4_arrivals :
    iter 158 8581906 = 1 ∧ iter 101 77237153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8581906 ↔ P 77237153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8581906 ≠ iter k 77237153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 465: u = 3 + 465*64 = 29763, B = 17143570, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 17143570 = 1 ∧ iter 159 154292129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17143570 ↔ P 154292129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 278984. -/
theorem cell5_meet : iter 63 17143570 = iter 63 154292129 := by
  decide +kernel
/-- Cell 6 at j = 465: u = 99 + 465*128 = 59619, B = 34340626, arrivals 141/87. -/
theorem cell6_arrivals :
    iter 141 34340626 = 1 ∧ iter 87 309065633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34340626 ↔ P 309065633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 34340626 = iter 140 309065633 := by
  decide +kernel
/-- Cell 7 at j = 465: u = 35 + 465*256 = 119075, B = 68587282, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 68587282 = 1 ∧ iter 153 617285537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68587282 ↔ P 617285537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 10299710. -/
theorem cell7_meet : iter 17 68587282 = iter 17 617285537 := by
  decide +kernel
/-- Cell 8 at j = 465: u = 419 + 465*512 = 238499, B = 137375506, arrivals 143/89. -/
theorem cell8_arrivals :
    iter 143 137375506 = 1 ∧ iter 89 1236379553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137375506 ↔ P 1236379553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 142, value 2. -/
theorem cell8_meet : iter 142 137375506 = iter 142 1236379553 := by
  decide +kernel
/-- Cell 9 at j = 465: u = 675 + 465*1024 = 476835, B = 274657042, arrivals 106/90. -/
theorem cell9_arrivals :
    iter 106 274657042 = 1 ∧ iter 90 2471913377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274657042 ↔ P 2471913377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 105, value 2. -/
theorem cell9_meet : iter 105 274657042 = iter 105 2471913377 := by
  decide +kernel
/-- Cell 10 at j = 465: u = 163 + 465*2048 = 952483, B = 548630290, arrivals 164/267. -/
theorem cell10_arrivals :
    iter 164 548630290 = 1 ∧ iter 267 4937672609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548630290 ↔ P 4937672609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 548630290 ≠ iter k 4937672609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 465: u = 1187 + 465*4096 = 1905827, B = 1097756434, arrivals 184/146. -/
theorem cell11_arrivals :
    iter 184 1097756434 = 1 ∧ iter 146 9879807905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097756434 ↔ P 9879807905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 1097756434 = iter 183 9879807905 := by
  decide +kernel
/-- Cell 12 at j = 465: u = 7331 + 465*8192 = 3816611, B = 2198368018, arrivals 93/150. -/
theorem cell12_arrivals :
    iter 93 2198368018 = 1 ∧ iter 150 19785312161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2198368018 ↔ P 19785312161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2198368018 ≠ iter k 19785312161 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 465: u = 3235 + 465*16384 = 7621795, B = 4390154002, arrivals 140/159. -/
theorem cell13_arrivals :
    iter 140 4390154002 = 1 ∧ iter 159 39511386017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4390154002 ↔ P 39511386017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4390154002 ≠ iter k 39511386017 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 465: u = 11427 + 465*32768 = 15248547, B = 8783163154, arrivals 111/111. -/
theorem cell14_arrivals :
    iter 111 8783163154 = 1 ∧ iter 111 79048468385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8783163154 ↔ P 79048468385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 2203238. -/
theorem cell14_meet : iter 50 8783163154 = iter 50 79048468385 := by
  decide +kernel
/-- Cell 16 at j = 465: u = 27811 + 465*131072 = 60976291, B = 35122343698, arrivals 97/97. -/
theorem cell16_arrivals :
    iter 97 35122343698 = 1 ∧ iter 97 316101093281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35122343698 ↔ P 316101093281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 29334755. -/
theorem cell16_meet : iter 34 35122343698 = iter 34 316101093281 := by
  decide +kernel
/-- Cell 17 at j = 465: u = 224419 + 465*262144 = 122121379, B = 70341914386, arrivals 171/152. -/
theorem cell17_arrivals :
    iter 171 70341914386 = 1 ∧ iter 152 633077229473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70341914386 ↔ P 633077229473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 70341914386 ≠ iter k 633077229473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 465: u = 93347 + 465*524288 = 243887267, B = 140479065874, arrivals 164/183. -/
theorem cell18_arrivals :
    iter 164 140479065874 = 1 ∧ iter 183 1264311592865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140479065874 ↔ P 1264311592865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 140479065874 ≠ iter k 1264311592865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 465: u = 409824419 + 465*452984832 = 211047771299, B = 121563516268306, arrivals 139/169. -/
theorem cell28_arrivals :
    iter 139 121563516268306 = 1 ∧ iter 169 1094071646414753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121563516268306 ↔ P 1094071646414753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 168, value 2. -/
theorem cell28_meet : iter 168 121563516268306 = iter 168 1094071646414753 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 465: [2, 3, 4, 10, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2146834 ≠ iter k 19321505 ∧
    iter k 4291858 ≠ iter k 38626721 ∧
    iter k 8581906 ≠ iter k 77237153 ∧
    iter k 548630290 ≠ iter k 4937672609 ∧
    iter k 2198368018 ≠ iter k 19785312161 ∧
    iter k 4390154002 ≠ iter k 39511386017 ∧
    iter k 70341914386 ≠ iter k 633077229473 ∧
    iter k 140479065874 ≠ iter k 1264311592865 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ465
