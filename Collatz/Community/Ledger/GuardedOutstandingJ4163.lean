set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4163.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4163, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4163 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4163.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4163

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










/-- Cell 0 at j = 4163: u = 0 + 4163*2 = 8326, B = 4795858, arrivals 81/165. -/
theorem cell0_arrivals :
    iter 81 4795858 = 1 ∧ iter 165 43162721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4795858 ↔ P 43162721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4795858 = iter 164 43162721 := by
  decide +kernel
/-- Cell 1 at j = 4163: u = 1 + 4163*4 = 16653, B = 9592210, arrivals 128/71. -/
theorem cell1_arrivals :
    iter 128 9592210 = 1 ∧ iter 71 86329889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9592210 ↔ P 86329889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9592210 ≠ iter k 86329889 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4163: u = 7 + 4163*8 = 33311, B = 19187218, arrivals 99/99. -/
theorem cell2_arrivals :
    iter 99 19187218 = 1 ∧ iter 99 172684961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19187218 ↔ P 172684961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 344. -/
theorem cell2_meet : iter 76 19187218 = iter 76 172684961 := by
  decide +kernel
/-- Cell 3 at j = 4163: u = 11 + 4163*16 = 66619, B = 38372626, arrivals 100/157. -/
theorem cell3_arrivals :
    iter 100 38372626 = 1 ∧ iter 157 345353633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38372626 ↔ P 345353633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38372626 ≠ iter k 345353633 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4163: u = 19 + 4163*32 = 133235, B = 76743442, arrivals 169/158. -/
theorem cell4_arrivals :
    iter 169 76743442 = 1 ∧ iter 158 690690977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76743442 ↔ P 690690977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76743442 ≠ iter k 690690977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4163: u = 3 + 4163*64 = 266435, B = 153466642, arrivals 132/86. -/
theorem cell5_arrivals :
    iter 132 153466642 = 1 ∧ iter 86 1381199777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153466642 ↔ P 1381199777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 153466642 = iter 131 1381199777 := by
  decide +kernel
/-- Cell 6 at j = 4163: u = 99 + 4163*128 = 532963, B = 306986770, arrivals 160/87. -/
theorem cell6_arrivals :
    iter 160 306986770 = 1 ∧ iter 87 2762880929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306986770 ↔ P 2762880929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 306986770 ≠ iter k 2762880929 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4163: u = 35 + 4163*256 = 1065763, B = 613879570, arrivals 88/104. -/
theorem cell7_arrivals :
    iter 88 613879570 = 1 ∧ iter 104 5524916129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613879570 ↔ P 5524916129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 103, value 2. -/
theorem cell7_meet : iter 103 613879570 = iter 103 5524916129 := by
  decide +kernel
/-- Cell 8 at j = 4163: u = 419 + 4163*512 = 2131875, B = 1227960082, arrivals 105/89. -/
theorem cell8_arrivals :
    iter 105 1227960082 = 1 ∧ iter 89 11051640737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227960082 ↔ P 11051640737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 104, value 2. -/
theorem cell8_meet : iter 104 1227960082 = iter 104 11051640737 := by
  decide +kernel
/-- Cell 9 at j = 4163: u = 675 + 4163*1024 = 4263587, B = 2455826194, arrivals 106/258. -/
theorem cell9_arrivals :
    iter 106 2455826194 = 1 ∧ iter 258 22102435745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2455826194 ↔ P 22102435745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 257, value 2. -/
theorem cell9_meet : iter 257 2455826194 = iter 257 22102435745 := by
  decide +kernel
/-- Cell 10 at j = 4163: u = 163 + 4163*2048 = 8525987, B = 4910968594, arrivals 91/175. -/
theorem cell10_arrivals :
    iter 91 4910968594 = 1 ∧ iter 175 44198717345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4910968594 ↔ P 44198717345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4910968594 = iter 174 44198717345 := by
  decide +kernel
/-- Cell 11 at j = 4163: u = 1187 + 4163*4096 = 17052835, B = 9822433042, arrivals 165/249. -/
theorem cell11_arrivals :
    iter 165 9822433042 = 1 ∧ iter 249 88401897377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9822433042 ↔ P 88401897377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 248, value 2. -/
theorem cell11_meet : iter 248 9822433042 = iter 248 88401897377 := by
  decide +kernel
/-- Cell 12 at j = 4163: u = 7331 + 4163*8192 = 34110627, B = 19647721234, arrivals 158/158. -/
theorem cell12_arrivals :
    iter 158 19647721234 = 1 ∧ iter 158 176829491105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19647721234 ↔ P 176829491105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 64, value 5920985. -/
theorem cell12_meet : iter 64 19647721234 = iter 64 176829491105 := by
  decide +kernel
/-- Cell 13 at j = 4163: u = 3235 + 4163*16384 = 68209827, B = 39288860434, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 39288860434 = 1 ∧ iter 167 353599743905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39288860434 ↔ P 353599743905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 108013682. -/
theorem cell13_meet : iter 83 39288860434 = iter 83 353599743905 := by
  decide +kernel
/-- Cell 14 at j = 4163: u = 11427 + 4163*32768 = 136424611, B = 78580576018, arrivals 179/111. -/
theorem cell14_arrivals :
    iter 179 78580576018 = 1 ∧ iter 111 707225184161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78580576018 ↔ P 707225184161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 78580576018 = iter 178 707225184161 := by
  decide +kernel
/-- Cell 16 at j = 4163: u = 27811 + 4163*131072 = 545680547, B = 314311995154, arrivals 254/254. -/
theorem cell16_arrivals :
    iter 254 314311995154 = 1 ∧ iter 254 2828807956385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314311995154 ↔ P 2828807956385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 1847918. -/
theorem cell16_meet : iter 57 314311995154 = iter 57 2828807956385 := by
  decide +kernel
/-- Cell 17 at j = 4163: u = 224419 + 4163*262144 = 1091529891, B = 628721217298, arrivals 217/163. -/
theorem cell17_arrivals :
    iter 217 628721217298 = 1 ∧ iter 163 5658490955681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628721217298 ↔ P 5658490955681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 216, value 2. -/
theorem cell17_meet : iter 216 628721217298 = iter 216 5658490955681 := by
  decide +kernel
/-- Cell 18 at j = 4163: u = 93347 + 4163*524288 = 2182704291, B = 1257237671698, arrivals 256/183. -/
theorem cell18_arrivals :
    iter 256 1257237671698 = 1 ∧ iter 183 11315139045281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1257237671698 ↔ P 11315139045281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1257237671698 ≠ iter k 11315139045281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4163: u = 409824419 + 4163*452984832 = 1886185680035, B = 1086442951700242, arrivals 172/207. -/
theorem cell28_arrivals :
    iter 172 1086442951700242 = 1 ∧ iter 207 9777986565302177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086442951700242 ↔ P 9777986565302177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1086442951700242 ≠ iter k 9777986565302177 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 4163: [1, 3, 4, 6, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9592210 ≠ iter k 86329889 ∧
    iter k 38372626 ≠ iter k 345353633 ∧
    iter k 76743442 ≠ iter k 690690977 ∧
    iter k 306986770 ≠ iter k 2762880929 ∧
    iter k 1257237671698 ≠ iter k 11315139045281 ∧
    iter k 1086442951700242 ≠ iter k 9777986565302177 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4163
