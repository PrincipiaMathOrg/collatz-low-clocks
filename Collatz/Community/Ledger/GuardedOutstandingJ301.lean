set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 301.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 301, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 301 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 301.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ301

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










/-- Cell 0 at j = 301: u = 0 + 301*2 = 602, B = 346834, arrivals 71/128. -/
theorem cell0_arrivals :
    iter 71 346834 = 1 ∧ iter 128 3121505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346834 ↔ P 3121505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 346834 ≠ iter k 3121505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 301: u = 1 + 301*4 = 1205, B = 694162, arrivals 72/72. -/
theorem cell1_arrivals :
    iter 72 694162 = 1 ∧ iter 72 6247457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694162 ↔ P 6247457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 56, value 74. -/
theorem cell1_meet : iter 56 694162 = iter 56 6247457 := by
  decide +kernel
/-- Cell 2 at j = 301: u = 7 + 301*8 = 2415, B = 1391122, arrivals 130/111. -/
theorem cell2_arrivals :
    iter 130 1391122 = 1 ∧ iter 111 12520097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1391122 ↔ P 12520097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1391122 ≠ iter k 12520097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 301: u = 11 + 301*16 = 4827, B = 2780434, arrivals 139/188. -/
theorem cell3_arrivals :
    iter 139 2780434 = 1 ∧ iter 188 25023905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2780434 ↔ P 25023905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2780434 ≠ iter k 25023905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 301: u = 19 + 301*32 = 9651, B = 5559058, arrivals 78/78. -/
theorem cell4_arrivals :
    iter 78 5559058 = 1 ∧ iter 78 50031521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5559058 ↔ P 50031521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 70517. -/
theorem cell4_meet : iter 38 5559058 = iter 38 50031521 := by
  decide +kernel
/-- Cell 5 at j = 301: u = 3 + 301*64 = 19267, B = 11097874, arrivals 198/109. -/
theorem cell5_arrivals :
    iter 198 11097874 = 1 ∧ iter 109 99880865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11097874 ↔ P 99880865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 11097874 ≠ iter k 99880865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 301: u = 99 + 301*128 = 38627, B = 22249234, arrivals 142/61. -/
theorem cell6_arrivals :
    iter 142 22249234 = 1 ∧ iter 61 200243105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22249234 ↔ P 200243105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 22249234 ≠ iter k 200243105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 301: u = 35 + 301*256 = 77091, B = 44404498, arrivals 111/135. -/
theorem cell7_arrivals :
    iter 111 44404498 = 1 ∧ iter 135 399640481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44404498 ↔ P 399640481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 134, value 2. -/
theorem cell7_meet : iter 134 44404498 = iter 134 399640481 := by
  decide +kernel
/-- Cell 8 at j = 301: u = 419 + 301*512 = 154531, B = 89009938, arrivals 163/98. -/
theorem cell8_arrivals :
    iter 163 89009938 = 1 ∧ iter 98 801089441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89009938 ↔ P 801089441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 89009938 ≠ iter k 801089441 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 301: u = 675 + 301*1024 = 308899, B = 177925906, arrivals 99/99. -/
theorem cell9_arrivals :
    iter 99 177925906 = 1 ∧ iter 99 1601333153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177925906 ↔ P 1601333153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 100424. -/
theorem cell9_meet : iter 52 177925906 = iter 52 1601333153 := by
  decide +kernel
/-- Cell 10 at j = 301: u = 163 + 301*2048 = 616611, B = 355168018, arrivals 203/203. -/
theorem cell10_arrivals :
    iter 203 355168018 = 1 ∧ iter 203 3196512161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355168018 ↔ P 3196512161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 78, value 4763. -/
theorem cell10_meet : iter 78 355168018 = iter 78 3196512161 := by
  decide +kernel
/-- Cell 11 at j = 301: u = 1187 + 301*4096 = 1234083, B = 710831890, arrivals 101/101. -/
theorem cell11_arrivals :
    iter 101 710831890 = 1 ∧ iter 101 6397487009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710831890 ↔ P 6397487009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 8558912. -/
theorem cell11_meet : iter 46 710831890 = iter 46 6397487009 := by
  decide +kernel
/-- Cell 12 at j = 301: u = 7331 + 301*8192 = 2473123, B = 1424518930, arrivals 216/167. -/
theorem cell12_arrivals :
    iter 216 1424518930 = 1 ∧ iter 167 12820670369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1424518930 ↔ P 12820670369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1424518930 ≠ iter k 12820670369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 301: u = 3235 + 301*16384 = 4934819, B = 2842455826, arrivals 244/244. -/
theorem cell13_arrivals :
    iter 244 2842455826 = 1 ∧ iter 244 25582102433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2842455826 ↔ P 25582102433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 8673023. -/
theorem cell13_meet : iter 67 2842455826 = iter 67 25582102433 := by
  decide +kernel
/-- Cell 14 at j = 301: u = 11427 + 301*32768 = 9874595, B = 5687766802, arrivals 118/150. -/
theorem cell14_arrivals :
    iter 118 5687766802 = 1 ∧ iter 150 51189901217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5687766802 ↔ P 51189901217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 2. -/
theorem cell14_meet : iter 149 5687766802 = iter 149 51189901217 := by
  decide +kernel
/-- Cell 16 at j = 301: u = 27811 + 301*131072 = 39480483, B = 22740758290, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 22740758290 = 1 ∧ iter 152 204666824609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22740758290 ↔ P 204666824609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 84, value 14294. -/
theorem cell16_meet : iter 84 22740758290 = iter 84 204666824609 := by
  decide +kernel
/-- Cell 17 at j = 301: u = 224419 + 301*262144 = 79129763, B = 45578743570, arrivals 172/248. -/
theorem cell17_arrivals :
    iter 172 45578743570 = 1 ∧ iter 248 410208692129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45578743570 ↔ P 410208692129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 45578743570 = iter 247 410208692129 := by
  decide +kernel
/-- Cell 18 at j = 301: u = 93347 + 301*524288 = 157904035, B = 90952724242, arrivals 257/257. -/
theorem cell18_arrivals :
    iter 257 90952724242 = 1 ∧ iter 257 818574518177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90952724242 ↔ P 818574518177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 90, value 651179. -/
theorem cell18_meet : iter 90 90952724242 = iter 90 818574518177 := by
  decide +kernel
/-- Cell 28 at j = 301: u = 409824419 + 301*452984832 = 136758258851, B = 78772757098258, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 78772757098258 = 1 ∧ iter 235 708954813884321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78772757098258 ↔ P 708954813884321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 166, value 125. -/
theorem cell28_meet : iter 166 78772757098258 = iter 166 708954813884321 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 301: [0, 2, 3, 5, 6, 8, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 346834 ≠ iter k 3121505 ∧
    iter k 1391122 ≠ iter k 12520097 ∧
    iter k 2780434 ≠ iter k 25023905 ∧
    iter k 11097874 ≠ iter k 99880865 ∧
    iter k 22249234 ≠ iter k 200243105 ∧
    iter k 89009938 ≠ iter k 801089441 ∧
    iter k 1424518930 ≠ iter k 12820670369 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ301
