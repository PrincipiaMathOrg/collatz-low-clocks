set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3474.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3474, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3474 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3474.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3474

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










/-- Cell 0 at j = 3474: u = 0 + 3474*2 = 6948, B = 4002130, arrivals 133/195. -/
theorem cell0_arrivals :
    iter 133 4002130 = 1 ∧ iter 195 36019169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4002130 ↔ P 36019169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 4002130 = iter 194 36019169 := by
  decide +kernel
/-- Cell 1 at j = 3474: u = 1 + 3474*4 = 13897, B = 8004754, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 8004754 = 1 ∧ iter 112 72042785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8004754 ↔ P 72042785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 28559. -/
theorem cell1_meet : iter 43 8004754 = iter 43 72042785 := by
  decide +kernel
/-- Cell 2 at j = 3474: u = 7 + 3474*8 = 27799, B = 16012306, arrivals 70/189. -/
theorem cell2_arrivals :
    iter 70 16012306 = 1 ∧ iter 189 144110753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16012306 ↔ P 144110753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16012306 ≠ iter k 144110753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3474: u = 11 + 3474*16 = 55595, B = 32022802, arrivals 136/136. -/
theorem cell3_arrivals :
    iter 136 32022802 = 1 ∧ iter 136 288205217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32022802 ↔ P 288205217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 2437229. -/
theorem cell3_meet : iter 37 32022802 = iter 37 288205217 := by
  decide +kernel
/-- Cell 4 at j = 3474: u = 19 + 3474*32 = 111187, B = 64043794, arrivals 115/83. -/
theorem cell4_arrivals :
    iter 115 64043794 = 1 ∧ iter 83 576394145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64043794 ↔ P 576394145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 64043794 = iter 114 576394145 := by
  decide +kernel
/-- Cell 5 at j = 3474: u = 3 + 3474*64 = 222339, B = 128067346, arrivals 108/135. -/
theorem cell5_arrivals :
    iter 108 128067346 = 1 ∧ iter 135 1152606113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128067346 ↔ P 1152606113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 128067346 ≠ iter k 1152606113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3474: u = 99 + 3474*128 = 444771, B = 256188178, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 256188178 = 1 ∧ iter 139 2305693601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256188178 ↔ P 2305693601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 72, value 219854. -/
theorem cell6_meet : iter 72 256188178 = iter 72 2305693601 := by
  decide +kernel
/-- Cell 7 at j = 3474: u = 35 + 3474*256 = 889379, B = 512282386, arrivals 240/202. -/
theorem cell7_arrivals :
    iter 240 512282386 = 1 ∧ iter 202 4610541473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512282386 ↔ P 4610541473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 239, value 2. -/
theorem cell7_meet : iter 239 512282386 = iter 239 4610541473 := by
  decide +kernel
/-- Cell 8 at j = 3474: u = 419 + 3474*512 = 1779107, B = 1024765714, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 1024765714 = 1 ∧ iter 171 9222891425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024765714 ↔ P 9222891425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 173124479. -/
theorem cell8_meet : iter 20 1024765714 = iter 20 9222891425 := by
  decide +kernel
/-- Cell 9 at j = 3474: u = 675 + 3474*1024 = 3558051, B = 2049437458, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 2049437458 = 1 ∧ iter 123 18444937121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2049437458 ↔ P 18444937121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 64918703. -/
theorem cell9_meet : iter 24 2049437458 = iter 24 18444937121 := by
  decide +kernel
/-- Cell 10 at j = 3474: u = 163 + 3474*2048 = 7114915, B = 4098191122, arrivals 205/143. -/
theorem cell10_arrivals :
    iter 205 4098191122 = 1 ∧ iter 143 36883720097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4098191122 ↔ P 36883720097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4098191122 = iter 204 36883720097 := by
  decide +kernel
/-- Cell 11 at j = 3474: u = 1187 + 3474*4096 = 14230691, B = 8196878098, arrivals 114/122. -/
theorem cell11_arrivals :
    iter 114 8196878098 = 1 ∧ iter 122 73771902881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8196878098 ↔ P 73771902881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 121, value 2. -/
theorem cell11_meet : iter 121 8196878098 = iter 121 73771902881 := by
  decide +kernel
/-- Cell 12 at j = 3474: u = 7331 + 3474*8192 = 28466339, B = 16396611346, arrivals 145/245. -/
theorem cell12_arrivals :
    iter 145 16396611346 = 1 ∧ iter 245 147569502113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16396611346 ↔ P 147569502113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 16396611346 = iter 244 147569502113 := by
  decide +kernel
/-- Cell 13 at j = 3474: u = 3235 + 3474*16384 = 56921251, B = 32786640658, arrivals 92/219. -/
theorem cell13_arrivals :
    iter 92 32786640658 = 1 ∧ iter 219 295079765921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32786640658 ↔ P 295079765921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32786640658 ≠ iter k 295079765921 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3474: u = 11427 + 3474*32768 = 113847459, B = 65576136466, arrivals 163/144. -/
theorem cell14_arrivals :
    iter 163 65576136466 = 1 ∧ iter 144 590185228193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65576136466 ↔ P 590185228193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65576136466 ≠ iter k 590185228193 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3474: u = 27811 + 3474*131072 = 455371939, B = 262294236946, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 262294236946 = 1 ∧ iter 149 2360648132513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262294236946 ↔ P 2360648132513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 292096568. -/
theorem cell16_meet : iter 32 262294236946 = iter 32 2360648132513 := by
  decide +kernel
/-- Cell 17 at j = 3474: u = 224419 + 3474*262144 = 910912675, B = 524685700882, arrivals 185/185. -/
theorem cell17_arrivals :
    iter 185 524685700882 = 1 ∧ iter 185 4722171307937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524685700882 ↔ P 4722171307937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 98, value 1631. -/
theorem cell17_meet : iter 98 524685700882 = iter 98 4722171307937 := by
  decide +kernel
/-- Cell 18 at j = 3474: u = 93347 + 3474*524288 = 1821469859, B = 1049166638866, arrivals 132/151. -/
theorem cell18_arrivals :
    iter 132 1049166638866 = 1 ∧ iter 151 9442499749793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049166638866 ↔ P 9442499749793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1049166638866 ≠ iter k 9442499749793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3474: u = 409824419 + 3474*452984832 = 1574079130787, B = 906669579333394, arrivals 275/240. -/
theorem cell28_arrivals :
    iter 275 906669579333394 = 1 ∧ iter 240 8160026214000545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906669579333394 ↔ P 8160026214000545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 906669579333394 ≠ iter k 8160026214000545 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3474: [2, 5, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16012306 ≠ iter k 144110753 ∧
    iter k 128067346 ≠ iter k 1152606113 ∧
    iter k 32786640658 ≠ iter k 295079765921 ∧
    iter k 65576136466 ≠ iter k 590185228193 ∧
    iter k 1049166638866 ≠ iter k 9442499749793 ∧
    iter k 906669579333394 ≠ iter k 8160026214000545 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3474
