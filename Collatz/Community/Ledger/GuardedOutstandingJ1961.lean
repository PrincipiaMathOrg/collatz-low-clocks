set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1961.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1961, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1961 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1961.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1961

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










/-- Cell 0 at j = 1961: u = 0 + 1961*2 = 3922, B = 2259154, arrivals 80/229. -/
theorem cell0_arrivals :
    iter 80 2259154 = 1 ∧ iter 229 20332385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2259154 ↔ P 20332385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2259154 ≠ iter k 20332385 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1961: u = 1 + 1961*4 = 7845, B = 4518802, arrivals 146/146. -/
theorem cell1_arrivals :
    iter 146 4518802 = 1 ∧ iter 146 40669217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4518802 ↔ P 40669217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 103295. -/
theorem cell1_meet : iter 53 4518802 = iter 53 40669217 := by
  decide +kernel
/-- Cell 2 at j = 1961: u = 7 + 1961*8 = 15695, B = 9040402, arrivals 120/109. -/
theorem cell2_arrivals :
    iter 120 9040402 = 1 ∧ iter 109 81363617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9040402 ↔ P 81363617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9040402 ≠ iter k 81363617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1961: u = 11 + 1961*16 = 31387, B = 18078994, arrivals 110/167. -/
theorem cell3_arrivals :
    iter 110 18078994 = 1 ∧ iter 167 162710945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18078994 ↔ P 162710945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18078994 ≠ iter k 162710945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1961: u = 19 + 1961*32 = 62771, B = 36156178, arrivals 111/111. -/
theorem cell4_arrivals :
    iter 111 36156178 = 1 ∧ iter 111 325405601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36156178 ↔ P 325405601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 62, value 4844. -/
theorem cell4_meet : iter 62 36156178 = iter 62 325405601 := by
  decide +kernel
/-- Cell 5 at j = 1961: u = 3 + 1961*64 = 125507, B = 72292114, arrivals 180/169. -/
theorem cell5_arrivals :
    iter 180 72292114 = 1 ∧ iter 169 650629025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72292114 ↔ P 650629025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72292114 ≠ iter k 650629025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1961: u = 99 + 1961*128 = 251107, B = 144637714, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 144637714 = 1 ∧ iter 113 1301739425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144637714 ↔ P 1301739425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 36652763. -/
theorem cell6_meet : iter 21 144637714 = iter 21 1301739425 := by
  decide +kernel
/-- Cell 7 at j = 1961: u = 35 + 1961*256 = 502051, B = 289181458, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 289181458 = 1 ∧ iter 87 2602633121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289181458 ↔ P 2602633121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 43426199. -/
theorem cell7_meet : iter 17 289181458 = iter 17 2602633121 := by
  decide +kernel
/-- Cell 8 at j = 1961: u = 419 + 1961*512 = 1004451, B = 578563858, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 578563858 = 1 ∧ iter 153 5207074721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578563858 ↔ P 5207074721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 32580965. -/
theorem cell8_meet : iter 20 578563858 = iter 20 5207074721 := by
  decide +kernel
/-- Cell 9 at j = 1961: u = 675 + 1961*1024 = 2008739, B = 1157033746, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 1157033746 = 1 ∧ iter 116 10413303713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157033746 ↔ P 10413303713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 32578319. -/
theorem cell9_meet : iter 21 1157033746 = iter 21 10413303713 := by
  decide +kernel
/-- Cell 10 at j = 1961: u = 163 + 1961*2048 = 4016291, B = 2313383698, arrivals 182/182. -/
theorem cell10_arrivals :
    iter 182 2313383698 = 1 ∧ iter 182 20820453281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2313383698 ↔ P 20820453281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 50, value 15668297. -/
theorem cell10_meet : iter 50 2313383698 = iter 50 20820453281 := by
  decide +kernel
/-- Cell 11 at j = 1961: u = 1187 + 1961*4096 = 8033443, B = 4627263250, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4627263250 = 1 ∧ iter 156 41645369249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4627263250 ↔ P 41645369249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 54965558. -/
theorem cell11_meet : iter 27 4627263250 = iter 27 41645369249 := by
  decide +kernel
/-- Cell 12 at j = 1961: u = 7331 + 1961*8192 = 16071843, B = 9257381650, arrivals 176/268. -/
theorem cell12_arrivals :
    iter 176 9257381650 = 1 ∧ iter 268 83316434849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9257381650 ↔ P 83316434849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 267, value 2. -/
theorem cell12_meet : iter 267 9257381650 = iter 267 83316434849 := by
  decide +kernel
/-- Cell 13 at j = 1961: u = 3235 + 1961*16384 = 32132259, B = 18508181266, arrivals 93/93. -/
theorem cell13_arrivals :
    iter 93 18508181266 = 1 ∧ iter 93 166573631393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18508181266 ↔ P 166573631393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 23187503. -/
theorem cell13_meet : iter 35 18508181266 = iter 35 166573631393 := by
  decide +kernel
/-- Cell 14 at j = 1961: u = 11427 + 1961*32768 = 64269475, B = 37019217682, arrivals 121/140. -/
theorem cell14_arrivals :
    iter 121 37019217682 = 1 ∧ iter 140 333172959137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37019217682 ↔ P 333172959137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37019217682 ≠ iter k 333172959137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1961: u = 27811 + 1961*131072 = 257060003, B = 148066561810, arrivals 161/123. -/
theorem cell16_arrivals :
    iter 161 148066561810 = 1 ∧ iter 123 1332599056289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148066561810 ↔ P 1332599056289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 160, value 2. -/
theorem cell16_meet : iter 160 148066561810 = iter 160 1332599056289 := by
  decide +kernel
/-- Cell 17 at j = 1961: u = 224419 + 1961*262144 = 514288803, B = 296230350610, arrivals 124/143. -/
theorem cell17_arrivals :
    iter 124 296230350610 = 1 ∧ iter 143 2666073155489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296230350610 ↔ P 2666073155489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 296230350610 ≠ iter k 2666073155489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1961: u = 93347 + 1961*524288 = 1028222115, B = 592255938322, arrivals 125/163. -/
theorem cell18_arrivals :
    iter 125 592255938322 = 1 ∧ iter 163 5330303444897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592255938322 ↔ P 5330303444897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 2. -/
theorem cell18_meet : iter 162 592255938322 = iter 162 5330303444897 := by
  decide +kernel
/-- Cell 28 at j = 1961: u = 409824419 + 1961*452984832 = 888713079971, B = 511898734063378, arrivals 271/271. -/
theorem cell28_arrivals :
    iter 271 511898734063378 = 1 ∧ iter 271 4607088606570401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511898734063378 ↔ P 4607088606570401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 160329815012. -/
theorem cell28_meet : iter 37 511898734063378 = iter 37 4607088606570401 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1961: [0, 2, 3, 5, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2259154 ≠ iter k 20332385 ∧
    iter k 9040402 ≠ iter k 81363617 ∧
    iter k 18078994 ≠ iter k 162710945 ∧
    iter k 72292114 ≠ iter k 650629025 ∧
    iter k 37019217682 ≠ iter k 333172959137 ∧
    iter k 296230350610 ≠ iter k 2666073155489 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1961
