set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2785.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2785, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2785 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2785.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2785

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










/-- Cell 0 at j = 2785: u = 0 + 2785*2 = 5570, B = 3208402, arrivals 52/258. -/
theorem cell0_arrivals :
    iter 52 3208402 = 1 ∧ iter 258 28875617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3208402 ↔ P 28875617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 257, value 2. -/
theorem cell0_meet : iter 257 3208402 = iter 257 28875617 := by
  decide +kernel
/-- Cell 1 at j = 2785: u = 1 + 2785*4 = 11141, B = 6417298, arrivals 67/240. -/
theorem cell1_arrivals :
    iter 67 6417298 = 1 ∧ iter 240 57755681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6417298 ↔ P 57755681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6417298 ≠ iter k 57755681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2785: u = 7 + 2785*8 = 22287, B = 12837394, arrivals 68/176. -/
theorem cell2_arrivals :
    iter 68 12837394 = 1 ∧ iter 176 115536545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12837394 ↔ P 115536545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 12837394 = iter 175 115536545 := by
  decide +kernel
/-- Cell 3 at j = 2785: u = 11 + 2785*16 = 44571, B = 25672978, arrivals 139/139. -/
theorem cell3_arrivals :
    iter 139 25672978 = 1 ∧ iter 139 231056801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25672978 ↔ P 231056801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 11. -/
theorem cell3_meet : iter 129 25672978 = iter 129 231056801 := by
  decide +kernel
/-- Cell 4 at j = 2785: u = 19 + 2785*32 = 89139, B = 51344146, arrivals 140/140. -/
theorem cell4_arrivals :
    iter 140 51344146 = 1 ∧ iter 140 462097313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51344146 ↔ P 462097313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 5210345. -/
theorem cell4_meet : iter 35 51344146 = iter 35 462097313 := by
  decide +kernel
/-- Cell 5 at j = 2785: u = 3 + 2785*64 = 178243, B = 102668050, arrivals 122/103. -/
theorem cell5_arrivals :
    iter 122 102668050 = 1 ∧ iter 103 924012449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102668050 ↔ P 924012449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102668050 ≠ iter k 924012449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2785: u = 99 + 2785*128 = 356579, B = 205389586, arrivals 72/161. -/
theorem cell6_arrivals :
    iter 72 205389586 = 1 ∧ iter 161 1848506273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205389586 ↔ P 1848506273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 205389586 ≠ iter k 1848506273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2785: u = 35 + 2785*256 = 712995, B = 410685202, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 410685202 = 1 ∧ iter 162 3696166817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410685202 ↔ P 3696166817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 61672340. -/
theorem cell7_meet : iter 17 410685202 = iter 17 3696166817 := by
  decide +kernel
/-- Cell 8 at j = 2785: u = 419 + 2785*512 = 1426339, B = 821571346, arrivals 258/182. -/
theorem cell8_arrivals :
    iter 258 821571346 = 1 ∧ iter 182 7394142113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821571346 ↔ P 7394142113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 257, value 2. -/
theorem cell8_meet : iter 257 821571346 = iter 257 7394142113 := by
  decide +kernel
/-- Cell 9 at j = 2785: u = 675 + 2785*1024 = 2852515, B = 1643048722, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 1643048722 = 1 ∧ iter 145 14787438497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1643048722 ↔ P 14787438497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 104091581. -/
theorem cell9_meet : iter 23 1643048722 = iter 23 14787438497 := by
  decide +kernel
/-- Cell 10 at j = 2785: u = 163 + 2785*2048 = 5703843, B = 3285413650, arrivals 130/268. -/
theorem cell10_arrivals :
    iter 130 3285413650 = 1 ∧ iter 268 29568722849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3285413650 ↔ P 29568722849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 267, value 2. -/
theorem cell10_meet : iter 267 3285413650 = iter 267 29568722849 := by
  decide +kernel
/-- Cell 11 at j = 2785: u = 1187 + 2785*4096 = 11408547, B = 6571323154, arrivals 131/177. -/
theorem cell11_arrivals :
    iter 131 6571323154 = 1 ∧ iter 177 59141908385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6571323154 ↔ P 59141908385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 6571323154 = iter 176 59141908385 := by
  decide +kernel
/-- Cell 12 at j = 2785: u = 7331 + 2785*8192 = 22822051, B = 13145501458, arrivals 186/194. -/
theorem cell12_arrivals :
    iter 186 13145501458 = 1 ∧ iter 194 118309513121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13145501458 ↔ P 118309513121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13145501458 = iter 193 118309513121 := by
  decide +kernel
/-- Cell 13 at j = 2785: u = 3235 + 2785*16384 = 45632675, B = 26284420882, arrivals 130/130. -/
theorem cell13_arrivals :
    iter 130 26284420882 = 1 ∧ iter 130 236559787937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26284420882 ↔ P 236559787937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 197578595. -/
theorem cell13_meet : iter 34 26284420882 = iter 34 236559787937 := by
  decide +kernel
/-- Cell 14 at j = 2785: u = 11427 + 2785*32768 = 91270307, B = 52571696914, arrivals 169/134. -/
theorem cell14_arrivals :
    iter 169 52571696914 = 1 ∧ iter 134 473145272225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52571696914 ↔ P 473145272225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52571696914 ≠ iter k 473145272225 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2785: u = 27811 + 2785*131072 = 365063331, B = 210276478738, arrivals 282/106. -/
theorem cell16_arrivals :
    iter 282 210276478738 = 1 ∧ iter 106 1892488308641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210276478738 ↔ P 1892488308641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 281, value 2. -/
theorem cell16_meet : iter 281 210276478738 = iter 281 1892488308641 := by
  decide +kernel
/-- Cell 17 at j = 2785: u = 224419 + 2785*262144 = 730295459, B = 420650184466, arrivals 153/153. -/
theorem cell17_arrivals :
    iter 153 420650184466 = 1 ∧ iter 153 3785851660193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420650184466 ↔ P 3785851660193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 43, value 55582121. -/
theorem cell17_meet : iter 43 420650184466 = iter 43 3785851660193 := by
  decide +kernel
/-- Cell 18 at j = 2785: u = 93347 + 2785*524288 = 1460235427, B = 841095606034, arrivals 108/219. -/
theorem cell18_arrivals :
    iter 108 841095606034 = 1 ∧ iter 219 7569860454305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841095606034 ↔ P 7569860454305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 841095606034 ≠ iter k 7569860454305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2785: u = 409824419 + 2785*452984832 = 1261972581539, B = 726896206966546, arrivals 178/143. -/
theorem cell28_arrivals :
    iter 178 726896206966546 = 1 ∧ iter 143 6542065862698913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726896206966546 ↔ P 6542065862698913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 726896206966546 ≠ iter k 6542065862698913 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2785: [1, 5, 6, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6417298 ≠ iter k 57755681 ∧
    iter k 102668050 ≠ iter k 924012449 ∧
    iter k 205389586 ≠ iter k 1848506273 ∧
    iter k 52571696914 ≠ iter k 473145272225 ∧
    iter k 841095606034 ≠ iter k 7569860454305 ∧
    iter k 726896206966546 ≠ iter k 6542065862698913 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2785
