set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3358.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3358, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3358 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3358.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3358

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










/-- Cell 0 at j = 3358: u = 0 + 3358*2 = 6716, B = 3868498, arrivals 103/84. -/
theorem cell0_arrivals :
    iter 103 3868498 = 1 ∧ iter 84 34816481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3868498 ↔ P 34816481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3868498 ≠ iter k 34816481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3358: u = 1 + 3358*4 = 13433, B = 7737490, arrivals 134/188. -/
theorem cell1_arrivals :
    iter 134 7737490 = 1 ∧ iter 188 69637409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7737490 ↔ P 69637409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 187, value 2. -/
theorem cell1_meet : iter 187 7737490 = iter 187 69637409 := by
  decide +kernel
/-- Cell 2 at j = 3358: u = 7 + 3358*8 = 26871, B = 15477778, arrivals 124/162. -/
theorem cell2_arrivals :
    iter 124 15477778 = 1 ∧ iter 162 139300001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15477778 ↔ P 139300001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15477778 = iter 161 139300001 := by
  decide +kernel
/-- Cell 3 at j = 3358: u = 11 + 3358*16 = 53739, B = 30953746, arrivals 87/152. -/
theorem cell3_arrivals :
    iter 87 30953746 = 1 ∧ iter 152 278583713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30953746 ↔ P 278583713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30953746 ≠ iter k 278583713 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3358: u = 19 + 3358*32 = 107475, B = 61905682, arrivals 126/145. -/
theorem cell4_arrivals :
    iter 126 61905682 = 1 ∧ iter 145 557151137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61905682 ↔ P 557151137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61905682 ≠ iter k 557151137 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3358: u = 3 + 3358*64 = 214915, B = 123791122, arrivals 127/92. -/
theorem cell5_arrivals :
    iter 127 123791122 = 1 ∧ iter 92 1114120097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123791122 ↔ P 1114120097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 123791122 ≠ iter k 1114120097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3358: u = 99 + 3358*128 = 429923, B = 247635730, arrivals 204/120. -/
theorem cell6_arrivals :
    iter 204 247635730 = 1 ∧ iter 120 2228721569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247635730 ↔ P 2228721569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 247635730 = iter 203 2228721569 := by
  decide +kernel
/-- Cell 7 at j = 3358: u = 35 + 3358*256 = 859683, B = 495177490, arrivals 110/194. -/
theorem cell7_arrivals :
    iter 110 495177490 = 1 ∧ iter 194 4456597409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495177490 ↔ P 4456597409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 193, value 2. -/
theorem cell7_meet : iter 193 495177490 = iter 193 4456597409 := by
  decide +kernel
/-- Cell 8 at j = 3358: u = 419 + 3358*512 = 1719715, B = 990555922, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 990555922 = 1 ∧ iter 130 8915003297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990555922 ↔ P 8915003297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 111563372. -/
theorem cell8_meet : iter 19 990555922 = iter 19 8915003297 := by
  decide +kernel
/-- Cell 9 at j = 3358: u = 675 + 3358*1024 = 3439267, B = 1981017874, arrivals 123/207. -/
theorem cell9_arrivals :
    iter 123 1981017874 = 1 ∧ iter 207 17829160865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1981017874 ↔ P 17829160865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 206, value 2. -/
theorem cell9_meet : iter 206 1981017874 = iter 206 17829160865 := by
  decide +kernel
/-- Cell 10 at j = 3358: u = 163 + 3358*2048 = 6877347, B = 3961351954, arrivals 132/132. -/
theorem cell10_arrivals :
    iter 132 3961351954 = 1 ∧ iter 132 35652167585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3961351954 ↔ P 35652167585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 110, value 533. -/
theorem cell10_meet : iter 110 3961351954 = iter 110 35652167585 := by
  decide +kernel
/-- Cell 11 at j = 3358: u = 1187 + 3358*4096 = 13755555, B = 7923199762, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 7923199762 = 1 ∧ iter 114 71308797857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7923199762 ↔ P 71308797857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 141175163. -/
theorem cell11_meet : iter 28 7923199762 = iter 28 71308797857 := by
  decide +kernel
/-- Cell 12 at j = 3358: u = 7331 + 3358*8192 = 27516067, B = 15849254674, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 15849254674 = 1 ∧ iter 134 142643292065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15849254674 ↔ P 142643292065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 45, value 14136005. -/
theorem cell12_meet : iter 45 15849254674 = iter 45 142643292065 := by
  decide +kernel
/-- Cell 13 at j = 3358: u = 3235 + 3358*16384 = 55020707, B = 31691927314, arrivals 238/238. -/
theorem cell13_arrivals :
    iter 238 31691927314 = 1 ∧ iter 238 285227345825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31691927314 ↔ P 285227345825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 402007274. -/
theorem cell13_meet : iter 38 31691927314 = iter 38 285227345825 := by
  decide +kernel
/-- Cell 14 at j = 3358: u = 11427 + 3358*32768 = 110046371, B = 63386709778, arrivals 101/117. -/
theorem cell14_arrivals :
    iter 101 63386709778 = 1 ∧ iter 117 570480388001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63386709778 ↔ P 570480388001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 116, value 2. -/
theorem cell14_meet : iter 116 63386709778 = iter 116 570480388001 := by
  decide +kernel
/-- Cell 16 at j = 3358: u = 27811 + 3358*131072 = 440167587, B = 253536530194, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 253536530194 = 1 ∧ iter 141 2281828771745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253536530194 ↔ P 2281828771745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 37688348. -/
theorem cell16_meet : iter 46 253536530194 = iter 46 2281828771745 := by
  decide +kernel
/-- Cell 17 at j = 3358: u = 224419 + 3358*262144 = 880503971, B = 507170287378, arrivals 139/215. -/
theorem cell17_arrivals :
    iter 139 507170287378 = 1 ∧ iter 215 4564532586401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507170287378 ↔ P 4564532586401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 507170287378 = iter 214 4564532586401 := by
  decide +kernel
/-- Cell 18 at j = 3358: u = 93347 + 3358*524288 = 1760652451, B = 1014135811858, arrivals 205/140. -/
theorem cell18_arrivals :
    iter 205 1014135811858 = 1 ∧ iter 140 9127222306721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014135811858 ↔ P 9127222306721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1014135811858 ≠ iter k 9127222306721 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3358: u = 409824419 + 3358*452984832 = 1521532890275, B = 876402944798482, arrivals 210/229. -/
theorem cell28_arrivals :
    iter 210 876402944798482 = 1 ∧ iter 229 7887626503186337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876402944798482 ↔ P 7887626503186337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 876402944798482 ≠ iter k 7887626503186337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3358: [0, 3, 4, 5, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3868498 ≠ iter k 34816481 ∧
    iter k 30953746 ≠ iter k 278583713 ∧
    iter k 61905682 ≠ iter k 557151137 ∧
    iter k 123791122 ≠ iter k 1114120097 ∧
    iter k 1014135811858 ≠ iter k 9127222306721 ∧
    iter k 876402944798482 ≠ iter k 7887626503186337 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3358
