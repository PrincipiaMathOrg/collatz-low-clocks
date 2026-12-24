set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2155.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2155, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2155 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2155.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2155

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










/-- Cell 0 at j = 2155: u = 0 + 2155*2 = 4310, B = 2482642, arrivals 134/115. -/
theorem cell0_arrivals :
    iter 134 2482642 = 1 ∧ iter 115 22343777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2482642 ↔ P 22343777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2482642 ≠ iter k 22343777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2155: u = 1 + 2155*4 = 8621, B = 4965778, arrivals 97/116. -/
theorem cell1_arrivals :
    iter 97 4965778 = 1 ∧ iter 116 44692001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4965778 ↔ P 44692001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4965778 ≠ iter k 44692001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2155: u = 7 + 2155*8 = 17247, B = 9934354, arrivals 63/163. -/
theorem cell2_arrivals :
    iter 63 9934354 = 1 ∧ iter 163 89409185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9934354 ↔ P 89409185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 9934354 = iter 162 89409185 := by
  decide +kernel
/-- Cell 3 at j = 2155: u = 11 + 2155*16 = 34491, B = 19866898, arrivals 137/126. -/
theorem cell3_arrivals :
    iter 137 19866898 = 1 ∧ iter 126 178802081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19866898 ↔ P 178802081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19866898 ≠ iter k 178802081 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2155: u = 19 + 2155*32 = 68979, B = 39731986, arrivals 100/184. -/
theorem cell4_arrivals :
    iter 100 39731986 = 1 ∧ iter 184 357587873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39731986 ↔ P 357587873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 183, value 2. -/
theorem cell4_meet : iter 183 39731986 = iter 183 357587873 := by
  decide +kernel
/-- Cell 5 at j = 2155: u = 3 + 2155*64 = 137923, B = 79443730, arrivals 196/166. -/
theorem cell5_arrivals :
    iter 196 79443730 = 1 ∧ iter 166 714993569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79443730 ↔ P 714993569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 195, value 2. -/
theorem cell5_meet : iter 195 79443730 = iter 195 714993569 := by
  decide +kernel
/-- Cell 6 at j = 2155: u = 99 + 2155*128 = 275939, B = 158940946, arrivals 205/129. -/
theorem cell6_arrivals :
    iter 205 158940946 = 1 ∧ iter 129 1430468513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158940946 ↔ P 1430468513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 204, value 2. -/
theorem cell6_meet : iter 204 158940946 = iter 204 1430468513 := by
  decide +kernel
/-- Cell 7 at j = 2155: u = 35 + 2155*256 = 551715, B = 317787922, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 317787922 = 1 ∧ iter 103 2860091297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317787922 ↔ P 2860091297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 161061797. -/
theorem cell7_meet : iter 20 317787922 = iter 20 2860091297 := by
  decide +kernel
/-- Cell 8 at j = 2155: u = 419 + 2155*512 = 1103779, B = 635776786, arrivals 104/169. -/
theorem cell8_arrivals :
    iter 104 635776786 = 1 ∧ iter 169 5721991073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635776786 ↔ P 5721991073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 635776786 ≠ iter k 5721991073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2155: u = 675 + 2155*1024 = 2207395, B = 1271459602, arrivals 208/105. -/
theorem cell9_arrivals :
    iter 208 1271459602 = 1 ∧ iter 105 11443136417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1271459602 ↔ P 11443136417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1271459602 ≠ iter k 11443136417 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2155: u = 163 + 2155*2048 = 4413603, B = 2542235410, arrivals 133/133. -/
theorem cell10_arrivals :
    iter 133 2542235410 = 1 ∧ iter 133 22880118689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2542235410 ↔ P 22880118689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 33, value 4246634. -/
theorem cell10_meet : iter 33 2542235410 = iter 33 22880118689 := by
  decide +kernel
/-- Cell 11 at j = 2155: u = 1187 + 2155*4096 = 8828067, B = 5084966674, arrivals 248/248. -/
theorem cell11_arrivals :
    iter 248 5084966674 = 1 ∧ iter 248 45764700065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5084966674 ↔ P 45764700065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 149, value 3161. -/
theorem cell11_meet : iter 149 5084966674 = iter 149 45764700065 := by
  decide +kernel
/-- Cell 12 at j = 2155: u = 7331 + 2155*8192 = 17661091, B = 10172788498, arrivals 73/173. -/
theorem cell12_arrivals :
    iter 73 10172788498 = 1 ∧ iter 173 91555096481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10172788498 ↔ P 91555096481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 10172788498 = iter 172 91555096481 := by
  decide +kernel
/-- Cell 13 at j = 2155: u = 3235 + 2155*16384 = 35310755, B = 20338994962, arrivals 212/128. -/
theorem cell13_arrivals :
    iter 212 20338994962 = 1 ∧ iter 128 183050954657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20338994962 ↔ P 183050954657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 211, value 2. -/
theorem cell13_meet : iter 211 20338994962 = iter 211 183050954657 := by
  decide +kernel
/-- Cell 14 at j = 2155: u = 11427 + 2155*32768 = 70626467, B = 40680845074, arrivals 110/278. -/
theorem cell14_arrivals :
    iter 110 40680845074 = 1 ∧ iter 278 366127605665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40680845074 ↔ P 366127605665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 277, value 2. -/
theorem cell14_meet : iter 277 40680845074 = iter 277 366127605665 := by
  decide +kernel
/-- Cell 16 at j = 2155: u = 27811 + 2155*131072 = 282487971, B = 162713071378, arrivals 177/112. -/
theorem cell16_arrivals :
    iter 177 162713071378 = 1 ∧ iter 112 1464417642401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162713071378 ↔ P 1464417642401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 162713071378 ≠ iter k 1464417642401 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2155: u = 224419 + 2155*262144 = 565144739, B = 325523369746, arrivals 178/254. -/
theorem cell17_arrivals :
    iter 178 325523369746 = 1 ∧ iter 254 2929710327713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325523369746 ↔ P 2929710327713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 253, value 2. -/
theorem cell17_meet : iter 253 325523369746 = iter 253 2929710327713 := by
  decide +kernel
/-- Cell 18 at j = 2155: u = 93347 + 2155*524288 = 1129933987, B = 650841976594, arrivals 190/347. -/
theorem cell18_arrivals :
    iter 190 650841976594 = 1 ∧ iter 347 5857577789345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650841976594 ↔ P 5857577789345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 650841976594 ≠ iter k 5857577789345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2155: u = 409824419 + 2155*452984832 = 976592137379, B = 562517071130386, arrivals 306/306. -/
theorem cell28_arrivals :
    iter 306 562517071130386 = 1 ∧ iter 306 5062653640173473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562517071130386 ↔ P 5062653640173473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 20904619358. -/
theorem cell28_meet : iter 48 562517071130386 = iter 48 5062653640173473 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2155: [0, 1, 3, 8, 9, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2482642 ≠ iter k 22343777 ∧
    iter k 4965778 ≠ iter k 44692001 ∧
    iter k 19866898 ≠ iter k 178802081 ∧
    iter k 635776786 ≠ iter k 5721991073 ∧
    iter k 1271459602 ≠ iter k 11443136417 ∧
    iter k 162713071378 ≠ iter k 1464417642401 ∧
    iter k 650841976594 ≠ iter k 5857577789345 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2155
