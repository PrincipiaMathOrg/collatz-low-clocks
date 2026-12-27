set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1889.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1889, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1889 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1889.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1889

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










/-- Cell 0 at j = 1889: u = 0 + 1889*2 = 3778, B = 2176210, arrivals 118/83. -/
theorem cell0_arrivals :
    iter 118 2176210 = 1 ∧ iter 83 19585889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2176210 ↔ P 19585889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2176210 ≠ iter k 19585889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1889: u = 1 + 1889*4 = 7557, B = 4352914, arrivals 54/146. -/
theorem cell1_arrivals :
    iter 54 4352914 = 1 ∧ iter 146 39176225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4352914 ↔ P 39176225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4352914 = iter 145 39176225 := by
  decide +kernel
/-- Cell 2 at j = 1889: u = 7 + 1889*8 = 15119, B = 8708626, arrivals 139/139. -/
theorem cell2_arrivals :
    iter 139 8708626 = 1 ∧ iter 139 78377633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8708626 ↔ P 78377633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 20. -/
theorem cell2_meet : iter 133 8708626 = iter 133 78377633 := by
  decide +kernel
/-- Cell 3 at j = 1889: u = 11 + 1889*16 = 30235, B = 17415442, arrivals 86/121. -/
theorem cell3_arrivals :
    iter 86 17415442 = 1 ∧ iter 121 156738977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17415442 ↔ P 156738977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17415442 ≠ iter k 156738977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1889: u = 19 + 1889*32 = 60467, B = 34829074, arrivals 141/122. -/
theorem cell4_arrivals :
    iter 141 34829074 = 1 ∧ iter 122 313461665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34829074 ↔ P 313461665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34829074 ≠ iter k 313461665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1889: u = 3 + 1889*64 = 120899, B = 69637906, arrivals 188/77. -/
theorem cell5_arrivals :
    iter 188 69637906 = 1 ∧ iter 77 626741153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69637906 ↔ P 626741153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 69637906 ≠ iter k 626741153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1889: u = 99 + 1889*128 = 241891, B = 139329298, arrivals 89/78. -/
theorem cell6_arrivals :
    iter 89 139329298 = 1 ∧ iter 78 1253963681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139329298 ↔ P 1253963681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 139329298 ≠ iter k 1253963681 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1889: u = 35 + 1889*256 = 483619, B = 278564626, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 278564626 = 1 ∧ iter 87 2507081633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278564626 ↔ P 2507081633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 41831876. -/
theorem cell7_meet : iter 17 278564626 = iter 17 2507081633 := by
  decide +kernel
/-- Cell 8 at j = 1889: u = 419 + 1889*512 = 967587, B = 557330194, arrivals 164/153. -/
theorem cell8_arrivals :
    iter 164 557330194 = 1 ∧ iter 153 5015971745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557330194 ↔ P 5015971745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 557330194 ≠ iter k 5015971745 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1889: u = 675 + 1889*1024 = 1935011, B = 1114566418, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1114566418 = 1 ∧ iter 127 10031097761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114566418 ↔ P 10031097761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 70610798. -/
theorem cell9_meet : iter 23 1114566418 = iter 23 10031097761 := by
  decide +kernel
/-- Cell 10 at j = 1889: u = 163 + 1889*2048 = 3868835, B = 2228449042, arrivals 128/109. -/
theorem cell10_arrivals :
    iter 128 2228449042 = 1 ∧ iter 109 20056041377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2228449042 ↔ P 20056041377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2228449042 ≠ iter k 20056041377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1889: u = 1187 + 1889*4096 = 7738531, B = 4457393938, arrivals 156/110. -/
theorem cell11_arrivals :
    iter 156 4457393938 = 1 ∧ iter 110 40116545441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4457393938 ↔ P 40116545441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 4457393938 = iter 155 40116545441 := by
  decide +kernel
/-- Cell 12 at j = 1889: u = 7331 + 1889*8192 = 15482019, B = 8917643026, arrivals 130/233. -/
theorem cell12_arrivals :
    iter 130 8917643026 = 1 ∧ iter 233 80258787233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8917643026 ↔ P 80258787233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8917643026 ≠ iter k 80258787233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1889: u = 3235 + 1889*16384 = 30952611, B = 17828704018, arrivals 188/196. -/
theorem cell13_arrivals :
    iter 188 17828704018 = 1 ∧ iter 196 160458336161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17828704018 ↔ P 160458336161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 17828704018 = iter 195 160458336161 := by
  decide +kernel
/-- Cell 14 at j = 1889: u = 11427 + 1889*32768 = 61910179, B = 35660263186, arrivals 113/181. -/
theorem cell14_arrivals :
    iter 113 35660263186 = 1 ∧ iter 181 320942368673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35660263186 ↔ P 320942368673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 35660263186 = iter 180 320942368673 := by
  decide +kernel
/-- Cell 16 at j = 1889: u = 27811 + 1889*131072 = 247622819, B = 142630743826, arrivals 191/191. -/
theorem cell16_arrivals :
    iter 191 142630743826 = 1 ∧ iter 191 1283676694433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142630743826 ↔ P 1283676694433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 4472327. -/
theorem cell16_meet : iter 53 142630743826 = iter 53 1283676694433 := by
  decide +kernel
/-- Cell 17 at j = 1889: u = 224419 + 1889*262144 = 495414435, B = 285358714642, arrivals 100/303. -/
theorem cell17_arrivals :
    iter 100 285358714642 = 1 ∧ iter 303 2568228431777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285358714642 ↔ P 2568228431777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 285358714642 ≠ iter k 2568228431777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1889: u = 93347 + 1889*524288 = 990473379, B = 570512666386, arrivals 201/201. -/
theorem cell18_arrivals :
    iter 201 570512666386 = 1 ∧ iter 201 5134613997473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570512666386 ↔ P 5134613997473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 251849. -/
theorem cell18_meet : iter 75 570512666386 = iter 75 5134613997473 := by
  decide +kernel
/-- Cell 28 at j = 1889: u = 409824419 + 1889*452984832 = 856098172067, B = 493112547110674, arrivals 244/206. -/
theorem cell28_arrivals :
    iter 244 493112547110674 = 1 ∧ iter 206 4438012923996065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493112547110674 ↔ P 4438012923996065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 493112547110674 = iter 243 4438012923996065 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1889: [0, 3, 4, 5, 6, 8, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2176210 ≠ iter k 19585889 ∧
    iter k 17415442 ≠ iter k 156738977 ∧
    iter k 34829074 ≠ iter k 313461665 ∧
    iter k 69637906 ≠ iter k 626741153 ∧
    iter k 139329298 ≠ iter k 1253963681 ∧
    iter k 557330194 ≠ iter k 5015971745 ∧
    iter k 2228449042 ≠ iter k 20056041377 ∧
    iter k 8917643026 ≠ iter k 80258787233 ∧
    iter k 285358714642 ≠ iter k 2568228431777 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1889
