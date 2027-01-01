set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4036.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4036, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4036 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4036.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4036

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










/-- Cell 0 at j = 4036: u = 0 + 4036*2 = 8072, B = 4649554, arrivals 73/184. -/
theorem cell0_arrivals :
    iter 73 4649554 = 1 ∧ iter 184 41845985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4649554 ↔ P 41845985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4649554 ≠ iter k 41845985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4036: u = 1 + 4036*4 = 16145, B = 9299602, arrivals 109/147. -/
theorem cell1_arrivals :
    iter 109 9299602 = 1 ∧ iter 147 83696417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9299602 ↔ P 83696417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 9299602 = iter 146 83696417 := by
  decide +kernel
/-- Cell 2 at j = 4036: u = 7 + 4036*8 = 32295, B = 18602002, arrivals 110/167. -/
theorem cell2_arrivals :
    iter 110 18602002 = 1 ∧ iter 167 167418017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18602002 ↔ P 167418017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18602002 ≠ iter k 167418017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4036: u = 11 + 4036*16 = 64587, B = 37202194, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 37202194 = 1 ∧ iter 168 334819745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37202194 ↔ P 334819745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 3583523. -/
theorem cell3_meet : iter 43 37202194 = iter 43 334819745 := by
  decide +kernel
/-- Cell 4 at j = 4036: u = 19 + 4036*32 = 129171, B = 74402578, arrivals 66/131. -/
theorem cell4_arrivals :
    iter 66 74402578 = 1 ∧ iter 131 669623201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74402578 ↔ P 669623201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74402578 ≠ iter k 669623201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4036: u = 3 + 4036*64 = 258307, B = 148784914, arrivals 235/78. -/
theorem cell5_arrivals :
    iter 235 148784914 = 1 ∧ iter 78 1339064225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148784914 ↔ P 1339064225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148784914 ≠ iter k 1339064225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4036: u = 99 + 4036*128 = 516707, B = 297623314, arrivals 114/141. -/
theorem cell6_arrivals :
    iter 114 297623314 = 1 ∧ iter 141 2678609825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297623314 ↔ P 2678609825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 297623314 ≠ iter k 2678609825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4036: u = 35 + 4036*256 = 1033251, B = 595152658, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 595152658 = 1 ∧ iter 134 5356373921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595152658 ↔ P 5356373921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59582468. -/
theorem cell7_meet : iter 16 595152658 = iter 16 5356373921 := by
  decide +kernel
/-- Cell 8 at j = 4036: u = 419 + 4036*512 = 2066851, B = 1190506258, arrivals 181/143. -/
theorem cell8_arrivals :
    iter 181 1190506258 = 1 ∧ iter 143 10714556321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1190506258 ↔ P 10714556321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 1190506258 = iter 180 10714556321 := by
  decide +kernel
/-- Cell 9 at j = 4036: u = 675 + 4036*1024 = 4133539, B = 2380918546, arrivals 182/117. -/
theorem cell9_arrivals :
    iter 182 2380918546 = 1 ∧ iter 117 21428266913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2380918546 ↔ P 21428266913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2380918546 ≠ iter k 21428266913 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4036: u = 163 + 4036*2048 = 8265891, B = 4761153298, arrivals 137/145. -/
theorem cell10_arrivals :
    iter 137 4761153298 = 1 ∧ iter 145 42850379681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4761153298 ↔ P 42850379681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 4761153298 = iter 144 42850379681 := by
  decide +kernel
/-- Cell 11 at j = 4036: u = 1187 + 4036*4096 = 16532643, B = 9522802450, arrivals 184/157. -/
theorem cell11_arrivals :
    iter 184 9522802450 = 1 ∧ iter 157 85705222049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9522802450 ↔ P 85705222049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9522802450 ≠ iter k 85705222049 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4036: u = 7331 + 4036*8192 = 33070243, B = 19048460050, arrivals 147/177. -/
theorem cell12_arrivals :
    iter 147 19048460050 = 1 ∧ iter 177 171436140449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19048460050 ↔ P 171436140449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 176, value 2. -/
theorem cell12_meet : iter 176 19048460050 = iter 176 171436140449 := by
  decide +kernel
/-- Cell 13 at j = 4036: u = 3235 + 4036*16384 = 66129059, B = 38090338066, arrivals 148/224. -/
theorem cell13_arrivals :
    iter 148 38090338066 = 1 ∧ iter 224 342813042593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38090338066 ↔ P 342813042593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 38090338066 = iter 223 342813042593 := by
  decide +kernel
/-- Cell 14 at j = 4036: u = 11427 + 4036*32768 = 132263075, B = 76183531282, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 76183531282 = 1 ∧ iter 125 685651781537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76183531282 ↔ P 685651781537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 12093347. -/
theorem cell14_meet : iter 57 76183531282 = iter 57 685651781537 := by
  decide +kernel
/-- Cell 16 at j = 4036: u = 27811 + 4036*131072 = 529034403, B = 304723816210, arrivals 189/154. -/
theorem cell16_arrivals :
    iter 189 304723816210 = 1 ∧ iter 154 2742514345889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304723816210 ↔ P 2742514345889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 304723816210 ≠ iter k 2742514345889 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4036: u = 224419 + 4036*262144 = 1058237603, B = 609544859410, arrivals 125/152. -/
theorem cell17_arrivals :
    iter 125 609544859410 = 1 ∧ iter 152 5485903734689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609544859410 ↔ P 5485903734689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 609544859410 ≠ iter k 5485903734689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4036: u = 93347 + 4036*524288 = 2116119715, B = 1218884955922, arrivals 145/191. -/
theorem cell18_arrivals :
    iter 145 1218884955922 = 1 ∧ iter 191 10969964603297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218884955922 ↔ P 10969964603297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1218884955922 = iter 190 10969964603297 := by
  decide +kernel
/-- Cell 28 at j = 4036: u = 409824419 + 4036*452984832 = 1828656606371, B = 1053306205269778, arrivals 299/299. -/
theorem cell28_arrivals :
    iter 299 1053306205269778 = 1 ∧ iter 299 9479755847428001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053306205269778 ↔ P 9479755847428001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 83, value 1324082945. -/
theorem cell28_meet : iter 83 1053306205269778 = iter 83 9479755847428001 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4036: [0, 2, 4, 5, 6, 9, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4649554 ≠ iter k 41845985 ∧
    iter k 18602002 ≠ iter k 167418017 ∧
    iter k 74402578 ≠ iter k 669623201 ∧
    iter k 148784914 ≠ iter k 1339064225 ∧
    iter k 297623314 ≠ iter k 2678609825 ∧
    iter k 2380918546 ≠ iter k 21428266913 ∧
    iter k 9522802450 ≠ iter k 85705222049 ∧
    iter k 304723816210 ≠ iter k 2742514345889 ∧
    iter k 609544859410 ≠ iter k 5485903734689 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4036
