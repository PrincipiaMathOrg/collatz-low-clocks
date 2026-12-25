set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2411.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2411, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2411 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2411.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2411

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










/-- Cell 0 at j = 2411: u = 0 + 2411*2 = 4822, B = 2777554, arrivals 131/123. -/
theorem cell0_arrivals :
    iter 131 2777554 = 1 ∧ iter 123 24997985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2777554 ↔ P 24997985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 2777554 = iter 130 24997985 := by
  decide +kernel
/-- Cell 1 at j = 2411: u = 1 + 2411*4 = 9645, B = 5555602, arrivals 105/105. -/
theorem cell1_arrivals :
    iter 105 5555602 = 1 ∧ iter 105 50000417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5555602 ↔ P 50000417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 74243. -/
theorem cell1_meet : iter 30 5555602 = iter 30 50000417 := by
  decide +kernel
/-- Cell 2 at j = 2411: u = 7 + 2411*8 = 19295, B = 11114002, arrivals 133/152. -/
theorem cell2_arrivals :
    iter 133 11114002 = 1 ∧ iter 152 100026017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11114002 ↔ P 100026017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11114002 ≠ iter k 100026017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2411: u = 11 + 2411*16 = 38587, B = 22226194, arrivals 172/172. -/
theorem cell3_arrivals :
    iter 172 22226194 = 1 ∧ iter 172 200035745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22226194 ↔ P 200035745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 187958. -/
theorem cell3_meet : iter 37 22226194 = iter 37 200035745 := by
  decide +kernel
/-- Cell 4 at j = 2411: u = 19 + 2411*32 = 77171, B = 44450578, arrivals 154/143. -/
theorem cell4_arrivals :
    iter 154 44450578 = 1 ∧ iter 143 400055201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44450578 ↔ P 400055201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44450578 ≠ iter k 400055201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2411: u = 3 + 2411*64 = 154307, B = 88880914, arrivals 201/144. -/
theorem cell5_arrivals :
    iter 201 88880914 = 1 ∧ iter 144 799928225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88880914 ↔ P 799928225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 88880914 ≠ iter k 799928225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2411: u = 99 + 2411*128 = 308707, B = 177815314, arrivals 99/99. -/
theorem cell6_arrivals :
    iter 99 177815314 = 1 ∧ iter 99 1600337825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177815314 ↔ P 1600337825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 12673217. -/
theorem cell6_meet : iter 26 177815314 = iter 26 1600337825 := by
  decide +kernel
/-- Cell 7 at j = 2411: u = 35 + 2411*256 = 617251, B = 355536658, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 355536658 = 1 ∧ iter 146 3199829921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355536658 ↔ P 3199829921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 180193673. -/
theorem cell7_meet : iter 20 355536658 = iter 20 3199829921 := by
  decide +kernel
/-- Cell 8 at j = 2411: u = 419 + 2411*512 = 1234851, B = 711274258, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 711274258 = 1 ∧ iter 147 6401468321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711274258 ↔ P 6401468321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 28515260. -/
theorem cell8_meet : iter 30 711274258 = iter 30 6401468321 := by
  decide +kernel
/-- Cell 9 at j = 2411: u = 675 + 2411*1024 = 2469539, B = 1422454546, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 1422454546 = 1 ∧ iter 116 12802090913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1422454546 ↔ P 12802090913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 1806401. -/
theorem cell9_meet : iter 54 1422454546 = iter 54 12802090913 := by
  decide +kernel
/-- Cell 10 at j = 2411: u = 163 + 2411*2048 = 4937891, B = 2844225298, arrivals 133/217. -/
theorem cell10_arrivals :
    iter 133 2844225298 = 1 ∧ iter 217 25598027681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2844225298 ↔ P 25598027681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 216, value 2. -/
theorem cell10_meet : iter 216 2844225298 = iter 216 25598027681 := by
  decide +kernel
/-- Cell 11 at j = 2411: u = 1187 + 2411*4096 = 9876643, B = 5688946450, arrivals 291/207. -/
theorem cell11_arrivals :
    iter 291 5688946450 = 1 ∧ iter 207 51200518049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5688946450 ↔ P 51200518049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 290, value 2. -/
theorem cell11_meet : iter 290 5688946450 = iter 290 51200518049 := by
  decide +kernel
/-- Cell 12 at j = 2411: u = 7331 + 2411*8192 = 19758243, B = 11380748050, arrivals 119/292. -/
theorem cell12_arrivals :
    iter 119 11380748050 = 1 ∧ iter 292 102426732449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11380748050 ↔ P 102426732449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11380748050 ≠ iter k 102426732449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2411: u = 3235 + 2411*16384 = 39505059, B = 22754914066, arrivals 152/136. -/
theorem cell13_arrivals :
    iter 152 22754914066 = 1 ∧ iter 136 204794226593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22754914066 ↔ P 204794226593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 2. -/
theorem cell13_meet : iter 151 22754914066 = iter 151 204794226593 := by
  decide +kernel
/-- Cell 14 at j = 2411: u = 11427 + 2411*32768 = 79015075, B = 45512683282, arrivals 191/137. -/
theorem cell14_arrivals :
    iter 191 45512683282 = 1 ∧ iter 137 409614149537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45512683282 ↔ P 409614149537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 45512683282 = iter 190 409614149537 := by
  decide +kernel
/-- Cell 16 at j = 2411: u = 27811 + 2411*131072 = 316042403, B = 182040424210, arrivals 212/193. -/
theorem cell16_arrivals :
    iter 212 182040424210 = 1 ∧ iter 193 1638363817889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182040424210 ↔ P 1638363817889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 182040424210 ≠ iter k 1638363817889 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2411: u = 224419 + 2411*262144 = 632253603, B = 364178075410, arrivals 251/259. -/
theorem cell17_arrivals :
    iter 251 364178075410 = 1 ∧ iter 259 3277602678689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364178075410 ↔ P 3277602678689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 258, value 2. -/
theorem cell17_meet : iter 258 364178075410 = iter 258 3277602678689 := by
  decide +kernel
/-- Cell 18 at j = 2411: u = 93347 + 2411*524288 = 1264151715, B = 728151387922, arrivals 141/157. -/
theorem cell18_arrivals :
    iter 141 728151387922 = 1 ∧ iter 157 6553362491297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 728151387922 ↔ P 6553362491297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 156, value 2. -/
theorem cell18_meet : iter 156 728151387922 = iter 156 6553362491297 := by
  decide +kernel
/-- Cell 28 at j = 2411: u = 409824419 + 2411*452984832 = 1092556254371, B = 629312402517778, arrivals 303/303. -/
theorem cell28_arrivals :
    iter 303 629312402517778 = 1 ∧ iter 303 5663811622660001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629312402517778 ↔ P 5663811622660001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 122, value 45156953. -/
theorem cell28_meet : iter 122 629312402517778 = iter 122 5663811622660001 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2411: [2, 4, 5, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11114002 ≠ iter k 100026017 ∧
    iter k 44450578 ≠ iter k 400055201 ∧
    iter k 88880914 ≠ iter k 799928225 ∧
    iter k 11380748050 ≠ iter k 102426732449 ∧
    iter k 182040424210 ≠ iter k 1638363817889 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2411
