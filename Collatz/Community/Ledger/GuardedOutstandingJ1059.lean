set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1059.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1059, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1059 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1059.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1059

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










/-- Cell 0 at j = 1059: u = 0 + 1059*2 = 2118, B = 1220050, arrivals 141/141. -/
theorem cell0_arrivals :
    iter 141 1220050 = 1 ∧ iter 141 10980449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220050 ↔ P 10980449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 32609. -/
theorem cell0_meet : iter 29 1220050 = iter 29 10980449 := by
  decide +kernel
/-- Cell 1 at j = 1059: u = 1 + 1059*4 = 4237, B = 2440594, arrivals 96/77. -/
theorem cell1_arrivals :
    iter 96 2440594 = 1 ∧ iter 77 21965345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2440594 ↔ P 21965345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2440594 ≠ iter k 21965345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1059: u = 7 + 1059*8 = 8479, B = 4883986, arrivals 143/116. -/
theorem cell2_arrivals :
    iter 143 4883986 = 1 ∧ iter 116 43955873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4883986 ↔ P 43955873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4883986 ≠ iter k 43955873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1059: u = 11 + 1059*16 = 16955, B = 9766162, arrivals 117/117. -/
theorem cell3_arrivals :
    iter 117 9766162 = 1 ∧ iter 117 87895457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9766162 ↔ P 87895457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 99, value 101. -/
theorem cell3_meet : iter 99 9766162 = iter 99 87895457 := by
  decide +kernel
/-- Cell 4 at j = 1059: u = 19 + 1059*32 = 33907, B = 19530514, arrivals 80/145. -/
theorem cell4_arrivals :
    iter 80 19530514 = 1 ∧ iter 145 175774625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19530514 ↔ P 175774625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19530514 ≠ iter k 175774625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1059: u = 3 + 1059*64 = 67779, B = 39040786, arrivals 138/138. -/
theorem cell5_arrivals :
    iter 138 39040786 = 1 ∧ iter 138 351367073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39040786 ↔ P 351367073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 20. -/
theorem cell5_meet : iter 132 39040786 = iter 132 351367073 := by
  decide +kernel
/-- Cell 6 at j = 1059: u = 99 + 1059*128 = 135651, B = 78135058, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 78135058 = 1 ∧ iter 177 703215521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78135058 ↔ P 703215521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 58, value 502328. -/
theorem cell6_meet : iter 58 78135058 = iter 58 703215521 := by
  decide +kernel
/-- Cell 7 at j = 1059: u = 35 + 1059*256 = 271139, B = 156176146, arrivals 167/140. -/
theorem cell7_arrivals :
    iter 167 156176146 = 1 ∧ iter 140 1405585313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156176146 ↔ P 1405585313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 156176146 ≠ iter k 1405585313 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1059: u = 419 + 1059*512 = 542627, B = 312553234, arrivals 160/152. -/
theorem cell8_arrivals :
    iter 160 312553234 = 1 ∧ iter 152 2812979105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312553234 ↔ P 2812979105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 312553234 = iter 159 2812979105 := by
  decide +kernel
/-- Cell 9 at j = 1059: u = 675 + 1059*1024 = 1085091, B = 625012498, arrivals 153/150. -/
theorem cell9_arrivals :
    iter 153 625012498 = 1 ∧ iter 150 5625112481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625012498 ↔ P 5625112481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 625012498 ≠ iter k 5625112481 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1059: u = 163 + 1059*2048 = 2168995, B = 1249341202, arrivals 162/162. -/
theorem cell10_arrivals :
    iter 162 1249341202 = 1 ∧ iter 162 11244070817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1249341202 ↔ P 11244070817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 156, value 20. -/
theorem cell10_meet : iter 156 1249341202 = iter 156 11244070817 := by
  decide +kernel
/-- Cell 11 at j = 1059: u = 1187 + 1059*4096 = 4338851, B = 2499178258, arrivals 228/228. -/
theorem cell11_arrivals :
    iter 228 2499178258 = 1 ∧ iter 228 22492604321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2499178258 ↔ P 22492604321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 91, value 2173961. -/
theorem cell11_meet : iter 91 2499178258 = iter 91 22492604321 := by
  decide +kernel
/-- Cell 12 at j = 1059: u = 7331 + 1059*8192 = 8682659, B = 5001211666, arrivals 145/183. -/
theorem cell12_arrivals :
    iter 145 5001211666 = 1 ∧ iter 183 45010904993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5001211666 ↔ P 45010904993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 5001211666 = iter 182 45010904993 := by
  decide +kernel
/-- Cell 13 at j = 1059: u = 3235 + 1059*16384 = 17353891, B = 9995841298, arrivals 184/173. -/
theorem cell13_arrivals :
    iter 184 9995841298 = 1 ∧ iter 173 89962571681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9995841298 ↔ P 89962571681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9995841298 ≠ iter k 89962571681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1059: u = 11427 + 1059*32768 = 34712739, B = 19994537746, arrivals 166/128. -/
theorem cell14_arrivals :
    iter 166 19994537746 = 1 ∧ iter 128 179950839713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19994537746 ↔ P 179950839713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 19994537746 = iter 165 179950839713 := by
  decide +kernel
/-- Cell 16 at j = 1059: u = 27811 + 1059*131072 = 138833059, B = 79967842066, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 79967842066 = 1 ∧ iter 176 719710578593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79967842066 ↔ P 719710578593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 237477143. -/
theorem cell16_meet : iter 29 79967842066 = iter 29 719710578593 := by
  decide +kernel
/-- Cell 17 at j = 1059: u = 224419 + 1059*262144 = 277834915, B = 160032911122, arrivals 96/188. -/
theorem cell17_arrivals :
    iter 96 160032911122 = 1 ∧ iter 188 1440296200097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160032911122 ↔ P 1440296200097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 160032911122 = iter 187 1440296200097 := by
  decide +kernel
/-- Cell 18 at j = 1059: u = 93347 + 1059*524288 = 555314339, B = 319861059346, arrivals 178/178. -/
theorem cell18_arrivals :
    iter 178 319861059346 = 1 ∧ iter 178 2878749534113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319861059346 ↔ P 2878749534113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 127, value 2153. -/
theorem cell18_meet : iter 127 319861059346 = iter 127 2878749534113 := by
  decide +kernel
/-- Cell 28 at j = 1059: u = 409824419 + 1059*452984832 = 480120761507, B = 276549558628114, arrivals 278/278. -/
theorem cell28_arrivals :
    iter 278 276549558628114 = 1 ∧ iter 278 2488946027653025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276549558628114 ↔ P 2488946027653025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 23123951246. -/
theorem cell28_meet : iter 50 276549558628114 = iter 50 2488946027653025 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1059: [1, 2, 4, 7, 9, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2440594 ≠ iter k 21965345 ∧
    iter k 4883986 ≠ iter k 43955873 ∧
    iter k 19530514 ≠ iter k 175774625 ∧
    iter k 156176146 ≠ iter k 1405585313 ∧
    iter k 625012498 ≠ iter k 5625112481 ∧
    iter k 9995841298 ≠ iter k 89962571681 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1059
