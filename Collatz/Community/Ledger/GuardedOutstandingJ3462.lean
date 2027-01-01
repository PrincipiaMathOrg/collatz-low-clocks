set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3462.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3462, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3462 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3462.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3462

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










/-- Cell 0 at j = 3462: u = 0 + 3462*2 = 6924, B = 3988306, arrivals 65/168. -/
theorem cell0_arrivals :
    iter 65 3988306 = 1 ∧ iter 168 35894753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3988306 ↔ P 35894753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3988306 ≠ iter k 35894753 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3462: u = 1 + 3462*4 = 13849, B = 7977106, arrivals 104/142. -/
theorem cell1_arrivals :
    iter 104 7977106 = 1 ∧ iter 142 71793953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7977106 ↔ P 71793953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 7977106 = iter 141 71793953 := by
  decide +kernel
/-- Cell 2 at j = 3462: u = 7 + 3462*8 = 27703, B = 15957010, arrivals 59/216. -/
theorem cell2_arrivals :
    iter 59 15957010 = 1 ∧ iter 216 143613089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15957010 ↔ P 143613089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15957010 ≠ iter k 143613089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3462: u = 11 + 3462*16 = 55403, B = 31912210, arrivals 98/98. -/
theorem cell3_arrivals :
    iter 98 31912210 = 1 ∧ iter 98 287209889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31912210 ↔ P 287209889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 92, value 20. -/
theorem cell3_meet : iter 92 31912210 = iter 92 287209889 := by
  decide +kernel
/-- Cell 4 at j = 3462: u = 19 + 3462*32 = 110803, B = 63822610, arrivals 88/107. -/
theorem cell4_arrivals :
    iter 88 63822610 = 1 ∧ iter 107 574403489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63822610 ↔ P 574403489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63822610 ≠ iter k 574403489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3462: u = 3 + 3462*64 = 221571, B = 127624978, arrivals 173/89. -/
theorem cell5_arrivals :
    iter 173 127624978 = 1 ∧ iter 89 1148624801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127624978 ↔ P 1148624801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 127624978 = iter 172 1148624801 := by
  decide +kernel
/-- Cell 6 at j = 3462: u = 99 + 3462*128 = 443235, B = 255303442, arrivals 85/155. -/
theorem cell6_arrivals :
    iter 85 255303442 = 1 ∧ iter 155 2297730977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255303442 ↔ P 2297730977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 255303442 = iter 154 2297730977 := by
  decide +kernel
/-- Cell 7 at j = 3462: u = 35 + 3462*256 = 886307, B = 510512914, arrivals 175/91. -/
theorem cell7_arrivals :
    iter 175 510512914 = 1 ∧ iter 91 4594616225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510512914 ↔ P 4594616225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 174, value 2. -/
theorem cell7_meet : iter 174 510512914 = iter 174 4594616225 := by
  decide +kernel
/-- Cell 8 at j = 3462: u = 419 + 3462*512 = 1772963, B = 1021226770, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1021226770 = 1 ∧ iter 195 9191040929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021226770 ↔ P 9191040929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 16174370. -/
theorem cell8_meet : iter 25 1021226770 = iter 25 9191040929 := by
  decide +kernel
/-- Cell 9 at j = 3462: u = 675 + 3462*1024 = 3545763, B = 2042359570, arrivals 169/177. -/
theorem cell9_arrivals :
    iter 169 2042359570 = 1 ∧ iter 177 18381236129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2042359570 ↔ P 18381236129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2042359570 = iter 176 18381236129 := by
  decide +kernel
/-- Cell 10 at j = 3462: u = 163 + 3462*2048 = 7090339, B = 4084035346, arrivals 178/216. -/
theorem cell10_arrivals :
    iter 178 4084035346 = 1 ∧ iter 216 36756318113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4084035346 ↔ P 36756318113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 4084035346 = iter 215 36756318113 := by
  decide +kernel
/-- Cell 11 at j = 3462: u = 1187 + 3462*4096 = 14181539, B = 8168566546, arrivals 160/95. -/
theorem cell11_arrivals :
    iter 160 8168566546 = 1 ∧ iter 95 73517098913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8168566546 ↔ P 73517098913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8168566546 ≠ iter k 73517098913 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3462: u = 7331 + 3462*8192 = 28368035, B = 16339988242, arrivals 91/264. -/
theorem cell12_arrivals :
    iter 91 16339988242 = 1 ∧ iter 264 147059894177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16339988242 ↔ P 147059894177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16339988242 ≠ iter k 147059894177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3462: u = 3235 + 3462*16384 = 56724643, B = 32673394450, arrivals 124/227. -/
theorem cell13_arrivals :
    iter 124 32673394450 = 1 ∧ iter 227 294060550049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32673394450 ↔ P 294060550049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32673394450 ≠ iter k 294060550049 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3462: u = 11427 + 3462*32768 = 113454243, B = 65349644050, arrivals 182/177. -/
theorem cell14_arrivals :
    iter 182 65349644050 = 1 ∧ iter 177 588146796449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65349644050 ↔ P 588146796449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65349644050 ≠ iter k 588146796449 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3462: u = 27811 + 3462*131072 = 453799075, B = 261388267282, arrivals 222/179. -/
theorem cell16_arrivals :
    iter 222 261388267282 = 1 ∧ iter 179 2352494405537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261388267282 ↔ P 2352494405537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 261388267282 ≠ iter k 2352494405537 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3462: u = 224419 + 3462*262144 = 907766947, B = 522873761554, arrivals 204/196. -/
theorem cell17_arrivals :
    iter 204 522873761554 = 1 ∧ iter 196 4705863853985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522873761554 ↔ P 4705863853985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 522873761554 = iter 203 4705863853985 := by
  decide +kernel
/-- Cell 18 at j = 3462: u = 93347 + 3462*524288 = 1815178403, B = 1045542760210, arrivals 205/159. -/
theorem cell18_arrivals :
    iter 205 1045542760210 = 1 ∧ iter 159 9409884841889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045542760210 ↔ P 9409884841889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1045542760210 = iter 204 9409884841889 := by
  decide +kernel
/-- Cell 28 at j = 3462: u = 409824419 + 3462*452984832 = 1568643312803, B = 903538548174610, arrivals 229/248. -/
theorem cell28_arrivals :
    iter 229 903538548174610 = 1 ∧ iter 248 8131846933571489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903538548174610 ↔ P 8131846933571489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 903538548174610 ≠ iter k 8131846933571489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3462: [0, 2, 4, 11, 12, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3988306 ≠ iter k 35894753 ∧
    iter k 15957010 ≠ iter k 143613089 ∧
    iter k 63822610 ≠ iter k 574403489 ∧
    iter k 8168566546 ≠ iter k 73517098913 ∧
    iter k 16339988242 ≠ iter k 147059894177 ∧
    iter k 32673394450 ≠ iter k 294060550049 ∧
    iter k 65349644050 ≠ iter k 588146796449 ∧
    iter k 261388267282 ≠ iter k 2352494405537 ∧
    iter k 903538548174610 ≠ iter k 8131846933571489 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3462
