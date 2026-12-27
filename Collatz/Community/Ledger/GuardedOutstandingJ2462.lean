set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2462.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2462, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2462 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2462.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2462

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










/-- Cell 0 at j = 2462: u = 0 + 2462*2 = 4924, B = 2836306, arrivals 169/101. -/
theorem cell0_arrivals :
    iter 169 2836306 = 1 ∧ iter 101 25526753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2836306 ↔ P 25526753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2836306 = iter 168 25526753 := by
  decide +kernel
/-- Cell 1 at j = 2462: u = 1 + 2462*4 = 9849, B = 5673106, arrivals 216/140. -/
theorem cell1_arrivals :
    iter 216 5673106 = 1 ∧ iter 140 51057953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5673106 ↔ P 51057953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 215, value 2. -/
theorem cell1_meet : iter 215 5673106 = iter 215 51057953 := by
  decide +kernel
/-- Cell 2 at j = 2462: u = 7 + 2462*8 = 19703, B = 11349010, arrivals 179/160. -/
theorem cell2_arrivals :
    iter 179 11349010 = 1 ∧ iter 160 102141089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11349010 ↔ P 102141089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11349010 ≠ iter k 102141089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2462: u = 11 + 2462*16 = 39403, B = 22696210, arrivals 161/218. -/
theorem cell3_arrivals :
    iter 161 22696210 = 1 ∧ iter 218 204265889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22696210 ↔ P 204265889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22696210 ≠ iter k 204265889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2462: u = 19 + 2462*32 = 78803, B = 45390610, arrivals 78/219. -/
theorem cell4_arrivals :
    iter 78 45390610 = 1 ∧ iter 219 408515489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45390610 ↔ P 408515489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45390610 ≠ iter k 408515489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2462: u = 3 + 2462*64 = 157571, B = 90760978, arrivals 79/79. -/
theorem cell5_arrivals :
    iter 79 90760978 = 1 ∧ iter 79 816848801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90760978 ↔ P 816848801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 26984. -/
theorem cell5_meet : iter 45 90760978 = iter 45 816848801 := by
  decide +kernel
/-- Cell 6 at j = 2462: u = 99 + 2462*128 = 315235, B = 181575442, arrivals 183/183. -/
theorem cell6_arrivals :
    iter 183 181575442 = 1 ∧ iter 183 1634178977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181575442 ↔ P 1634178977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 46, value 59029958. -/
theorem cell6_meet : iter 46 181575442 = iter 46 1634178977 := by
  decide +kernel
/-- Cell 7 at j = 2462: u = 35 + 2462*256 = 630307, B = 363056914, arrivals 108/100. -/
theorem cell7_arrivals :
    iter 108 363056914 = 1 ∧ iter 100 3267512225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363056914 ↔ P 3267512225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 107, value 2. -/
theorem cell7_meet : iter 107 363056914 = iter 107 3267512225 := by
  decide +kernel
/-- Cell 8 at j = 2462: u = 419 + 2462*512 = 1260963, B = 726314770, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 726314770 = 1 ∧ iter 166 6536832929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 726314770 ↔ P 6536832929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 81802676. -/
theorem cell8_meet : iter 19 726314770 = iter 19 6536832929 := by
  decide +kernel
/-- Cell 9 at j = 2462: u = 675 + 2462*1024 = 2521763, B = 1452535570, arrivals 148/113. -/
theorem cell9_arrivals :
    iter 148 1452535570 = 1 ∧ iter 113 13072820129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1452535570 ↔ P 13072820129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1452535570 ≠ iter k 13072820129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2462: u = 163 + 2462*2048 = 5042339, B = 2904387346, arrivals 84/163. -/
theorem cell10_arrivals :
    iter 84 2904387346 = 1 ∧ iter 163 26139486113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2904387346 ↔ P 26139486113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2904387346 ≠ iter k 26139486113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2462: u = 1187 + 2462*4096 = 10085539, B = 5809270546, arrivals 85/85. -/
theorem cell11_arrivals :
    iter 85 5809270546 = 1 ∧ iter 85 52283434913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5809270546 ↔ P 52283434913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 69006188. -/
theorem cell11_meet : iter 27 5809270546 = iter 27 52283434913 := by
  decide +kernel
/-- Cell 12 at j = 2462: u = 7331 + 2462*8192 = 20176035, B = 11621396242, arrivals 189/151. -/
theorem cell12_arrivals :
    iter 189 11621396242 = 1 ∧ iter 151 104592566177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11621396242 ↔ P 104592566177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11621396242 = iter 188 104592566177 := by
  decide +kernel
/-- Cell 13 at j = 2462: u = 3235 + 2462*16384 = 40340643, B = 23236210450, arrivals 117/117. -/
theorem cell13_arrivals :
    iter 117 23236210450 = 1 ∧ iter 117 209125894049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23236210450 ↔ P 209125894049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 149384558. -/
theorem cell13_meet : iter 58 23236210450 = iter 58 209125894049 := by
  decide +kernel
/-- Cell 14 at j = 2462: u = 11427 + 2462*32768 = 80686243, B = 46475276050, arrivals 191/191. -/
theorem cell14_arrivals :
    iter 191 46475276050 = 1 ∧ iter 191 418277484449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46475276050 ↔ P 418277484449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 115, value 587. -/
theorem cell14_meet : iter 115 46475276050 = iter 115 418277484449 := by
  decide +kernel
/-- Cell 16 at j = 2462: u = 27811 + 2462*131072 = 322727075, B = 185890795282, arrivals 193/169. -/
theorem cell16_arrivals :
    iter 193 185890795282 = 1 ∧ iter 169 1673017157537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185890795282 ↔ P 1673017157537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 185890795282 = iter 192 1673017157537 := by
  decide +kernel
/-- Cell 17 at j = 2462: u = 224419 + 2462*262144 = 645622947, B = 371878817554, arrivals 194/170. -/
theorem cell17_arrivals :
    iter 194 371878817554 = 1 ∧ iter 170 3346909357985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371878817554 ↔ P 3346909357985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 371878817554 = iter 193 3346909357985 := by
  decide +kernel
/-- Cell 18 at j = 2462: u = 93347 + 2462*524288 = 1290890403, B = 743552872210, arrivals 233/195. -/
theorem cell18_arrivals :
    iter 233 743552872210 = 1 ∧ iter 195 6691975849889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743552872210 ↔ P 6691975849889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 743552872210 = iter 232 6691975849889 := by
  decide +kernel
/-- Cell 28 at j = 2462: u = 409824419 + 2462*452984832 = 1115658480803, B = 642619284942610, arrivals 200/219. -/
theorem cell28_arrivals :
    iter 200 642619284942610 = 1 ∧ iter 219 5783573564483489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642619284942610 ↔ P 5783573564483489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 642619284942610 ≠ iter k 5783573564483489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2462: [2, 3, 4, 9, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11349010 ≠ iter k 102141089 ∧
    iter k 22696210 ≠ iter k 204265889 ∧
    iter k 45390610 ≠ iter k 408515489 ∧
    iter k 1452535570 ≠ iter k 13072820129 ∧
    iter k 2904387346 ≠ iter k 26139486113 ∧
    iter k 642619284942610 ≠ iter k 5783573564483489 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2462
