set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3949.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3949, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3949 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3949.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3949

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










/-- Cell 0 at j = 3949: u = 0 + 3949*2 = 7898, B = 4549330, arrivals 62/92. -/
theorem cell0_arrivals :
    iter 62 4549330 = 1 ∧ iter 92 40943969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4549330 ↔ P 40943969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 2. -/
theorem cell0_meet : iter 91 4549330 = iter 91 40943969 := by
  decide +kernel
/-- Cell 1 at j = 3949: u = 1 + 3949*4 = 15797, B = 9099154, arrivals 185/185. -/
theorem cell1_arrivals :
    iter 185 9099154 = 1 ∧ iter 185 81892385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9099154 ↔ P 81892385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 2077589. -/
theorem cell1_meet : iter 37 9099154 = iter 37 81892385 := by
  decide +kernel
/-- Cell 2 at j = 3949: u = 7 + 3949*8 = 31599, B = 18201106, arrivals 83/83. -/
theorem cell2_arrivals :
    iter 83 18201106 = 1 ∧ iter 83 163809953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18201106 ↔ P 163809953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 32, value 182423. -/
theorem cell2_meet : iter 32 18201106 = iter 32 163809953 := by
  decide +kernel
/-- Cell 3 at j = 3949: u = 11 + 3949*16 = 63195, B = 36400402, arrivals 168/92. -/
theorem cell3_arrivals :
    iter 168 36400402 = 1 ∧ iter 92 327603617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36400402 ↔ P 327603617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 36400402 = iter 167 327603617 := by
  decide +kernel
/-- Cell 4 at j = 3949: u = 19 + 3949*32 = 126387, B = 72798994, arrivals 85/142. -/
theorem cell4_arrivals :
    iter 85 72798994 = 1 ∧ iter 142 655190945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72798994 ↔ P 655190945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72798994 ≠ iter k 655190945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3949: u = 3 + 3949*64 = 252739, B = 145577746, arrivals 170/178. -/
theorem cell5_arrivals :
    iter 170 145577746 = 1 ∧ iter 178 1310199713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145577746 ↔ P 1310199713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 145577746 = iter 177 1310199713 := by
  decide +kernel
/-- Cell 6 at j = 3949: u = 99 + 3949*128 = 505571, B = 291208978, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 291208978 = 1 ∧ iter 152 2620880801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291208978 ↔ P 2620880801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 15566240. -/
theorem cell6_meet : iter 28 291208978 = iter 28 2620880801 := by
  decide +kernel
/-- Cell 7 at j = 3949: u = 35 + 3949*256 = 1010979, B = 582323986, arrivals 172/191. -/
theorem cell7_arrivals :
    iter 172 582323986 = 1 ∧ iter 191 5240915873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582323986 ↔ P 5240915873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 582323986 ≠ iter k 5240915873 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3949: u = 419 + 3949*512 = 2022307, B = 1164848914, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 1164848914 = 1 ∧ iter 149 10483640225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164848914 ↔ P 10483640225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 112, value 28532. -/
theorem cell8_meet : iter 112 1164848914 = iter 112 10483640225 := by
  decide +kernel
/-- Cell 9 at j = 3949: u = 675 + 3949*1024 = 4044451, B = 2329603858, arrivals 147/193. -/
theorem cell9_arrivals :
    iter 147 2329603858 = 1 ∧ iter 193 20966434721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2329603858 ↔ P 20966434721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2329603858 = iter 192 20966434721 := by
  decide +kernel
/-- Cell 10 at j = 3949: u = 163 + 3949*2048 = 8087715, B = 4658523922, arrivals 175/175. -/
theorem cell10_arrivals :
    iter 175 4658523922 = 1 ∧ iter 175 41926715297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4658523922 ↔ P 41926715297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 47. -/
theorem cell10_meet : iter 109 4658523922 = iter 109 41926715297 := by
  decide +kernel
/-- Cell 11 at j = 3949: u = 1187 + 3949*4096 = 16176291, B = 9317543698, arrivals 195/168. -/
theorem cell11_arrivals :
    iter 195 9317543698 = 1 ∧ iter 168 83857893281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9317543698 ↔ P 83857893281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9317543698 ≠ iter k 83857893281 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3949: u = 7331 + 3949*8192 = 32357539, B = 18637942546, arrivals 169/204. -/
theorem cell12_arrivals :
    iter 169 18637942546 = 1 ∧ iter 204 167741482913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18637942546 ↔ P 167741482913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18637942546 ≠ iter k 167741482913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3949: u = 3235 + 3949*16384 = 64703651, B = 37269303058, arrivals 105/105. -/
theorem cell13_arrivals :
    iter 105 37269303058 = 1 ∧ iter 105 335423727521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37269303058 ↔ P 335423727521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 74, value 32906. -/
theorem cell13_meet : iter 74 37269303058 = iter 74 335423727521 := by
  decide +kernel
/-- Cell 14 at j = 3949: u = 11427 + 3949*32768 = 129412259, B = 74541461266, arrivals 171/179. -/
theorem cell14_arrivals :
    iter 171 74541461266 = 1 ∧ iter 179 670873151393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74541461266 ↔ P 670873151393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 74541461266 = iter 178 670873151393 := by
  decide +kernel
/-- Cell 16 at j = 3949: u = 27811 + 3949*131072 = 517631139, B = 298155536146, arrivals 181/108. -/
theorem cell16_arrivals :
    iter 181 298155536146 = 1 ∧ iter 108 2683399825313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298155536146 ↔ P 2683399825313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 298155536146 ≠ iter k 2683399825313 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3949: u = 224419 + 3949*262144 = 1035431075, B = 596408299282, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 596408299282 = 1 ∧ iter 174 5367674693537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596408299282 ↔ P 5367674693537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 50, value 16623083. -/
theorem cell17_meet : iter 50 596408299282 = iter 50 5367674693537 := by
  decide +kernel
/-- Cell 18 at j = 3949: u = 93347 + 3949*524288 = 2070506659, B = 1192611835666, arrivals 175/183. -/
theorem cell18_arrivals :
    iter 175 1192611835666 = 1 ∧ iter 183 10733506520993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192611835666 ↔ P 10733506520993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1192611835666 = iter 182 10733506520993 := by
  decide +kernel
/-- Cell 28 at j = 3949: u = 409824419 + 3949*452984832 = 1789246925987, B = 1030606229368594, arrivals 188/272. -/
theorem cell28_arrivals :
    iter 188 1030606229368594 = 1 ∧ iter 272 9275456064317345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030606229368594 ↔ P 9275456064317345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 1030606229368594 = iter 271 9275456064317345 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3949: [4, 7, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 72798994 ≠ iter k 655190945 ∧
    iter k 582323986 ≠ iter k 5240915873 ∧
    iter k 9317543698 ≠ iter k 83857893281 ∧
    iter k 18637942546 ≠ iter k 167741482913 ∧
    iter k 298155536146 ≠ iter k 2683399825313 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3949
