set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3961.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3961, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3961 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3961.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3961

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










/-- Cell 0 at j = 3961: u = 0 + 3961*2 = 7922, B = 4563154, arrivals 184/92. -/
theorem cell0_arrivals :
    iter 184 4563154 = 1 ∧ iter 92 41068385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4563154 ↔ P 41068385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4563154 = iter 183 41068385 := by
  decide +kernel
/-- Cell 1 at j = 3961: u = 1 + 3961*4 = 15845, B = 9126802, arrivals 112/142. -/
theorem cell1_arrivals :
    iter 112 9126802 = 1 ∧ iter 142 82141217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9126802 ↔ P 82141217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 9126802 = iter 141 82141217 := by
  decide +kernel
/-- Cell 2 at j = 3961: u = 7 + 3961*8 = 31695, B = 18256402, arrivals 91/175. -/
theorem cell2_arrivals :
    iter 91 18256402 = 1 ∧ iter 175 164307617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18256402 ↔ P 164307617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 18256402 = iter 174 164307617 := by
  decide +kernel
/-- Cell 3 at j = 3961: u = 11 + 3961*16 = 63387, B = 36510994, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 36510994 = 1 ∧ iter 168 328598945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36510994 ↔ P 328598945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 19760489. -/
theorem cell3_meet : iter 31 36510994 = iter 31 328598945 := by
  decide +kernel
/-- Cell 4 at j = 3961: u = 19 + 3961*32 = 126771, B = 73020178, arrivals 115/115. -/
theorem cell4_arrivals :
    iter 115 73020178 = 1 ∧ iter 115 657181601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73020178 ↔ P 657181601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 497. -/
theorem cell4_meet : iter 98 73020178 = iter 98 657181601 := by
  decide +kernel
/-- Cell 5 at j = 3961: u = 3 + 3961*64 = 253507, B = 146020114, arrivals 151/116. -/
theorem cell5_arrivals :
    iter 151 146020114 = 1 ∧ iter 116 1314181025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146020114 ↔ P 1314181025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 146020114 ≠ iter k 1314181025 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3961: u = 99 + 3961*128 = 507107, B = 292093714, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 292093714 = 1 ∧ iter 152 2628843425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292093714 ↔ P 2628843425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 32897648. -/
theorem cell6_meet : iter 19 292093714 = iter 19 2628843425 := by
  decide +kernel
/-- Cell 7 at j = 3961: u = 35 + 3961*256 = 1014051, B = 584093458, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 584093458 = 1 ∧ iter 191 5256841121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584093458 ↔ P 5256841121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 87712949. -/
theorem cell7_meet : iter 17 584093458 = iter 17 5256841121 := by
  decide +kernel
/-- Cell 8 at j = 3961: u = 419 + 3961*512 = 2028451, B = 1168387858, arrivals 165/181. -/
theorem cell8_arrivals :
    iter 165 1168387858 = 1 ∧ iter 181 10515490721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168387858 ↔ P 10515490721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 1168387858 = iter 180 10515490721 := by
  decide +kernel
/-- Cell 9 at j = 3961: u = 675 + 3961*1024 = 4056739, B = 2336681746, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 2336681746 = 1 ∧ iter 120 21030135713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2336681746 ↔ P 21030135713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 497. -/
theorem cell9_meet : iter 103 2336681746 = iter 103 21030135713 := by
  decide +kernel
/-- Cell 10 at j = 3961: u = 163 + 3961*2048 = 8112291, B = 4672679698, arrivals 118/167. -/
theorem cell10_arrivals :
    iter 118 4672679698 = 1 ∧ iter 167 42054117281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4672679698 ↔ P 42054117281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4672679698 ≠ iter k 42054117281 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3961: u = 1187 + 3961*4096 = 16225443, B = 9345855250, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 9345855250 = 1 ∧ iter 122 84112697249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9345855250 ↔ P 84112697249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 148021301. -/
theorem cell11_meet : iter 25 9345855250 = iter 25 84112697249 := by
  decide +kernel
/-- Cell 12 at j = 3961: u = 7331 + 3961*8192 = 32455843, B = 18694565650, arrivals 185/153. -/
theorem cell12_arrivals :
    iter 185 18694565650 = 1 ∧ iter 153 168251090849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18694565650 ↔ P 168251090849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 18694565650 = iter 184 168251090849 := by
  decide +kernel
/-- Cell 13 at j = 3961: u = 3235 + 3961*16384 = 64900259, B = 37382549266, arrivals 124/216. -/
theorem cell13_arrivals :
    iter 124 37382549266 = 1 ∧ iter 216 336442943393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37382549266 ↔ P 336442943393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 37382549266 = iter 215 336442943393 := by
  decide +kernel
/-- Cell 14 at j = 3961: u = 11427 + 3961*32768 = 129805475, B = 74767953682, arrivals 171/155. -/
theorem cell14_arrivals :
    iter 171 74767953682 = 1 ∧ iter 155 672911583137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74767953682 ↔ P 672911583137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 74767953682 = iter 170 672911583137 := by
  decide +kernel
/-- Cell 16 at j = 3961: u = 27811 + 3961*131072 = 519204003, B = 299061505810, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 299061505810 = 1 ∧ iter 127 2691553552289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299061505810 ↔ P 2691553552289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 222027599. -/
theorem cell16_meet : iter 31 299061505810 = iter 31 2691553552289 := by
  decide +kernel
/-- Cell 17 at j = 3961: u = 224419 + 3961*262144 = 1038576803, B = 598220238610, arrivals 201/201. -/
theorem cell17_arrivals :
    iter 201 598220238610 = 1 ∧ iter 201 5383982147489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 598220238610 ↔ P 5383982147489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 124, value 398. -/
theorem cell17_meet : iter 124 598220238610 = iter 124 5383982147489 := by
  decide +kernel
/-- Cell 18 at j = 3961: u = 93347 + 3961*524288 = 2076798115, B = 1196235714322, arrivals 175/159. -/
theorem cell18_arrivals :
    iter 175 1196235714322 = 1 ∧ iter 159 10766121428897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1196235714322 ↔ P 10766121428897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1196235714322 = iter 174 10766121428897 := by
  decide +kernel
/-- Cell 28 at j = 3961: u = 409824419 + 3961*452984832 = 1794682743971, B = 1033737260527378, arrivals 207/134. -/
theorem cell28_arrivals :
    iter 207 1033737260527378 = 1 ∧ iter 134 9303635344746401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1033737260527378 ↔ P 9303635344746401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1033737260527378 ≠ iter k 9303635344746401 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 3961: [5, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 146020114 ≠ iter k 1314181025 ∧
    iter k 4672679698 ≠ iter k 42054117281 ∧
    iter k 1033737260527378 ≠ iter k 9303635344746401 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3961
