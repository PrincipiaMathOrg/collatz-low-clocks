set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2278.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2278, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2278 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2278.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2278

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










/-- Cell 0 at j = 2278: u = 0 + 2278*2 = 4556, B = 2624338, arrivals 85/169. -/
theorem cell0_arrivals :
    iter 85 2624338 = 1 ∧ iter 169 23619041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2624338 ↔ P 23619041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2624338 = iter 168 23619041 := by
  decide +kernel
/-- Cell 1 at j = 2278: u = 1 + 2278*4 = 9113, B = 5249170, arrivals 86/100. -/
theorem cell1_arrivals :
    iter 86 5249170 = 1 ∧ iter 100 47242529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5249170 ↔ P 47242529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 99, value 2. -/
theorem cell1_meet : iter 99 5249170 = iter 99 47242529 := by
  decide +kernel
/-- Cell 2 at j = 2278: u = 7 + 2278*8 = 18231, B = 10501138, arrivals 101/217. -/
theorem cell2_arrivals :
    iter 101 10501138 = 1 ∧ iter 217 94510241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10501138 ↔ P 94510241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 216, value 2. -/
theorem cell2_meet : iter 216 10501138 = iter 216 94510241 := by
  decide +kernel
/-- Cell 3 at j = 2278: u = 11 + 2278*16 = 36459, B = 21000466, arrivals 102/275. -/
theorem cell3_arrivals :
    iter 102 21000466 = 1 ∧ iter 275 189004193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21000466 ↔ P 189004193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21000466 ≠ iter k 189004193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2278: u = 19 + 2278*32 = 72915, B = 41999122, arrivals 173/173. -/
theorem cell4_arrivals :
    iter 173 41999122 = 1 ∧ iter 173 377992097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41999122 ↔ P 377992097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 54, value 53336. -/
theorem cell4_meet : iter 54 41999122 = iter 54 377992097 := by
  decide +kernel
/-- Cell 5 at j = 2278: u = 3 + 2278*64 = 145795, B = 83978002, arrivals 174/174. -/
theorem cell5_arrivals :
    iter 174 83978002 = 1 ∧ iter 174 755802017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83978002 ↔ P 755802017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 4729097. -/
theorem cell5_meet : iter 20 83978002 = iter 20 755802017 := by
  decide +kernel
/-- Cell 6 at j = 2278: u = 99 + 2278*128 = 291683, B = 168009490, arrivals 91/148. -/
theorem cell6_arrivals :
    iter 91 168009490 = 1 ∧ iter 148 1512085409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168009490 ↔ P 1512085409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 168009490 ≠ iter k 1512085409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2278: u = 35 + 2278*256 = 583203, B = 335925010, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 335925010 = 1 ∧ iter 168 3023325089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335925010 ↔ P 3023325089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 71, value 64064. -/
theorem cell7_meet : iter 71 335925010 = iter 71 3023325089 := by
  decide +kernel
/-- Cell 8 at j = 2278: u = 419 + 2278*512 = 1166755, B = 672050962, arrivals 169/112. -/
theorem cell8_arrivals :
    iter 169 672050962 = 1 ∧ iter 112 6048458657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 672050962 ↔ P 6048458657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 672050962 ≠ iter k 6048458657 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2278: u = 675 + 2278*1024 = 2333347, B = 1344007954, arrivals 170/140. -/
theorem cell9_arrivals :
    iter 170 1344007954 = 1 ∧ iter 140 12096071585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1344007954 ↔ P 12096071585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 169, value 2. -/
theorem cell9_meet : iter 169 1344007954 = iter 169 12096071585 := by
  decide +kernel
/-- Cell 10 at j = 2278: u = 163 + 2278*2048 = 4665507, B = 2687332114, arrivals 87/87. -/
theorem cell10_arrivals :
    iter 87 2687332114 = 1 ∧ iter 87 24185989025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2687332114 ↔ P 24185989025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 65, value 1667. -/
theorem cell10_meet : iter 65 2687332114 = iter 65 24185989025 := by
  decide +kernel
/-- Cell 11 at j = 2278: u = 1187 + 2278*4096 = 9331875, B = 5375160082, arrivals 110/110. -/
theorem cell11_arrivals :
    iter 110 5375160082 = 1 ∧ iter 110 48376440737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5375160082 ↔ P 48376440737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 54, value 2275337. -/
theorem cell11_meet : iter 54 5375160082 = iter 54 48376440737 := by
  decide +kernel
/-- Cell 12 at j = 2278: u = 7331 + 2278*8192 = 18668707, B = 10753175314, arrivals 143/143. -/
theorem cell12_arrivals :
    iter 143 10753175314 = 1 ∧ iter 143 96778577825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10753175314 ↔ P 96778577825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 93, value 28871. -/
theorem cell12_meet : iter 93 10753175314 = iter 93 96778577825 := by
  decide +kernel
/-- Cell 13 at j = 2278: u = 3235 + 2278*16384 = 37325987, B = 21499768594, arrivals 90/193. -/
theorem cell13_arrivals :
    iter 90 21499768594 = 1 ∧ iter 193 193497917345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21499768594 ↔ P 193497917345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21499768594 ≠ iter k 193497917345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2278: u = 11427 + 2278*32768 = 74656931, B = 43002392338, arrivals 129/240. -/
theorem cell14_arrivals :
    iter 129 43002392338 = 1 ∧ iter 240 387021531041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43002392338 ↔ P 387021531041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43002392338 ≠ iter k 387021531041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2278: u = 27811 + 2278*131072 = 298609827, B = 171999260434, arrivals 93/93. -/
theorem cell16_arrivals :
    iter 93 171999260434 = 1 ∧ iter 93 1547993343905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171999260434 ↔ P 1547993343905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 54, value 898868. -/
theorem cell16_meet : iter 54 171999260434 = iter 54 1547993343905 := by
  decide +kernel
/-- Cell 17 at j = 2278: u = 224419 + 2278*262144 = 597388451, B = 344095747858, arrivals 178/200. -/
theorem cell17_arrivals :
    iter 178 344095747858 = 1 ∧ iter 200 3096861730721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344095747858 ↔ P 3096861730721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 344095747858 = iter 199 3096861730721 := by
  decide +kernel
/-- Cell 18 at j = 2278: u = 93347 + 2278*524288 = 1194421411, B = 687986732818, arrivals 290/117. -/
theorem cell18_arrivals :
    iter 290 687986732818 = 1 ∧ iter 117 6191880595361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687986732818 ↔ P 6191880595361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 687986732818 ≠ iter k 6191880595361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2278: u = 409824419 + 2278*452984832 = 1032309271715, B = 594610140507922, arrivals 295/295. -/
theorem cell28_arrivals :
    iter 295 594610140507922 = 1 ∧ iter 295 5351491264571297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594610140507922 ↔ P 5351491264571297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 47. -/
theorem cell28_meet : iter 229 594610140507922 = iter 229 5351491264571297 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2278: [3, 6, 8, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21000466 ≠ iter k 189004193 ∧
    iter k 168009490 ≠ iter k 1512085409 ∧
    iter k 672050962 ≠ iter k 6048458657 ∧
    iter k 21499768594 ≠ iter k 193497917345 ∧
    iter k 43002392338 ≠ iter k 387021531041 ∧
    iter k 687986732818 ≠ iter k 6191880595361 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2278
