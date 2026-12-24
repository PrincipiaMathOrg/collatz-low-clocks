set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2146.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2146, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2146 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2146.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2146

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










/-- Cell 0 at j = 2146: u = 0 + 2146*2 = 4292, B = 2472274, arrivals 134/96. -/
theorem cell0_arrivals :
    iter 134 2472274 = 1 ∧ iter 96 22250465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2472274 ↔ P 22250465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 133, value 2. -/
theorem cell0_meet : iter 133 2472274 = iter 133 22250465 := by
  decide +kernel
/-- Cell 1 at j = 2146: u = 1 + 2146*4 = 8585, B = 4945042, arrivals 78/154. -/
theorem cell1_arrivals :
    iter 78 4945042 = 1 ∧ iter 154 44505377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4945042 ↔ P 44505377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4945042 = iter 153 44505377 := by
  decide +kernel
/-- Cell 2 at j = 2146: u = 7 + 2146*8 = 17175, B = 9892882, arrivals 220/136. -/
theorem cell2_arrivals :
    iter 220 9892882 = 1 ∧ iter 136 89035937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9892882 ↔ P 89035937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 219, value 2. -/
theorem cell2_meet : iter 219 9892882 = iter 219 89035937 := by
  decide +kernel
/-- Cell 3 at j = 2146: u = 11 + 2146*16 = 34347, B = 19783954, arrivals 99/45. -/
theorem cell3_arrivals :
    iter 99 19783954 = 1 ∧ iter 45 178055585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19783954 ↔ P 178055585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 98, value 2. -/
theorem cell3_meet : iter 98 19783954 = iter 98 178055585 := by
  decide +kernel
/-- Cell 4 at j = 2146: u = 19 + 2146*32 = 68691, B = 39566098, arrivals 81/114. -/
theorem cell4_arrivals :
    iter 81 39566098 = 1 ∧ iter 114 356094881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39566098 ↔ P 356094881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39566098 ≠ iter k 356094881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2146: u = 3 + 2146*64 = 137347, B = 79111954, arrivals 101/101. -/
theorem cell5_arrivals :
    iter 101 79111954 = 1 ∧ iter 101 712007585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79111954 ↔ P 712007585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 91, value 11. -/
theorem cell5_meet : iter 91 79111954 = iter 91 712007585 := by
  decide +kernel
/-- Cell 6 at j = 2146: u = 99 + 2146*128 = 274787, B = 158277394, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 158277394 = 1 ∧ iter 167 1424496545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158277394 ↔ P 1424496545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 102, value 5447. -/
theorem cell6_meet : iter 102 158277394 = iter 102 1424496545 := by
  decide +kernel
/-- Cell 7 at j = 2146: u = 35 + 2146*256 = 549411, B = 316460818, arrivals 206/84. -/
theorem cell7_arrivals :
    iter 206 316460818 = 1 ∧ iter 84 2848147361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316460818 ↔ P 2848147361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 205, value 2. -/
theorem cell7_meet : iter 205 316460818 = iter 205 2848147361 := by
  decide +kernel
/-- Cell 8 at j = 2146: u = 419 + 2146*512 = 1099171, B = 633122578, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 633122578 = 1 ∧ iter 88 5698103201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633122578 ↔ P 5698103201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 15041261. -/
theorem cell8_meet : iter 26 633122578 = iter 26 5698103201 := by
  decide +kernel
/-- Cell 9 at j = 2146: u = 675 + 2146*1024 = 2198179, B = 1266151186, arrivals 105/105. -/
theorem cell9_arrivals :
    iter 105 1266151186 = 1 ∧ iter 105 11395360673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1266151186 ↔ P 11395360673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 133994. -/
theorem cell9_meet : iter 56 1266151186 = iter 56 11395360673 := by
  decide +kernel
/-- Cell 10 at j = 2146: u = 163 + 2146*2048 = 4395171, B = 2531618578, arrivals 144/106. -/
theorem cell10_arrivals :
    iter 144 2531618578 = 1 ∧ iter 106 22784567201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2531618578 ↔ P 22784567201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2531618578 = iter 143 22784567201 := by
  decide +kernel
/-- Cell 11 at j = 2146: u = 1187 + 2146*4096 = 8791203, B = 5063733010, arrivals 172/210. -/
theorem cell11_arrivals :
    iter 172 5063733010 = 1 ∧ iter 210 45573597089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5063733010 ↔ P 45573597089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 209, value 2. -/
theorem cell11_meet : iter 209 5063733010 = iter 209 45573597089 := by
  decide +kernel
/-- Cell 12 at j = 2146: u = 7331 + 2146*8192 = 17587363, B = 10130321170, arrivals 154/146. -/
theorem cell12_arrivals :
    iter 154 10130321170 = 1 ∧ iter 146 91172890529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10130321170 ↔ P 91172890529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 10130321170 = iter 153 91172890529 := by
  decide +kernel
/-- Cell 13 at j = 2146: u = 3235 + 2146*16384 = 35163299, B = 20254060306, arrivals 147/109. -/
theorem cell13_arrivals :
    iter 147 20254060306 = 1 ∧ iter 109 182286542753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20254060306 ↔ P 182286542753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 146, value 2. -/
theorem cell13_meet : iter 146 20254060306 = iter 146 182286542753 := by
  decide +kernel
/-- Cell 14 at j = 2146: u = 11427 + 2146*32768 = 70331555, B = 40510975762, arrivals 91/156. -/
theorem cell14_arrivals :
    iter 91 40510975762 = 1 ∧ iter 156 364598781857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40510975762 ↔ P 364598781857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40510975762 ≠ iter k 364598781857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2146: u = 27811 + 2146*131072 = 281308323, B = 162033594130, arrivals 142/215. -/
theorem cell16_arrivals :
    iter 142 162033594130 = 1 ∧ iter 215 1458302347169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162033594130 ↔ P 1458302347169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 162033594130 ≠ iter k 1458302347169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2146: u = 224419 + 2146*262144 = 562785443, B = 324164415250, arrivals 216/216. -/
theorem cell17_arrivals :
    iter 216 324164415250 = 1 ∧ iter 216 2917479737249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324164415250 ↔ P 2917479737249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 71, value 185457053. -/
theorem cell17_meet : iter 71 324164415250 = iter 71 2917479737249 := by
  decide +kernel
/-- Cell 18 at j = 2146: u = 93347 + 2146*524288 = 1125215395, B = 648124067602, arrivals 217/320. -/
theorem cell18_arrivals :
    iter 217 648124067602 = 1 ∧ iter 320 5833116608417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648124067602 ↔ P 5833116608417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 648124067602 ≠ iter k 5833116608417 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2146: u = 409824419 + 2146*452984832 = 972515273891, B = 560168797761298, arrivals 203/222. -/
theorem cell28_arrivals :
    iter 203 560168797761298 = 1 ∧ iter 222 5041519179851681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560168797761298 ↔ P 5041519179851681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 560168797761298 ≠ iter k 5041519179851681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2146: [4, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 39566098 ≠ iter k 356094881 ∧
    iter k 40510975762 ≠ iter k 364598781857 ∧
    iter k 162033594130 ≠ iter k 1458302347169 ∧
    iter k 648124067602 ≠ iter k 5833116608417 ∧
    iter k 560168797761298 ≠ iter k 5041519179851681 :=
  ⟨cell4_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2146
