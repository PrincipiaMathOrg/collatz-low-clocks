set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3729.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3729, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3729 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3729.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3729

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










/-- Cell 0 at j = 3729: u = 0 + 3729*2 = 7458, B = 4295890, arrivals 176/138. -/
theorem cell0_arrivals :
    iter 176 4295890 = 1 ∧ iter 138 38663009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4295890 ↔ P 38663009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 4295890 = iter 175 38663009 := by
  decide +kernel
/-- Cell 1 at j = 3729: u = 1 + 3729*4 = 14917, B = 8592274, arrivals 82/85. -/
theorem cell1_arrivals :
    iter 82 8592274 = 1 ∧ iter 85 77330465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8592274 ↔ P 77330465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8592274 ≠ iter k 77330465 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3729: u = 7 + 3729*8 = 29839, B = 17187346, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 17187346 = 1 ∧ iter 86 154686113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17187346 ↔ P 154686113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 24, value 181478. -/
theorem cell2_meet : iter 24 17187346 = iter 24 154686113 := by
  decide +kernel
/-- Cell 3 at j = 3729: u = 11 + 3729*16 = 59675, B = 34372882, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 34372882 = 1 ∧ iter 103 309355937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34372882 ↔ P 309355937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 2325413. -/
theorem cell3_meet : iter 34 34372882 = iter 34 309355937 := by
  decide +kernel
/-- Cell 4 at j = 3729: u = 19 + 3729*32 = 119347, B = 68743954, arrivals 104/142. -/
theorem cell4_arrivals :
    iter 104 68743954 = 1 ∧ iter 142 618695585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68743954 ↔ P 618695585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 68743954 = iter 141 618695585 := by
  decide +kernel
/-- Cell 5 at j = 3729: u = 3 + 3729*64 = 238659, B = 137467666, arrivals 246/246. -/
theorem cell5_arrivals :
    iter 246 137467666 = 1 ∧ iter 246 1237208993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137467666 ↔ P 1237208993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 83700317. -/
theorem cell5_meet : iter 34 137467666 = iter 34 1237208993 := by
  decide +kernel
/-- Cell 6 at j = 3729: u = 99 + 3729*128 = 477411, B = 274988818, arrivals 171/171. -/
theorem cell6_arrivals :
    iter 171 274988818 = 1 ∧ iter 171 2474899361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274988818 ↔ P 2474899361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 23228381. -/
theorem cell6_meet : iter 21 274988818 = iter 21 2474899361 := by
  decide +kernel
/-- Cell 7 at j = 3729: u = 35 + 3729*256 = 954659, B = 549883666, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 549883666 = 1 ∧ iter 107 4948952993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549883666 ↔ P 4948952993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 82575686. -/
theorem cell7_meet : iter 17 549883666 = iter 17 4948952993 := by
  decide +kernel
/-- Cell 8 at j = 3729: u = 419 + 3729*512 = 1909667, B = 1099968274, arrivals 111/119. -/
theorem cell8_arrivals :
    iter 111 1099968274 = 1 ∧ iter 119 9899714465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099968274 ↔ P 9899714465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 118, value 2. -/
theorem cell8_meet : iter 118 1099968274 = iter 118 9899714465 := by
  decide +kernel
/-- Cell 9 at j = 3729: u = 675 + 3729*1024 = 3819171, B = 2199842578, arrivals 174/166. -/
theorem cell9_arrivals :
    iter 174 2199842578 = 1 ∧ iter 166 19798583201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2199842578 ↔ P 19798583201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 2199842578 = iter 173 19798583201 := by
  decide +kernel
/-- Cell 10 at j = 3729: u = 163 + 3729*2048 = 7637155, B = 4399001362, arrivals 110/148. -/
theorem cell10_arrivals :
    iter 110 4399001362 = 1 ∧ iter 148 39591012257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4399001362 ↔ P 39591012257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4399001362 = iter 147 39591012257 := by
  decide +kernel
/-- Cell 11 at j = 3729: u = 1187 + 3729*4096 = 15275171, B = 8798498578, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8798498578 = 1 ∧ iter 187 79186487201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8798498578 ↔ P 79186487201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 156771191. -/
theorem cell11_meet : iter 28 8798498578 = iter 28 79186487201 := by
  decide +kernel
/-- Cell 12 at j = 3729: u = 7331 + 3729*8192 = 30555299, B = 17599852306, arrivals 169/180. -/
theorem cell12_arrivals :
    iter 169 17599852306 = 1 ∧ iter 180 158398670753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17599852306 ↔ P 158398670753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17599852306 ≠ iter k 158398670753 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3729: u = 3235 + 3729*16384 = 61099171, B = 35193122578, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 35193122578 = 1 ∧ iter 151 316738103201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35193122578 ↔ P 316738103201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 136, value 38. -/
theorem cell13_meet : iter 136 35193122578 = iter 136 316738103201 := by
  decide +kernel
/-- Cell 14 at j = 3729: u = 11427 + 3729*32768 = 122203299, B = 70389100306, arrivals 190/179. -/
theorem cell14_arrivals :
    iter 190 70389100306 = 1 ∧ iter 179 633501902753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70389100306 ↔ P 633501902753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70389100306 ≠ iter k 633501902753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3729: u = 27811 + 3729*131072 = 488795299, B = 281546092306, arrivals 192/119. -/
theorem cell16_arrivals :
    iter 192 281546092306 = 1 ∧ iter 119 2533914830753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281546092306 ↔ P 2533914830753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 281546092306 ≠ iter k 2533914830753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3729: u = 224419 + 3729*262144 = 977759395, B = 563189411602, arrivals 155/182. -/
theorem cell17_arrivals :
    iter 155 563189411602 = 1 ∧ iter 182 5068704704417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563189411602 ↔ P 5068704704417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 563189411602 ≠ iter k 5068704704417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3729: u = 93347 + 3729*524288 = 1955163299, B = 1126174060306, arrivals 156/156. -/
theorem cell18_arrivals :
    iter 156 1126174060306 = 1 ∧ iter 156 10135566542753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126174060306 ↔ P 10135566542753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 46, value 502219217. -/
theorem cell18_meet : iter 46 1126174060306 = iter 46 10135566542753 := by
  decide +kernel
/-- Cell 28 at j = 3729: u = 409824419 + 3729*452984832 = 1689590262947, B = 973203991457554, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 973203991457554 = 1 ∧ iter 245 8758835923117985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973203991457554 ↔ P 8758835923117985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 114305041361. -/
theorem cell28_meet : iter 40 973203991457554 = iter 40 8758835923117985 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3729: [1, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8592274 ≠ iter k 77330465 ∧
    iter k 17599852306 ≠ iter k 158398670753 ∧
    iter k 70389100306 ≠ iter k 633501902753 ∧
    iter k 281546092306 ≠ iter k 2533914830753 ∧
    iter k 563189411602 ≠ iter k 5068704704417 :=
  ⟨cell1_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3729
