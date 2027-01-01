set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3014.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3014, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3014 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3014.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3014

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










/-- Cell 0 at j = 3014: u = 0 + 3014*2 = 6028, B = 3472210, arrivals 87/87. -/
theorem cell0_arrivals :
    iter 87 3472210 = 1 ∧ iter 87 31249889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3472210 ↔ P 31249889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 164981. -/
theorem cell0_meet : iter 25 3472210 = iter 25 31249889 := by
  decide +kernel
/-- Cell 1 at j = 3014: u = 1 + 3014*4 = 12057, B = 6944914, arrivals 126/126. -/
theorem cell1_arrivals :
    iter 126 6944914 = 1 ∧ iter 126 62504225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6944914 ↔ P 62504225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 117461. -/
theorem cell1_meet : iter 36 6944914 = iter 36 62504225 := by
  decide +kernel
/-- Cell 2 at j = 3014: u = 7 + 3014*8 = 24119, B = 13892626, arrivals 165/138. -/
theorem cell2_arrivals :
    iter 165 13892626 = 1 ∧ iter 138 125033633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13892626 ↔ P 125033633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13892626 ≠ iter k 125033633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3014: u = 11 + 3014*16 = 48235, B = 27783442, arrivals 174/174. -/
theorem cell3_arrivals :
    iter 174 27783442 = 1 ∧ iter 174 250050977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27783442 ↔ P 250050977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 80, value 67898. -/
theorem cell3_meet : iter 80 27783442 = iter 80 250050977 := by
  decide +kernel
/-- Cell 4 at j = 3014: u = 19 + 3014*32 = 96467, B = 55565074, arrivals 167/167. -/
theorem cell4_arrivals :
    iter 167 55565074 = 1 ∧ iter 167 500085665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55565074 ↔ P 500085665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 29369. -/
theorem cell4_meet : iter 41 55565074 = iter 41 500085665 := by
  decide +kernel
/-- Cell 5 at j = 3014: u = 3 + 3014*64 = 192899, B = 111109906, arrivals 138/149. -/
theorem cell5_arrivals :
    iter 138 111109906 = 1 ∧ iter 149 999989153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111109906 ↔ P 999989153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111109906 ≠ iter k 999989153 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3014: u = 99 + 3014*128 = 385891, B = 222273298, arrivals 215/93. -/
theorem cell6_arrivals :
    iter 215 222273298 = 1 ∧ iter 93 2000459681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222273298 ↔ P 2000459681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 214, value 2. -/
theorem cell6_meet : iter 214 222273298 = iter 214 2000459681 := by
  decide +kernel
/-- Cell 7 at j = 3014: u = 35 + 3014*256 = 771619, B = 444452626, arrivals 159/94. -/
theorem cell7_arrivals :
    iter 159 444452626 = 1 ∧ iter 94 4000073633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444452626 ↔ P 4000073633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 444452626 ≠ iter k 4000073633 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3014: u = 419 + 3014*512 = 1543587, B = 889106194, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 889106194 = 1 ∧ iter 152 8001955745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889106194 ↔ P 8001955745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 50, value 223031. -/
theorem cell8_meet : iter 50 889106194 = iter 50 8001955745 := by
  decide +kernel
/-- Cell 9 at j = 3014: u = 675 + 3014*1024 = 3087011, B = 1778118418, arrivals 153/142. -/
theorem cell9_arrivals :
    iter 153 1778118418 = 1 ∧ iter 142 16003065761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1778118418 ↔ P 16003065761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1778118418 ≠ iter k 16003065761 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3014: u = 163 + 3014*2048 = 6172835, B = 3555553042, arrivals 116/214. -/
theorem cell10_arrivals :
    iter 116 3555553042 = 1 ∧ iter 214 31999977377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3555553042 ↔ P 31999977377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 213, value 2. -/
theorem cell10_meet : iter 213 3555553042 = iter 213 31999977377 := by
  decide +kernel
/-- Cell 11 at j = 3014: u = 1187 + 3014*4096 = 12346531, B = 7111601938, arrivals 220/220. -/
theorem cell11_arrivals :
    iter 220 7111601938 = 1 ∧ iter 220 64004417441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7111601938 ↔ P 64004417441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 109, value 5735. -/
theorem cell11_meet : iter 109 7111601938 = iter 109 64004417441 := by
  decide +kernel
/-- Cell 12 at j = 3014: u = 7331 + 3014*8192 = 24698019, B = 14226059026, arrivals 99/240. -/
theorem cell12_arrivals :
    iter 99 14226059026 = 1 ∧ iter 240 128034531233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14226059026 ↔ P 128034531233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14226059026 ≠ iter k 128034531233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3014: u = 3235 + 3014*16384 = 49384611, B = 28445536018, arrivals 203/146. -/
theorem cell13_arrivals :
    iter 203 28445536018 = 1 ∧ iter 146 256009824161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28445536018 ↔ P 256009824161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28445536018 ≠ iter k 256009824161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3014: u = 11427 + 3014*32768 = 98774179, B = 56893927186, arrivals 120/147. -/
theorem cell14_arrivals :
    iter 120 56893927186 = 1 ∧ iter 147 512045344673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56893927186 ↔ P 512045344673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56893927186 ≠ iter k 512045344673 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3014: u = 27811 + 3014*131072 = 395078819, B = 227565399826, arrivals 328/168. -/
theorem cell16_arrivals :
    iter 328 227565399826 = 1 ∧ iter 168 2048088598433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227565399826 ↔ P 2048088598433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 327, value 2. -/
theorem cell16_meet : iter 327 227565399826 = iter 327 2048088598433 := by
  decide +kernel
/-- Cell 17 at j = 3014: u = 224419 + 3014*262144 = 790326435, B = 455228026642, arrivals 180/180. -/
theorem cell17_arrivals :
    iter 180 455228026642 = 1 ∧ iter 180 4097052239777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455228026642 ↔ P 4097052239777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 92, value 30179. -/
theorem cell17_meet : iter 92 455228026642 = iter 92 4097052239777 := by
  decide +kernel
/-- Cell 18 at j = 3014: u = 93347 + 3014*524288 = 1580297379, B = 910251290386, arrivals 227/330. -/
theorem cell18_arrivals :
    iter 227 910251290386 = 1 ∧ iter 330 8192261613473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910251290386 ↔ P 8192261613473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 910251290386 ≠ iter k 8192261613473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3014: u = 409824419 + 3014*452984832 = 1365706108067, B = 786646718246674, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 786646718246674 = 1 ∧ iter 240 7079820464220065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786646718246674 ↔ P 7079820464220065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 110997345320. -/
theorem cell28_meet : iter 54 786646718246674 = iter 54 7079820464220065 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3014: [2, 5, 7, 9, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13892626 ≠ iter k 125033633 ∧
    iter k 111109906 ≠ iter k 999989153 ∧
    iter k 444452626 ≠ iter k 4000073633 ∧
    iter k 1778118418 ≠ iter k 16003065761 ∧
    iter k 14226059026 ≠ iter k 128034531233 ∧
    iter k 28445536018 ≠ iter k 256009824161 ∧
    iter k 56893927186 ≠ iter k 512045344673 ∧
    iter k 910251290386 ≠ iter k 8192261613473 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3014
