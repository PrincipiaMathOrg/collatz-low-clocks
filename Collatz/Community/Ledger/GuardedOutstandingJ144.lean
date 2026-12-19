set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 144.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 144, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 144 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 144.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ144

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










/-- Cell 0 at j = 144: u = 0 + 144*2 = 288, B = 165970, arrivals 62/138. -/
theorem cell0_arrivals :
    iter 62 165970 = 1 ∧ iter 138 1493729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165970 ↔ P 1493729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 165970 = iter 137 1493729 := by
  decide +kernel
/-- Cell 1 at j = 144: u = 1 + 144*4 = 577, B = 332434, arrivals 55/55. -/
theorem cell1_arrivals :
    iter 55 332434 = 1 ∧ iter 55 2991905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332434 ↔ P 2991905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 5924. -/
theorem cell1_meet : iter 28 332434 = iter 28 2991905 := by
  decide +kernel
/-- Cell 2 at j = 144: u = 7 + 144*8 = 1159, B = 667666, arrivals 94/213. -/
theorem cell2_arrivals :
    iter 94 667666 = 1 ∧ iter 213 6008993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667666 ↔ P 6008993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 667666 ≠ iter k 6008993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 144: u = 11 + 144*16 = 2315, B = 1333522, arrivals 149/95. -/
theorem cell3_arrivals :
    iter 149 1333522 = 1 ∧ iter 95 12001697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1333522 ↔ P 12001697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 1333522 = iter 148 12001697 := by
  decide +kernel
/-- Cell 4 at j = 144: u = 19 + 144*32 = 4627, B = 2665234, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 2665234 = 1 ∧ iter 96 23987105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2665234 ↔ P 23987105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 94979. -/
theorem cell4_meet : iter 27 2665234 = iter 27 23987105 := by
  decide +kernel
/-- Cell 5 at j = 144: u = 3 + 144*64 = 9219, B = 5310226, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 5310226 = 1 ∧ iter 86 47792033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5310226 ↔ P 47792033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 2249. -/
theorem cell5_meet : iter 54 5310226 = iter 54 47792033 := by
  decide +kernel
/-- Cell 6 at j = 144: u = 99 + 144*128 = 18531, B = 10673938, arrivals 82/114. -/
theorem cell6_arrivals :
    iter 82 10673938 = 1 ∧ iter 114 96065441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10673938 ↔ P 96065441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 10673938 = iter 113 96065441 := by
  decide +kernel
/-- Cell 7 at j = 144: u = 35 + 144*256 = 36899, B = 21253906, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 21253906 = 1 ∧ iter 191 191285153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21253906 ↔ P 191285153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2127791. -/
theorem cell7_meet : iter 16 21253906 = iter 16 191285153 := by
  decide +kernel
/-- Cell 8 at j = 144: u = 419 + 144*512 = 74147, B = 42708754, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 42708754 = 1 ∧ iter 100 384378785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42708754 ↔ P 384378785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 3206774. -/
theorem cell8_meet : iter 18 42708754 = iter 18 384378785 := by
  decide +kernel
/-- Cell 9 at j = 144: u = 675 + 144*1024 = 148131, B = 85323538, arrivals 128/174. -/
theorem cell9_arrivals :
    iter 128 85323538 = 1 ∧ iter 174 767911841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85323538 ↔ P 767911841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 85323538 = iter 173 767911841 := by
  decide +kernel
/-- Cell 10 at j = 144: u = 163 + 144*2048 = 295075, B = 169963282, arrivals 72/156. -/
theorem cell10_arrivals :
    iter 72 169963282 = 1 ∧ iter 156 1529669537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169963282 ↔ P 1529669537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 169963282 = iter 155 1529669537 := by
  decide +kernel
/-- Cell 11 at j = 144: u = 1187 + 144*4096 = 591011, B = 340422418, arrivals 65/87. -/
theorem cell11_arrivals :
    iter 65 340422418 = 1 ∧ iter 87 3063801761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340422418 ↔ P 3063801761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 86, value 2. -/
theorem cell11_meet : iter 86 340422418 = iter 86 3063801761 := by
  decide +kernel
/-- Cell 12 at j = 144: u = 7331 + 144*8192 = 1186979, B = 683699986, arrivals 104/177. -/
theorem cell12_arrivals :
    iter 104 683699986 = 1 ∧ iter 177 6153299873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683699986 ↔ P 6153299873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 683699986 ≠ iter k 6153299873 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 144: u = 3235 + 144*16384 = 2362531, B = 1360817938, arrivals 197/151. -/
theorem cell13_arrivals :
    iter 197 1360817938 = 1 ∧ iter 151 12247361441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1360817938 ↔ P 12247361441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 1360817938 = iter 196 12247361441 := by
  decide +kernel
/-- Cell 14 at j = 144: u = 11427 + 144*32768 = 4730019, B = 2724491026, arrivals 90/90. -/
theorem cell14_arrivals :
    iter 90 2724491026 = 1 ∧ iter 90 24520419233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2724491026 ↔ P 24520419233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 6826619. -/
theorem cell14_meet : iter 34 2724491026 = iter 34 24520419233 := by
  decide +kernel
/-- Cell 16 at j = 144: u = 27811 + 144*131072 = 18902179, B = 10887655186, arrivals 154/116. -/
theorem cell16_arrivals :
    iter 154 10887655186 = 1 ∧ iter 116 97988896673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10887655186 ↔ P 97988896673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 153, value 2. -/
theorem cell16_meet : iter 153 10887655186 = iter 153 97988896673 := by
  decide +kernel
/-- Cell 17 at j = 144: u = 224419 + 144*262144 = 37973155, B = 21872537362, arrivals 209/147. -/
theorem cell17_arrivals :
    iter 209 21872537362 = 1 ∧ iter 147 196852836257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21872537362 ↔ P 196852836257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 21872537362 = iter 208 196852836257 := by
  decide +kernel
/-- Cell 18 at j = 144: u = 93347 + 144*524288 = 75590819, B = 43540311826, arrivals 183/221. -/
theorem cell18_arrivals :
    iter 183 43540311826 = 1 ∧ iter 221 391862806433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43540311826 ↔ P 391862806433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 43540311826 = iter 220 391862806433 := by
  decide +kernel
/-- Cell 28 at j = 144: u = 409824419 + 144*452984832 = 65639640227, B = 37808432770834, arrivals 196/169. -/
theorem cell28_arrivals :
    iter 196 37808432770834 = 1 ∧ iter 169 340275894937505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37808432770834 ↔ P 340275894937505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 37808432770834 ≠ iter k 340275894937505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 144: [2, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 667666 ≠ iter k 6008993 ∧
    iter k 683699986 ≠ iter k 6153299873 ∧
    iter k 37808432770834 ≠ iter k 340275894937505 :=
  ⟨cell2_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ144
