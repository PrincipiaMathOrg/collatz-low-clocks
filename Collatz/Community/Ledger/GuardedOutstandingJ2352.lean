set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2352.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2352, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2352 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2352.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2352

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










/-- Cell 0 at j = 2352: u = 0 + 2352*2 = 4704, B = 2709586, arrivals 61/158. -/
theorem cell0_arrivals :
    iter 61 2709586 = 1 ∧ iter 158 24386273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2709586 ↔ P 24386273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2709586 ≠ iter k 24386273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2352: u = 1 + 2352*4 = 9409, B = 5419666, arrivals 124/124. -/
theorem cell1_arrivals :
    iter 124 5419666 = 1 ∧ iter 124 48776993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5419666 ↔ P 48776993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 58, value 3872. -/
theorem cell1_meet : iter 58 5419666 = iter 58 48776993 := by
  decide +kernel
/-- Cell 2 at j = 2352: u = 7 + 2352*8 = 18823, B = 10842130, arrivals 95/95. -/
theorem cell2_arrivals :
    iter 95 10842130 = 1 ∧ iter 95 97579169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10842130 ↔ P 97579169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 43, value 1044377. -/
theorem cell2_meet : iter 43 10842130 = iter 43 97579169 := by
  decide +kernel
/-- Cell 3 at j = 2352: u = 11 + 2352*16 = 37643, B = 21682450, arrivals 64/191. -/
theorem cell3_arrivals :
    iter 64 21682450 = 1 ∧ iter 191 195142049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21682450 ↔ P 195142049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21682450 ≠ iter k 195142049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2352: u = 19 + 2352*32 = 75283, B = 43363090, arrivals 65/97. -/
theorem cell4_arrivals :
    iter 65 43363090 = 1 ∧ iter 97 390267809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43363090 ↔ P 390267809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 2. -/
theorem cell4_meet : iter 96 43363090 = iter 96 390267809 := by
  decide +kernel
/-- Cell 5 at j = 2352: u = 3 + 2352*64 = 150531, B = 86705938, arrivals 155/66. -/
theorem cell5_arrivals :
    iter 155 86705938 = 1 ∧ iter 66 780353441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86705938 ↔ P 780353441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86705938 ≠ iter k 780353441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2352: u = 99 + 2352*128 = 301155, B = 173465362, arrivals 99/137. -/
theorem cell6_arrivals :
    iter 99 173465362 = 1 ∧ iter 137 1561188257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173465362 ↔ P 1561188257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 173465362 = iter 136 1561188257 := by
  decide +kernel
/-- Cell 7 at j = 2352: u = 35 + 2352*256 = 602147, B = 346836754, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 346836754 = 1 ∧ iter 138 3121530785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346836754 ↔ P 3121530785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34722839. -/
theorem cell7_meet : iter 16 346836754 = iter 16 3121530785 := by
  decide +kernel
/-- Cell 8 at j = 2352: u = 419 + 2352*512 = 1204643, B = 693874450, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 693874450 = 1 ∧ iter 166 6244870049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693874450 ↔ P 6244870049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 52099346. -/
theorem cell8_meet : iter 18 693874450 = iter 18 6244870049 := by
  decide +kernel
/-- Cell 9 at j = 2352: u = 675 + 2352*1024 = 2409123, B = 1387654930, arrivals 70/159. -/
theorem cell9_arrivals :
    iter 70 1387654930 = 1 ∧ iter 159 12488894369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1387654930 ↔ P 12488894369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1387654930 ≠ iter k 12488894369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2352: u = 163 + 2352*2048 = 4817059, B = 2774626066, arrivals 103/187. -/
theorem cell10_arrivals :
    iter 103 2774626066 = 1 ∧ iter 187 24971634593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2774626066 ↔ P 24971634593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 2774626066 = iter 186 24971634593 := by
  decide +kernel
/-- Cell 11 at j = 2352: u = 1187 + 2352*4096 = 9634979, B = 5549747986, arrivals 134/169. -/
theorem cell11_arrivals :
    iter 134 5549747986 = 1 ∧ iter 169 49947731873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5549747986 ↔ P 49947731873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5549747986 ≠ iter k 49947731873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2352: u = 7331 + 2352*8192 = 19274915, B = 11102351122, arrivals 105/246. -/
theorem cell12_arrivals :
    iter 105 11102351122 = 1 ∧ iter 246 99921160097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11102351122 ↔ P 99921160097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11102351122 ≠ iter k 99921160097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2352: u = 3235 + 2352*16384 = 38538403, B = 22198120210, arrivals 201/171. -/
theorem cell13_arrivals :
    iter 201 22198120210 = 1 ∧ iter 171 199783081889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22198120210 ↔ P 199783081889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 22198120210 = iter 200 199783081889 := by
  decide +kernel
/-- Cell 14 at j = 2352: u = 11427 + 2352*32768 = 77081763, B = 44399095570, arrivals 183/183. -/
theorem cell14_arrivals :
    iter 183 44399095570 = 1 ∧ iter 183 399591860129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44399095570 ↔ P 399591860129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 41718206. -/
theorem cell14_meet : iter 37 44399095570 = iter 37 399591860129 := by
  decide +kernel
/-- Cell 16 at j = 2352: u = 27811 + 2352*131072 = 308309155, B = 177586073362, arrivals 174/204. -/
theorem cell16_arrivals :
    iter 174 177586073362 = 1 ∧ iter 204 1598274660257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177586073362 ↔ P 1598274660257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 177586073362 = iter 203 1598274660257 := by
  decide +kernel
/-- Cell 17 at j = 2352: u = 224419 + 2352*262144 = 616787107, B = 355269373714, arrivals 78/205. -/
theorem cell17_arrivals :
    iter 78 355269373714 = 1 ∧ iter 205 3197424363425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355269373714 ↔ P 3197424363425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 355269373714 ≠ iter k 3197424363425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2352: u = 93347 + 2352*524288 = 1233218723, B = 710333984530, arrivals 179/252. -/
theorem cell18_arrivals :
    iter 179 710333984530 = 1 ∧ iter 252 6393005860769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710333984530 ↔ P 6393005860769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 710333984530 ≠ iter k 6393005860769 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2352: u = 409824419 + 2352*452984832 = 1065830149283, B = 613918165987090, arrivals 249/138. -/
theorem cell28_arrivals :
    iter 249 613918165987090 = 1 ∧ iter 138 5525263493883809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613918165987090 ↔ P 5525263493883809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 613918165987090 ≠ iter k 5525263493883809 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2352: [0, 3, 5, 9, 11, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2709586 ≠ iter k 24386273 ∧
    iter k 21682450 ≠ iter k 195142049 ∧
    iter k 86705938 ≠ iter k 780353441 ∧
    iter k 1387654930 ≠ iter k 12488894369 ∧
    iter k 5549747986 ≠ iter k 49947731873 ∧
    iter k 11102351122 ≠ iter k 99921160097 ∧
    iter k 355269373714 ≠ iter k 3197424363425 ∧
    iter k 710333984530 ≠ iter k 6393005860769 ∧
    iter k 613918165987090 ≠ iter k 5525263493883809 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2352
