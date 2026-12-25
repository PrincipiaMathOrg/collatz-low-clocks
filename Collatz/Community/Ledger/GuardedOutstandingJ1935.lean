set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1935.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1935, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1935 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1935.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1935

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










/-- Cell 0 at j = 1935: u = 0 + 1935*2 = 3870, B = 2229202, arrivals 80/175. -/
theorem cell0_arrivals :
    iter 80 2229202 = 1 ∧ iter 175 20062817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2229202 ↔ P 20062817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2229202 ≠ iter k 20062817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1935: u = 1 + 1935*4 = 7741, B = 4458898, arrivals 138/108. -/
theorem cell1_arrivals :
    iter 138 4458898 = 1 ∧ iter 108 40130081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4458898 ↔ P 40130081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 137, value 2. -/
theorem cell1_meet : iter 137 4458898 = iter 137 40130081 := by
  decide +kernel
/-- Cell 2 at j = 1935: u = 7 + 1935*8 = 15487, B = 8920594, arrivals 112/112. -/
theorem cell2_arrivals :
    iter 112 8920594 = 1 ∧ iter 112 80285345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8920594 ↔ P 80285345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 33986. -/
theorem cell2_meet : iter 54 8920594 = iter 54 80285345 := by
  decide +kernel
/-- Cell 3 at j = 1935: u = 11 + 1935*16 = 30971, B = 17839378, arrivals 83/83. -/
theorem cell3_arrivals :
    iter 83 17839378 = 1 ∧ iter 83 160554401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17839378 ↔ P 160554401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 1072784. -/
theorem cell3_meet : iter 31 17839378 = iter 31 160554401 := by
  decide +kernel
/-- Cell 4 at j = 1935: u = 19 + 1935*32 = 61939, B = 35676946, arrivals 111/130. -/
theorem cell4_arrivals :
    iter 111 35676946 = 1 ∧ iter 130 321092513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35676946 ↔ P 321092513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35676946 ≠ iter k 321092513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1935: u = 3 + 1935*64 = 123843, B = 71333650, arrivals 131/131. -/
theorem cell5_arrivals :
    iter 131 71333650 = 1 ∧ iter 131 642002849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71333650 ↔ P 642002849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 88, value 2045. -/
theorem cell5_meet : iter 88 71333650 = iter 88 642002849 := by
  decide +kernel
/-- Cell 6 at j = 1935: u = 99 + 1935*128 = 247779, B = 142720786, arrivals 162/170. -/
theorem cell6_arrivals :
    iter 162 142720786 = 1 ∧ iter 170 1284487073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142720786 ↔ P 1284487073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 169, value 2. -/
theorem cell6_meet : iter 169 142720786 = iter 169 1284487073 := by
  decide +kernel
/-- Cell 7 at j = 1935: u = 35 + 1935*256 = 495395, B = 285347602, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 285347602 = 1 ∧ iter 133 2568128417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285347602 ↔ P 2568128417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 64275707. -/
theorem cell7_meet : iter 18 285347602 = iter 18 2568128417 := by
  decide +kernel
/-- Cell 8 at j = 1935: u = 419 + 1935*512 = 991139, B = 570896146, arrivals 118/134. -/
theorem cell8_arrivals :
    iter 118 570896146 = 1 ∧ iter 134 5138065313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570896146 ↔ P 5138065313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 133, value 2. -/
theorem cell8_meet : iter 133 570896146 = iter 133 5138065313 := by
  decide +kernel
/-- Cell 9 at j = 1935: u = 675 + 1935*1024 = 1982115, B = 1141698322, arrivals 192/119. -/
theorem cell9_arrivals :
    iter 192 1141698322 = 1 ∧ iter 119 10275284897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141698322 ↔ P 10275284897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1141698322 ≠ iter k 10275284897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1935: u = 163 + 1935*2048 = 3963043, B = 2282712850, arrivals 174/193. -/
theorem cell10_arrivals :
    iter 174 2282712850 = 1 ∧ iter 193 20544415649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2282712850 ↔ P 20544415649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2282712850 ≠ iter k 20544415649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1935: u = 1187 + 1935*4096 = 7926947, B = 4565921554, arrivals 91/91. -/
theorem cell11_arrivals :
    iter 91 4565921554 = 1 ∧ iter 91 41093293985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4565921554 ↔ P 41093293985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 50, value 127262. -/
theorem cell11_meet : iter 50 4565921554 = iter 50 41093293985 := by
  decide +kernel
/-- Cell 12 at j = 1935: u = 7331 + 1935*8192 = 15858851, B = 9134698258, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 9134698258 = 1 ∧ iter 157 82212284321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9134698258 ↔ P 82212284321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 131, value 2801. -/
theorem cell12_meet : iter 131 9134698258 = iter 131 82212284321 := by
  decide +kernel
/-- Cell 13 at j = 1935: u = 3235 + 1935*16384 = 31706275, B = 18262814482, arrivals 196/177. -/
theorem cell13_arrivals :
    iter 196 18262814482 = 1 ∧ iter 177 164365330337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18262814482 ↔ P 164365330337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18262814482 ≠ iter k 164365330337 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1935: u = 11427 + 1935*32768 = 63417507, B = 36528484114, arrivals 124/140. -/
theorem cell14_arrivals :
    iter 124 36528484114 = 1 ∧ iter 140 328756357025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36528484114 ↔ P 328756357025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 2. -/
theorem cell14_meet : iter 139 36528484114 = iter 139 328756357025 := by
  decide +kernel
/-- Cell 16 at j = 1935: u = 27811 + 1935*131072 = 253652131, B = 146103627538, arrivals 123/180. -/
theorem cell16_arrivals :
    iter 123 146103627538 = 1 ∧ iter 180 1314932647841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146103627538 ↔ P 1314932647841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 146103627538 ≠ iter k 1314932647841 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1935: u = 224419 + 1935*262144 = 507473059, B = 292304482066, arrivals 127/143. -/
theorem cell17_arrivals :
    iter 127 292304482066 = 1 ∧ iter 143 2630740338593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292304482066 ↔ P 2630740338593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 292304482066 = iter 142 2630740338593 := by
  decide +kernel
/-- Cell 18 at j = 1935: u = 93347 + 1935*524288 = 1014590627, B = 584404201234, arrivals 182/182. -/
theorem cell18_arrivals :
    iter 182 584404201234 = 1 ∧ iter 182 5259637811105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584404201234 ↔ P 5259637811105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 154, value 1262. -/
theorem cell18_meet : iter 154 584404201234 = iter 154 5259637811105 := by
  decide +kernel
/-- Cell 28 at j = 1935: u = 409824419 + 1935*452984832 = 876935474339, B = 505114833219346, arrivals 233/252. -/
theorem cell28_arrivals :
    iter 233 505114833219346 = 1 ∧ iter 252 4546033498974113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505114833219346 ↔ P 4546033498974113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 505114833219346 ≠ iter k 4546033498974113 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1935: [0, 4, 9, 10, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2229202 ≠ iter k 20062817 ∧
    iter k 35676946 ≠ iter k 321092513 ∧
    iter k 1141698322 ≠ iter k 10275284897 ∧
    iter k 2282712850 ≠ iter k 20544415649 ∧
    iter k 18262814482 ≠ iter k 164365330337 ∧
    iter k 146103627538 ≠ iter k 1314932647841 ∧
    iter k 505114833219346 ≠ iter k 4546033498974113 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1935
