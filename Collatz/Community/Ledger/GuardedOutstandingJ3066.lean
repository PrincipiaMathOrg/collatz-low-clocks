set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3066.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3066, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3066 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3066.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3066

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










/-- Cell 0 at j = 3066: u = 0 + 3066*2 = 6132, B = 3532114, arrivals 125/144. -/
theorem cell0_arrivals :
    iter 125 3532114 = 1 ∧ iter 144 31789025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3532114 ↔ P 31789025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3532114 ≠ iter k 31789025 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3066: u = 1 + 3066*4 = 12265, B = 7064722, arrivals 99/99. -/
theorem cell1_arrivals :
    iter 99 7064722 = 1 ∧ iter 99 63582497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7064722 ↔ P 63582497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 530453. -/
theorem cell1_meet : iter 18 7064722 = iter 18 63582497 := by
  decide +kernel
/-- Cell 2 at j = 3066: u = 7 + 3066*8 = 24535, B = 14132242, arrivals 100/146. -/
theorem cell2_arrivals :
    iter 100 14132242 = 1 ∧ iter 146 127190177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14132242 ↔ P 127190177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 14132242 = iter 145 127190177 := by
  decide +kernel
/-- Cell 3 at j = 3066: u = 11 + 3066*16 = 49067, B = 28262674, arrivals 90/128. -/
theorem cell3_arrivals :
    iter 90 28262674 = 1 ∧ iter 128 254364065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28262674 ↔ P 254364065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 28262674 = iter 127 254364065 := by
  decide +kernel
/-- Cell 4 at j = 3066: u = 19 + 3066*32 = 98131, B = 56523538, arrivals 102/148. -/
theorem cell4_arrivals :
    iter 102 56523538 = 1 ∧ iter 148 508711841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56523538 ↔ P 508711841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 56523538 = iter 147 508711841 := by
  decide +kernel
/-- Cell 5 at j = 3066: u = 3 + 3066*64 = 196227, B = 113026834, arrivals 149/122. -/
theorem cell5_arrivals :
    iter 149 113026834 = 1 ∧ iter 122 1017241505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113026834 ↔ P 1017241505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113026834 ≠ iter k 1017241505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3066: u = 99 + 3066*128 = 392547, B = 226107154, arrivals 96/93. -/
theorem cell6_arrivals :
    iter 96 226107154 = 1 ∧ iter 93 2034964385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226107154 ↔ P 2034964385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 226107154 ≠ iter k 2034964385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3066: u = 35 + 3066*256 = 784931, B = 452120338, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 452120338 = 1 ∧ iter 151 4069083041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452120338 ↔ P 4069083041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 69, value 4259. -/
theorem cell7_meet : iter 69 452120338 = iter 69 4069083041 := by
  decide +kernel
/-- Cell 8 at j = 3066: u = 419 + 3066*512 = 1570211, B = 904441618, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 904441618 = 1 ∧ iter 98 8139974561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904441618 ↔ P 8139974561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 343792937. -/
theorem cell8_meet : iter 22 904441618 = iter 22 8139974561 := by
  decide +kernel
/-- Cell 9 at j = 3066: u = 675 + 3066*1024 = 3140259, B = 1808789266, arrivals 126/180. -/
theorem cell9_arrivals :
    iter 126 1808789266 = 1 ∧ iter 180 16279103393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1808789266 ↔ P 16279103393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1808789266 = iter 179 16279103393 := by
  decide +kernel
/-- Cell 10 at j = 3066: u = 163 + 3066*2048 = 6279331, B = 3616894738, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 3616894738 = 1 ∧ iter 97 32552052641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3616894738 ↔ P 32552052641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 34, value 9062669. -/
theorem cell10_meet : iter 34 3616894738 = iter 34 32552052641 := by
  decide +kernel
/-- Cell 11 at j = 3066: u = 1187 + 3066*4096 = 12559523, B = 7234285330, arrivals 155/125. -/
theorem cell11_arrivals :
    iter 155 7234285330 = 1 ∧ iter 125 65108567969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7234285330 ↔ P 65108567969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 7234285330 = iter 154 65108567969 := by
  decide +kernel
/-- Cell 12 at j = 3066: u = 7331 + 3066*8192 = 25124003, B = 14471425810, arrivals 202/137. -/
theorem cell12_arrivals :
    iter 202 14471425810 = 1 ∧ iter 137 130242832289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14471425810 ↔ P 130242832289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14471425810 ≠ iter k 130242832289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3066: u = 3235 + 3066*16384 = 50236579, B = 28936269586, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 28936269586 = 1 ∧ iter 127 260426426273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28936269586 ↔ P 260426426273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 20391788. -/
theorem cell13_meet : iter 39 28936269586 = iter 39 260426426273 := by
  decide +kernel
/-- Cell 14 at j = 3066: u = 11427 + 3066*32768 = 100478115, B = 57875394322, arrivals 131/223. -/
theorem cell14_arrivals :
    iter 131 57875394322 = 1 ∧ iter 223 520878548897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57875394322 ↔ P 520878548897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 222, value 2. -/
theorem cell14_meet : iter 222 57875394322 = iter 222 520878548897 := by
  decide +kernel
/-- Cell 16 at j = 3066: u = 27811 + 3066*131072 = 401894563, B = 231491268370, arrivals 141/244. -/
theorem cell16_arrivals :
    iter 141 231491268370 = 1 ∧ iter 244 2083421415329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231491268370 ↔ P 2083421415329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 231491268370 ≠ iter k 2083421415329 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3066: u = 224419 + 3066*262144 = 803957923, B = 463079763730, arrivals 104/188. -/
theorem cell17_arrivals :
    iter 104 463079763730 = 1 ∧ iter 188 4167717873569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463079763730 ↔ P 4167717873569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 463079763730 = iter 187 4167717873569 := by
  decide +kernel
/-- Cell 18 at j = 3066: u = 93347 + 3066*524288 = 1607560355, B = 925954764562, arrivals 132/189. -/
theorem cell18_arrivals :
    iter 132 925954764562 = 1 ∧ iter 189 8333592881057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925954764562 ↔ P 8333592881057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 925954764562 ≠ iter k 8333592881057 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3066: u = 409824419 + 3066*452984832 = 1389261319331, B = 800214519934738, arrivals 297/297. -/
theorem cell28_arrivals :
    iter 297 800214519934738 = 1 ∧ iter 297 7201930679412641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800214519934738 ↔ P 7201930679412641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 100, value 50353202. -/
theorem cell28_meet : iter 100 800214519934738 = iter 100 7201930679412641 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3066: [0, 5, 6, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3532114 ≠ iter k 31789025 ∧
    iter k 113026834 ≠ iter k 1017241505 ∧
    iter k 226107154 ≠ iter k 2034964385 ∧
    iter k 14471425810 ≠ iter k 130242832289 ∧
    iter k 231491268370 ≠ iter k 2083421415329 ∧
    iter k 925954764562 ≠ iter k 8333592881057 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3066
