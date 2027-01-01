set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1804.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1804, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1804 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1804.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1804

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










/-- Cell 0 at j = 1804: u = 0 + 1804*2 = 3608, B = 2078290, arrivals 121/148. -/
theorem cell0_arrivals :
    iter 121 2078290 = 1 ∧ iter 148 18704609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2078290 ↔ P 18704609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2078290 ≠ iter k 18704609 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1804: u = 1 + 1804*4 = 7217, B = 4157074, arrivals 103/122. -/
theorem cell1_arrivals :
    iter 103 4157074 = 1 ∧ iter 122 37413665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4157074 ↔ P 37413665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4157074 ≠ iter k 37413665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1804: u = 7 + 1804*8 = 14439, B = 8316946, arrivals 123/112. -/
theorem cell2_arrivals :
    iter 123 8316946 = 1 ∧ iter 112 74852513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8316946 ↔ P 74852513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8316946 ≠ iter k 74852513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1804: u = 11 + 1804*16 = 28875, B = 16632082, arrivals 197/94. -/
theorem cell3_arrivals :
    iter 197 16632082 = 1 ∧ iter 94 149688737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16632082 ↔ P 149688737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16632082 ≠ iter k 149688737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1804: u = 19 + 1804*32 = 57747, B = 33262354, arrivals 125/125. -/
theorem cell4_arrivals :
    iter 125 33262354 = 1 ∧ iter 125 299361185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33262354 ↔ P 299361185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 96, value 911. -/
theorem cell4_meet : iter 96 33262354 = iter 96 299361185 := by
  decide +kernel
/-- Cell 5 at j = 1804: u = 3 + 1804*64 = 115459, B = 66504466, arrivals 199/145. -/
theorem cell5_arrivals :
    iter 199 66504466 = 1 ∧ iter 145 598540193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66504466 ↔ P 598540193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 198, value 2. -/
theorem cell5_meet : iter 198 66504466 = iter 198 598540193 := by
  decide +kernel
/-- Cell 6 at j = 1804: u = 99 + 1804*128 = 231011, B = 133062418, arrivals 127/127. -/
theorem cell6_arrivals :
    iter 127 133062418 = 1 ∧ iter 127 1197561761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133062418 ↔ P 1197561761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 7493213. -/
theorem cell6_meet : iter 20 133062418 = iter 20 1197561761 := by
  decide +kernel
/-- Cell 7 at j = 1804: u = 35 + 1804*256 = 461859, B = 266030866, arrivals 201/201. -/
theorem cell7_arrivals :
    iter 201 266030866 = 1 ∧ iter 201 2394277793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266030866 ↔ P 2394277793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26633126. -/
theorem cell7_meet : iter 16 266030866 = iter 16 2394277793 := by
  decide +kernel
/-- Cell 8 at j = 1804: u = 419 + 1804*512 = 924067, B = 532262674, arrivals 72/129. -/
theorem cell8_arrivals :
    iter 72 532262674 = 1 ∧ iter 129 4790364065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532262674 ↔ P 4790364065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 532262674 ≠ iter k 4790364065 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1804: u = 675 + 1804*1024 = 1847971, B = 1064431378, arrivals 130/230. -/
theorem cell9_arrivals :
    iter 130 1064431378 = 1 ∧ iter 230 9579882401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064431378 ↔ P 9579882401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 229, value 2. -/
theorem cell9_meet : iter 229 1064431378 = iter 229 9579882401 := by
  decide +kernel
/-- Cell 10 at j = 1804: u = 163 + 1804*2048 = 3694755, B = 2128178962, arrivals 158/131. -/
theorem cell10_arrivals :
    iter 158 2128178962 = 1 ∧ iter 131 19153610657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2128178962 ↔ P 19153610657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2128178962 ≠ iter k 19153610657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1804: u = 1187 + 1804*4096 = 7390371, B = 4256853778, arrivals 75/308. -/
theorem cell11_arrivals :
    iter 75 4256853778 = 1 ∧ iter 308 38311684001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4256853778 ↔ P 38311684001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4256853778 ≠ iter k 38311684001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1804: u = 7331 + 1804*8192 = 14785699, B = 8516562706, arrivals 103/152. -/
theorem cell12_arrivals :
    iter 103 8516562706 = 1 ∧ iter 152 76649064353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8516562706 ↔ P 76649064353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8516562706 ≠ iter k 76649064353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1804: u = 3235 + 1804*16384 = 29559971, B = 17026543378, arrivals 202/202. -/
theorem cell13_arrivals :
    iter 202 17026543378 = 1 ∧ iter 202 153238890401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17026543378 ↔ P 153238890401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 104, value 439337. -/
theorem cell13_meet : iter 104 17026543378 = iter 104 153238890401 := by
  decide +kernel
/-- Cell 14 at j = 1804: u = 11427 + 1804*32768 = 59124899, B = 34055941906, arrivals 119/208. -/
theorem cell14_arrivals :
    iter 119 34055941906 = 1 ∧ iter 208 306503477153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34055941906 ↔ P 306503477153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34055941906 ≠ iter k 306503477153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1804: u = 27811 + 1804*131072 = 236481699, B = 136213458706, arrivals 210/137. -/
theorem cell16_arrivals :
    iter 210 136213458706 = 1 ∧ iter 137 1225921128353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136213458706 ↔ P 1225921128353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 136213458706 ≠ iter k 1225921128353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1804: u = 224419 + 1804*262144 = 473132195, B = 272524144402, arrivals 138/173. -/
theorem cell17_arrivals :
    iter 138 272524144402 = 1 ∧ iter 173 2452717299617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272524144402 ↔ P 2452717299617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 272524144402 ≠ iter k 2452717299617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1804: u = 93347 + 1804*524288 = 945908899, B = 544843525906, arrivals 239/139. -/
theorem cell18_arrivals :
    iter 239 544843525906 = 1 ∧ iter 139 4903591733153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544843525906 ↔ P 4903591733153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 238, value 2. -/
theorem cell18_meet : iter 238 544843525906 = iter 238 4903591733153 := by
  decide +kernel
/-- Cell 28 at j = 1804: u = 409824419 + 1804*452984832 = 817594461347, B = 470934409735954, arrivals 163/179. -/
theorem cell28_arrivals :
    iter 163 470934409735954 = 1 ∧ iter 179 4238409687623585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470934409735954 ↔ P 4238409687623585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 178, value 2. -/
theorem cell28_meet : iter 178 470934409735954 = iter 178 4238409687623585 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1804: [0, 1, 2, 3, 8, 10, 11, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2078290 ≠ iter k 18704609 ∧
    iter k 4157074 ≠ iter k 37413665 ∧
    iter k 8316946 ≠ iter k 74852513 ∧
    iter k 16632082 ≠ iter k 149688737 ∧
    iter k 532262674 ≠ iter k 4790364065 ∧
    iter k 2128178962 ≠ iter k 19153610657 ∧
    iter k 4256853778 ≠ iter k 38311684001 ∧
    iter k 8516562706 ≠ iter k 76649064353 ∧
    iter k 34055941906 ≠ iter k 306503477153 ∧
    iter k 136213458706 ≠ iter k 1225921128353 ∧
    iter k 272524144402 ≠ iter k 2452717299617 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1804
