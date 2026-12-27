set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2402.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2402, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2402 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2402.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2402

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










/-- Cell 0 at j = 2402: u = 0 + 2402*2 = 4804, B = 2767186, arrivals 131/177. -/
theorem cell0_arrivals :
    iter 131 2767186 = 1 ∧ iter 177 24904673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2767186 ↔ P 24904673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 176, value 2. -/
theorem cell0_meet : iter 176 2767186 = iter 176 24904673 := by
  decide +kernel
/-- Cell 1 at j = 2402: u = 1 + 2402*4 = 9609, B = 5534866, arrivals 56/143. -/
theorem cell1_arrivals :
    iter 56 5534866 = 1 ∧ iter 143 49813793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5534866 ↔ P 49813793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5534866 ≠ iter k 49813793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2402: u = 7 + 2402*8 = 19223, B = 11072530, arrivals 133/152. -/
theorem cell2_arrivals :
    iter 133 11072530 = 1 ∧ iter 152 99652769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11072530 ↔ P 99652769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11072530 ≠ iter k 99652769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2402: u = 11 + 2402*16 = 38443, B = 22143250, arrivals 110/134. -/
theorem cell3_arrivals :
    iter 110 22143250 = 1 ∧ iter 134 199289249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22143250 ↔ P 199289249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 22143250 = iter 133 199289249 := by
  decide +kernel
/-- Cell 4 at j = 2402: u = 19 + 2402*32 = 76883, B = 44284690, arrivals 181/195. -/
theorem cell4_arrivals :
    iter 181 44284690 = 1 ∧ iter 195 398562209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44284690 ↔ P 398562209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 194, value 2. -/
theorem cell4_meet : iter 194 44284690 = iter 194 398562209 := by
  decide +kernel
/-- Cell 5 at j = 2402: u = 3 + 2402*64 = 153731, B = 88549138, arrivals 136/136. -/
theorem cell5_arrivals :
    iter 136 88549138 = 1 ∧ iter 136 796942241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88549138 ↔ P 796942241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 5609828. -/
theorem cell5_meet : iter 23 88549138 = iter 23 796942241 := by
  decide +kernel
/-- Cell 6 at j = 2402: u = 99 + 2402*128 = 307555, B = 177151762, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 177151762 = 1 ∧ iter 113 1594365857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177151762 ↔ P 1594365857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 60, value 284726. -/
theorem cell6_meet : iter 60 177151762 = iter 60 1594365857 := by
  decide +kernel
/-- Cell 7 at j = 2402: u = 35 + 2402*256 = 614947, B = 354209554, arrivals 119/176. -/
theorem cell7_arrivals :
    iter 119 354209554 = 1 ∧ iter 176 3187885985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354209554 ↔ P 3187885985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 354209554 ≠ iter k 3187885985 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2402: u = 419 + 2402*512 = 1230243, B = 708620050, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 708620050 = 1 ∧ iter 93 6377580449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708620050 ↔ P 6377580449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 12626156. -/
theorem cell8_meet : iter 28 708620050 = iter 28 6377580449 := by
  decide +kernel
/-- Cell 9 at j = 2402: u = 675 + 2402*1024 = 2460323, B = 1417146130, arrivals 224/94. -/
theorem cell9_arrivals :
    iter 224 1417146130 = 1 ∧ iter 94 12754315169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1417146130 ↔ P 12754315169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 223, value 2. -/
theorem cell9_meet : iter 223 1417146130 = iter 223 12754315169 := by
  decide +kernel
/-- Cell 10 at j = 2402: u = 163 + 2402*2048 = 4919459, B = 2833608466, arrivals 141/149. -/
theorem cell10_arrivals :
    iter 141 2833608466 = 1 ∧ iter 149 25502476193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2833608466 ↔ P 25502476193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 2833608466 = iter 148 25502476193 := by
  decide +kernel
/-- Cell 11 at j = 2402: u = 1187 + 2402*4096 = 9839779, B = 5667712786, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 5667712786 = 1 ∧ iter 118 51009415073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5667712786 ↔ P 51009415073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 37870130. -/
theorem cell11_meet : iter 31 5667712786 = iter 31 51009415073 := by
  decide +kernel
/-- Cell 12 at j = 2402: u = 7331 + 2402*8192 = 19684515, B = 11338280722, arrivals 162/143. -/
theorem cell12_arrivals :
    iter 162 11338280722 = 1 ∧ iter 143 102044526497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11338280722 ↔ P 102044526497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11338280722 ≠ iter k 102044526497 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2402: u = 3235 + 2402*16384 = 39357603, B = 22669979410, arrivals 120/220. -/
theorem cell13_arrivals :
    iter 120 22669979410 = 1 ∧ iter 220 204029814689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22669979410 ↔ P 204029814689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 22669979410 = iter 219 204029814689 := by
  decide +kernel
/-- Cell 14 at j = 2402: u = 11427 + 2402*32768 = 78720163, B = 45342813970, arrivals 183/191. -/
theorem cell14_arrivals :
    iter 183 45342813970 = 1 ∧ iter 191 408085325729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45342813970 ↔ P 408085325729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 45342813970 = iter 190 408085325729 := by
  decide +kernel
/-- Cell 16 at j = 2402: u = 27811 + 2402*131072 = 314862755, B = 181360946962, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 181360946962 = 1 ∧ iter 155 1632248522657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181360946962 ↔ P 1632248522657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 108, value 32501. -/
theorem cell16_meet : iter 108 181360946962 = iter 108 1632248522657 := by
  decide +kernel
/-- Cell 17 at j = 2402: u = 224419 + 2402*262144 = 629894307, B = 362819120914, arrivals 186/208. -/
theorem cell17_arrivals :
    iter 186 362819120914 = 1 ∧ iter 208 3265372088225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362819120914 ↔ P 3265372088225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 362819120914 = iter 207 3265372088225 := by
  decide +kernel
/-- Cell 18 at j = 2402: u = 93347 + 2402*524288 = 1259433123, B = 725433478930, arrivals 195/225. -/
theorem cell18_arrivals :
    iter 195 725433478930 = 1 ∧ iter 225 6528901310369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725433478930 ↔ P 6528901310369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 725433478930 = iter 224 6528901310369 := by
  decide +kernel
/-- Cell 28 at j = 2402: u = 409824419 + 2402*452984832 = 1088479390883, B = 626964129148690, arrivals 230/322. -/
theorem cell28_arrivals :
    iter 230 626964129148690 = 1 ∧ iter 322 5642677162338209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626964129148690 ↔ P 5642677162338209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 321, value 2. -/
theorem cell28_meet : iter 321 626964129148690 = iter 321 5642677162338209 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2402: [1, 2, 7, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5534866 ≠ iter k 49813793 ∧
    iter k 11072530 ≠ iter k 99652769 ∧
    iter k 354209554 ≠ iter k 3187885985 ∧
    iter k 11338280722 ≠ iter k 102044526497 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2402
