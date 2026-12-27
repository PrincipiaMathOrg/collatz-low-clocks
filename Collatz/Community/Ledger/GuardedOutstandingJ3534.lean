set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3534.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3534, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3534 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3534.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3534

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










/-- Cell 0 at j = 3534: u = 0 + 3534*2 = 7068, B = 4071250, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 4071250 = 1 ∧ iter 92 36641249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4071250 ↔ P 36641249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 413147. -/
theorem cell0_meet : iter 35 4071250 = iter 35 36641249 := by
  decide +kernel
/-- Cell 1 at j = 3534: u = 1 + 3534*4 = 14137, B = 8142994, arrivals 131/66. -/
theorem cell1_arrivals :
    iter 131 8142994 = 1 ∧ iter 66 73286945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8142994 ↔ P 73286945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8142994 ≠ iter k 73286945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3534: u = 7 + 3534*8 = 28279, B = 16288786, arrivals 132/132. -/
theorem cell2_arrivals :
    iter 132 16288786 = 1 ∧ iter 132 146599073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16288786 ↔ P 146599073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 102, value 1682. -/
theorem cell2_meet : iter 102 16288786 = iter 102 146599073 := by
  decide +kernel
/-- Cell 3 at j = 3534: u = 11 + 3534*16 = 56555, B = 32575762, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 32575762 = 1 ∧ iter 171 293181857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32575762 ↔ P 293181857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 198794. -/
theorem cell3_meet : iter 66 32575762 = iter 66 293181857 := by
  decide +kernel
/-- Cell 4 at j = 3534: u = 19 + 3534*32 = 113107, B = 65149714, arrivals 115/96. -/
theorem cell4_arrivals :
    iter 115 65149714 = 1 ∧ iter 96 586347425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65149714 ↔ P 586347425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65149714 ≠ iter k 586347425 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3534: u = 3 + 3534*64 = 226179, B = 130279186, arrivals 135/173. -/
theorem cell5_arrivals :
    iter 135 130279186 = 1 ∧ iter 173 1172512673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130279186 ↔ P 1172512673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 130279186 = iter 172 1172512673 := by
  decide +kernel
/-- Cell 6 at j = 3534: u = 99 + 3534*128 = 452451, B = 260611858, arrivals 98/166. -/
theorem cell6_arrivals :
    iter 98 260611858 = 1 ∧ iter 166 2345506721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260611858 ↔ P 2345506721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 260611858 = iter 165 2345506721 := by
  decide +kernel
/-- Cell 7 at j = 3534: u = 35 + 3534*256 = 904739, B = 521129746, arrivals 72/137. -/
theorem cell7_arrivals :
    iter 72 521129746 = 1 ∧ iter 137 4690167713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521129746 ↔ P 4690167713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 521129746 ≠ iter k 4690167713 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3534: u = 419 + 3534*512 = 1809827, B = 1042460434, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 1042460434 = 1 ∧ iter 138 9382143905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042460434 ↔ P 9382143905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 117409223. -/
theorem cell8_meet : iter 19 1042460434 = iter 19 9382143905 := by
  decide +kernel
/-- Cell 9 at j = 3534: u = 675 + 3534*1024 = 3619491, B = 2084826898, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2084826898 = 1 ∧ iter 139 18763442081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2084826898 ↔ P 18763442081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 69, value 530111. -/
theorem cell9_meet : iter 69 2084826898 = iter 69 18763442081 := by
  decide +kernel
/-- Cell 10 at j = 3534: u = 163 + 3534*2048 = 7237795, B = 4168970002, arrivals 102/224. -/
theorem cell10_arrivals :
    iter 102 4168970002 = 1 ∧ iter 224 37520730017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4168970002 ↔ P 37520730017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 223, value 2. -/
theorem cell10_meet : iter 223 4168970002 = iter 223 37520730017 := by
  decide +kernel
/-- Cell 11 at j = 3534: u = 1187 + 3534*4096 = 14476451, B = 8338435858, arrivals 76/141. -/
theorem cell11_arrivals :
    iter 76 8338435858 = 1 ∧ iter 141 75045922721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8338435858 ↔ P 75045922721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8338435858 ≠ iter k 75045922721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3534: u = 7331 + 3534*8192 = 28957859, B = 16679726866, arrivals 142/188. -/
theorem cell12_arrivals :
    iter 142 16679726866 = 1 ∧ iter 188 150117541793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16679726866 ↔ P 150117541793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 16679726866 = iter 187 150117541793 := by
  decide +kernel
/-- Cell 13 at j = 3534: u = 3235 + 3534*16384 = 57904291, B = 33352871698, arrivals 246/246. -/
theorem cell13_arrivals :
    iter 246 33352871698 = 1 ∧ iter 246 300175845281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33352871698 ↔ P 300175845281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 16732991. -/
theorem cell13_meet : iter 49 33352871698 = iter 49 300175845281 := by
  decide +kernel
/-- Cell 14 at j = 3534: u = 11427 + 3534*32768 = 115813539, B = 66708598546, arrivals 193/163. -/
theorem cell14_arrivals :
    iter 193 66708598546 = 1 ∧ iter 163 600377386913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66708598546 ↔ P 600377386913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 66708598546 = iter 192 600377386913 := by
  decide +kernel
/-- Cell 16 at j = 3534: u = 27811 + 3534*131072 = 463236259, B = 266824085266, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 266824085266 = 1 ∧ iter 146 2401416767393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266824085266 ↔ P 2401416767393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 124, value 533. -/
theorem cell16_meet : iter 124 266824085266 = iter 124 2401416767393 := by
  decide +kernel
/-- Cell 17 at j = 3534: u = 224419 + 3534*262144 = 926641315, B = 533745397522, arrivals 193/185. -/
theorem cell17_arrivals :
    iter 193 533745397522 = 1 ∧ iter 185 4803708577697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533745397522 ↔ P 4803708577697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 533745397522 = iter 192 4803708577697 := by
  decide +kernel
/-- Cell 18 at j = 3534: u = 93347 + 3534*524288 = 1852927139, B = 1067286032146, arrivals 251/148. -/
theorem cell18_arrivals :
    iter 251 1067286032146 = 1 ∧ iter 148 9605574289313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067286032146 ↔ P 9605574289313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1067286032146 ≠ iter k 9605574289313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3534: u = 409824419 + 3534*452984832 = 1601258220707, B = 922324735127314, arrivals 321/180. -/
theorem cell28_arrivals :
    iter 321 922324735127314 = 1 ∧ iter 180 8300922616145825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922324735127314 ↔ P 8300922616145825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 922324735127314 ≠ iter k 8300922616145825 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3534: [1, 4, 7, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8142994 ≠ iter k 73286945 ∧
    iter k 65149714 ≠ iter k 586347425 ∧
    iter k 521129746 ≠ iter k 4690167713 ∧
    iter k 8338435858 ≠ iter k 75045922721 ∧
    iter k 1067286032146 ≠ iter k 9605574289313 ∧
    iter k 922324735127314 ≠ iter k 8300922616145825 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3534
