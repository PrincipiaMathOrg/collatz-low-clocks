set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1402.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1402, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1402 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1402.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1402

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










/-- Cell 0 at j = 1402: u = 0 + 1402*2 = 2804, B = 1615186, arrivals 116/154. -/
theorem cell0_arrivals :
    iter 116 1615186 = 1 ∧ iter 154 14536673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1615186 ↔ P 14536673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 1615186 = iter 153 14536673 := by
  decide +kernel
/-- Cell 1 at j = 1402: u = 1 + 1402*4 = 5609, B = 3230866, arrivals 98/155. -/
theorem cell1_arrivals :
    iter 98 3230866 = 1 ∧ iter 155 29077793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3230866 ↔ P 29077793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3230866 ≠ iter k 29077793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1402: u = 7 + 1402*8 = 11223, B = 6464530, arrivals 137/194. -/
theorem cell2_arrivals :
    iter 137 6464530 = 1 ∧ iter 194 58180769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6464530 ↔ P 58180769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6464530 ≠ iter k 58180769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1402: u = 11 + 1402*16 = 22443, B = 12927250, arrivals 84/130. -/
theorem cell3_arrivals :
    iter 84 12927250 = 1 ∧ iter 130 116345249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12927250 ↔ P 116345249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 12927250 = iter 129 116345249 := by
  decide +kernel
/-- Cell 4 at j = 1402: u = 19 + 1402*32 = 44883, B = 25852690, arrivals 139/158. -/
theorem cell4_arrivals :
    iter 139 25852690 = 1 ∧ iter 158 232674209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25852690 ↔ P 232674209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25852690 ≠ iter k 232674209 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1402: u = 3 + 1402*64 = 89731, B = 51685138, arrivals 113/159. -/
theorem cell5_arrivals :
    iter 113 51685138 = 1 ∧ iter 159 465166241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51685138 ↔ P 465166241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 51685138 = iter 158 465166241 := by
  decide +kernel
/-- Cell 6 at j = 1402: u = 99 + 1402*128 = 179555, B = 103423762, arrivals 236/160. -/
theorem cell6_arrivals :
    iter 236 103423762 = 1 ∧ iter 160 930813857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103423762 ↔ P 930813857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 235, value 2. -/
theorem cell6_meet : iter 235 103423762 = iter 235 930813857 := by
  decide +kernel
/-- Cell 7 at j = 1402: u = 35 + 1402*256 = 358947, B = 206753554, arrivals 264/115. -/
theorem cell7_arrivals :
    iter 264 206753554 = 1 ∧ iter 115 1860781985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206753554 ↔ P 1860781985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 206753554 ≠ iter k 1860781985 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1402: u = 419 + 1402*512 = 718243, B = 413708050, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 413708050 = 1 ∧ iter 124 3723372449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413708050 ↔ P 3723372449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 157257146. -/
theorem cell8_meet : iter 22 413708050 = iter 22 3723372449 := by
  decide +kernel
/-- Cell 9 at j = 1402: u = 675 + 1402*1024 = 1436323, B = 827322130, arrivals 209/139. -/
theorem cell9_arrivals :
    iter 209 827322130 = 1 ∧ iter 139 7445899169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827322130 ↔ P 7445899169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 208, value 2. -/
theorem cell9_meet : iter 208 827322130 = iter 208 7445899169 := by
  decide +kernel
/-- Cell 10 at j = 1402: u = 163 + 1402*2048 = 2871459, B = 1653960466, arrivals 126/224. -/
theorem cell10_arrivals :
    iter 126 1653960466 = 1 ∧ iter 224 14885644193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1653960466 ↔ P 14885644193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 223, value 2. -/
theorem cell10_meet : iter 223 1653960466 = iter 223 14885644193 := by
  decide +kernel
/-- Cell 11 at j = 1402: u = 1187 + 1402*4096 = 5743779, B = 3308416786, arrivals 81/127. -/
theorem cell11_arrivals :
    iter 81 3308416786 = 1 ∧ iter 127 29775751073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3308416786 ↔ P 29775751073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 126, value 2. -/
theorem cell11_meet : iter 126 3308416786 = iter 126 29775751073 := by
  decide +kernel
/-- Cell 12 at j = 1402: u = 7331 + 1402*8192 = 11492515, B = 6619688722, arrivals 120/142. -/
theorem cell12_arrivals :
    iter 120 6619688722 = 1 ∧ iter 142 59577198497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6619688722 ↔ P 59577198497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 6619688722 = iter 141 59577198497 := by
  decide +kernel
/-- Cell 13 at j = 1402: u = 3235 + 1402*16384 = 22973603, B = 13232795410, arrivals 148/167. -/
theorem cell13_arrivals :
    iter 148 13232795410 = 1 ∧ iter 167 119095158689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13232795410 ↔ P 119095158689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13232795410 ≠ iter k 119095158689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1402: u = 11427 + 1402*32768 = 45952163, B = 26468445970, arrivals 168/122. -/
theorem cell14_arrivals :
    iter 168 26468445970 = 1 ∧ iter 122 238216013729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26468445970 ↔ P 238216013729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 26468445970 = iter 167 238216013729 := by
  decide +kernel
/-- Cell 16 at j = 1402: u = 27811 + 1402*131072 = 183790755, B = 105863474962, arrivals 170/216. -/
theorem cell16_arrivals :
    iter 170 105863474962 = 1 ∧ iter 216 952771274657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105863474962 ↔ P 952771274657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 215, value 2. -/
theorem cell16_meet : iter 215 105863474962 = iter 215 952771274657 := by
  decide +kernel
/-- Cell 17 at j = 1402: u = 224419 + 1402*262144 = 367750307, B = 211824176914, arrivals 171/152. -/
theorem cell17_arrivals :
    iter 171 211824176914 = 1 ∧ iter 152 1906417592225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211824176914 ↔ P 1906417592225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 211824176914 ≠ iter k 1906417592225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1402: u = 93347 + 1402*524288 = 735145123, B = 423443590930, arrivals 126/148. -/
theorem cell18_arrivals :
    iter 126 423443590930 = 1 ∧ iter 148 3810992318369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423443590930 ↔ P 3810992318369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 2. -/
theorem cell18_meet : iter 147 423443590930 = iter 147 3810992318369 := by
  decide +kernel
/-- Cell 28 at j = 1402: u = 409824419 + 1402*452984832 = 635494558883, B = 366044865916690, arrivals 131/169. -/
theorem cell28_arrivals :
    iter 131 366044865916690 = 1 ∧ iter 169 3294403793250209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366044865916690 ↔ P 3294403793250209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 168, value 2. -/
theorem cell28_meet : iter 168 366044865916690 = iter 168 3294403793250209 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1402: [1, 2, 4, 7, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3230866 ≠ iter k 29077793 ∧
    iter k 6464530 ≠ iter k 58180769 ∧
    iter k 25852690 ≠ iter k 232674209 ∧
    iter k 206753554 ≠ iter k 1860781985 ∧
    iter k 13232795410 ≠ iter k 119095158689 ∧
    iter k 211824176914 ≠ iter k 1906417592225 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1402
