set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3795.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3795, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3795 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3795.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3795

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










/-- Cell 0 at j = 3795: u = 0 + 3795*2 = 7590, B = 4371922, arrivals 65/176. -/
theorem cell0_arrivals :
    iter 65 4371922 = 1 ∧ iter 176 39347297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4371922 ↔ P 39347297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4371922 ≠ iter k 39347297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3795: u = 1 + 3795*4 = 15181, B = 8744338, arrivals 101/177. -/
theorem cell1_arrivals :
    iter 101 8744338 = 1 ∧ iter 177 78699041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8744338 ↔ P 78699041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8744338 = iter 176 78699041 := by
  decide +kernel
/-- Cell 2 at j = 3795: u = 7 + 3795*8 = 30367, B = 17491474, arrivals 140/140. -/
theorem cell2_arrivals :
    iter 140 17491474 = 1 ∧ iter 140 157423265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17491474 ↔ P 157423265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 131483. -/
theorem cell2_meet : iter 34 17491474 = iter 34 157423265 := by
  decide +kernel
/-- Cell 3 at j = 3795: u = 11 + 3795*16 = 60731, B = 34981138, arrivals 141/103. -/
theorem cell3_arrivals :
    iter 141 34981138 = 1 ∧ iter 103 314830241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34981138 ↔ P 314830241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 34981138 = iter 140 314830241 := by
  decide +kernel
/-- Cell 4 at j = 3795: u = 19 + 3795*32 = 121459, B = 69960466, arrivals 123/169. -/
theorem cell4_arrivals :
    iter 123 69960466 = 1 ∧ iter 169 629644193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69960466 ↔ P 629644193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 69960466 = iter 168 629644193 := by
  decide +kernel
/-- Cell 5 at j = 3795: u = 3 + 3795*64 = 242883, B = 139900690, arrivals 135/119. -/
theorem cell5_arrivals :
    iter 135 139900690 = 1 ∧ iter 119 1259106209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139900690 ↔ P 1259106209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 139900690 = iter 134 1259106209 := by
  decide +kernel
/-- Cell 6 at j = 3795: u = 99 + 3795*128 = 485859, B = 279854866, arrivals 171/106. -/
theorem cell6_arrivals :
    iter 171 279854866 = 1 ∧ iter 106 2518693793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279854866 ↔ P 2518693793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 279854866 ≠ iter k 2518693793 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3795: u = 35 + 3795*256 = 971555, B = 559615762, arrivals 183/183. -/
theorem cell7_arrivals :
    iter 183 559615762 = 1 ∧ iter 183 5036541857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559615762 ↔ P 5036541857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 189083585. -/
theorem cell7_meet : iter 19 559615762 = iter 19 5036541857 := by
  decide +kernel
/-- Cell 8 at j = 3795: u = 419 + 3795*512 = 1943459, B = 1119432466, arrivals 146/192. -/
theorem cell8_arrivals :
    iter 146 1119432466 = 1 ∧ iter 192 10074892193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1119432466 ↔ P 10074892193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 191, value 2. -/
theorem cell8_meet : iter 191 1119432466 = iter 191 10074892193 := by
  decide +kernel
/-- Cell 9 at j = 3795: u = 675 + 3795*1024 = 3886755, B = 2238770962, arrivals 74/193. -/
theorem cell9_arrivals :
    iter 74 2238770962 = 1 ∧ iter 193 20148938657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2238770962 ↔ P 20148938657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2238770962 ≠ iter k 20148938657 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3795: u = 163 + 3795*2048 = 7772323, B = 4476858130, arrivals 186/213. -/
theorem cell10_arrivals :
    iter 186 4476858130 = 1 ∧ iter 213 40291723169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4476858130 ↔ P 40291723169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4476858130 ≠ iter k 40291723169 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3795: u = 1187 + 3795*4096 = 15545507, B = 8954212114, arrivals 187/157. -/
theorem cell11_arrivals :
    iter 187 8954212114 = 1 ∧ iter 157 80587909025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8954212114 ↔ P 80587909025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8954212114 = iter 186 80587909025 := by
  decide +kernel
/-- Cell 12 at j = 3795: u = 7331 + 3795*8192 = 31095971, B = 17911279378, arrivals 158/226. -/
theorem cell12_arrivals :
    iter 158 17911279378 = 1 ∧ iter 226 161201514401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17911279378 ↔ P 161201514401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 225, value 2. -/
theorem cell12_meet : iter 225 17911279378 = iter 225 161201514401 := by
  decide +kernel
/-- Cell 13 at j = 3795: u = 3235 + 3795*16384 = 62180515, B = 35815976722, arrivals 189/227. -/
theorem cell13_arrivals :
    iter 189 35815976722 = 1 ∧ iter 227 322343790497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35815976722 ↔ P 322343790497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 35815976722 = iter 226 322343790497 := by
  decide +kernel
/-- Cell 14 at j = 3795: u = 11427 + 3795*32768 = 124365987, B = 71634808594, arrivals 128/209. -/
theorem cell14_arrivals :
    iter 128 71634808594 = 1 ∧ iter 209 644713277345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71634808594 ↔ P 644713277345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71634808594 ≠ iter k 644713277345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3795: u = 27811 + 3795*131072 = 497446051, B = 286528925458, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 286528925458 = 1 ∧ iter 154 2578760329121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286528925458 ↔ P 2578760329121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 1276339376. -/
theorem cell16_meet : iter 30 286528925458 = iter 30 2578760329121 := by
  decide +kernel
/-- Cell 17 at j = 3795: u = 224419 + 3795*262144 = 995060899, B = 573155077906, arrivals 201/182. -/
theorem cell17_arrivals :
    iter 201 573155077906 = 1 ∧ iter 182 5158395701153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573155077906 ↔ P 5158395701153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 573155077906 ≠ iter k 5158395701153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3795: u = 93347 + 3795*524288 = 1989766307, B = 1146105392914, arrivals 164/194. -/
theorem cell18_arrivals :
    iter 164 1146105392914 = 1 ∧ iter 194 10314948536225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1146105392914 ↔ P 10314948536225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1146105392914 = iter 193 10314948536225 := by
  decide +kernel
/-- Cell 28 at j = 3795: u = 409824419 + 3795*452984832 = 1719487261859, B = 990424662830866, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 990424662830866 = 1 ∧ iter 180 8913821965477793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990424662830866 ↔ P 8913821965477793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 104, value 11685395. -/
theorem cell28_meet : iter 104 990424662830866 = iter 104 8913821965477793 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3795: [0, 6, 9, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4371922 ≠ iter k 39347297 ∧
    iter k 279854866 ≠ iter k 2518693793 ∧
    iter k 2238770962 ≠ iter k 20148938657 ∧
    iter k 4476858130 ≠ iter k 40291723169 ∧
    iter k 71634808594 ≠ iter k 644713277345 ∧
    iter k 573155077906 ≠ iter k 5158395701153 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3795
