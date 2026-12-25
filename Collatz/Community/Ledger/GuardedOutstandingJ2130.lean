set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2130.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2130, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2130 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2130.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2130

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










/-- Cell 0 at j = 2130: u = 0 + 2130*2 = 4260, B = 2453842, arrivals 69/142. -/
theorem cell0_arrivals :
    iter 69 2453842 = 1 ∧ iter 142 22084577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2453842 ↔ P 22084577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2453842 ≠ iter k 22084577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2130: u = 1 + 2130*4 = 8521, B = 4908178, arrivals 127/154. -/
theorem cell1_arrivals :
    iter 127 4908178 = 1 ∧ iter 154 44173601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4908178 ↔ P 44173601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4908178 ≠ iter k 44173601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2130: u = 7 + 2130*8 = 17047, B = 9819154, arrivals 201/128. -/
theorem cell2_arrivals :
    iter 201 9819154 = 1 ∧ iter 128 88372385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9819154 ↔ P 88372385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9819154 ≠ iter k 88372385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2130: u = 11 + 2130*16 = 34091, B = 19636498, arrivals 110/129. -/
theorem cell3_arrivals :
    iter 110 19636498 = 1 ∧ iter 129 176728481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19636498 ↔ P 176728481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19636498 ≠ iter k 176728481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2130: u = 19 + 2130*32 = 68179, B = 39271186, arrivals 100/222. -/
theorem cell4_arrivals :
    iter 100 39271186 = 1 ∧ iter 222 353440673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39271186 ↔ P 353440673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 221, value 2. -/
theorem cell4_meet : iter 221 39271186 = iter 221 353440673 := by
  decide +kernel
/-- Cell 5 at j = 2130: u = 3 + 2130*64 = 136323, B = 78522130, arrivals 150/158. -/
theorem cell5_arrivals :
    iter 150 78522130 = 1 ∧ iter 158 706699169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78522130 ↔ P 706699169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 78522130 = iter 157 706699169 := by
  decide +kernel
/-- Cell 6 at j = 2130: u = 99 + 2130*128 = 272739, B = 157097746, arrivals 121/224. -/
theorem cell6_arrivals :
    iter 121 157097746 = 1 ∧ iter 224 1413879713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157097746 ↔ P 1413879713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 157097746 ≠ iter k 1413879713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2130: u = 35 + 2130*256 = 545315, B = 314101522, arrivals 263/103. -/
theorem cell7_arrivals :
    iter 263 314101522 = 1 ∧ iter 103 2826913697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314101522 ↔ P 2826913697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 262, value 2. -/
theorem cell7_meet : iter 262 314101522 = iter 262 2826913697 := by
  decide +kernel
/-- Cell 8 at j = 2130: u = 419 + 2130*512 = 1090979, B = 628403986, arrivals 234/234. -/
theorem cell8_arrivals :
    iter 234 628403986 = 1 ∧ iter 234 5655635873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628403986 ↔ P 5655635873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 106162913. -/
theorem cell8_meet : iter 20 628403986 = iter 20 5655635873 := by
  decide +kernel
/-- Cell 9 at j = 2130: u = 675 + 2130*1024 = 2181795, B = 1256714002, arrivals 208/208. -/
theorem cell9_arrivals :
    iter 208 1256714002 = 1 ∧ iter 208 11310426017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1256714002 ↔ P 11310426017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 201528587. -/
theorem cell9_meet : iter 28 1256714002 = iter 28 11310426017 := by
  decide +kernel
/-- Cell 10 at j = 2130: u = 163 + 2130*2048 = 4362403, B = 2512744210, arrivals 144/125. -/
theorem cell10_arrivals :
    iter 144 2512744210 = 1 ∧ iter 125 22614697889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2512744210 ↔ P 22614697889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2512744210 ≠ iter k 22614697889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2130: u = 1187 + 2130*4096 = 8725667, B = 5025984274, arrivals 107/210. -/
theorem cell11_arrivals :
    iter 107 5025984274 = 1 ∧ iter 210 45233858465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5025984274 ↔ P 45233858465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5025984274 ≠ iter k 45233858465 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2130: u = 7331 + 2130*8192 = 17456291, B = 10054823698, arrivals 406/230. -/
theorem cell12_arrivals :
    iter 406 10054823698 = 1 ∧ iter 230 90493413281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10054823698 ↔ P 90493413281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 405, value 2. -/
theorem cell12_meet : iter 405 10054823698 = iter 405 90493413281 := by
  decide +kernel
/-- Cell 13 at j = 2130: u = 3235 + 2130*16384 = 34901155, B = 20103065362, arrivals 93/269. -/
theorem cell13_arrivals :
    iter 93 20103065362 = 1 ∧ iter 269 180927588257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20103065362 ↔ P 180927588257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 268, value 2. -/
theorem cell13_meet : iter 268 20103065362 = iter 268 180927588257 := by
  decide +kernel
/-- Cell 14 at j = 2130: u = 11427 + 2130*32768 = 69807267, B = 40208985874, arrivals 129/140. -/
theorem cell14_arrivals :
    iter 129 40208985874 = 1 ∧ iter 140 361880872865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40208985874 ↔ P 361880872865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40208985874 ≠ iter k 361880872865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2130: u = 27811 + 2130*131072 = 279211171, B = 160825634578, arrivals 272/188. -/
theorem cell16_arrivals :
    iter 272 160825634578 = 1 ∧ iter 188 1447430711201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160825634578 ↔ P 1447430711201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 271, value 2. -/
theorem cell16_meet : iter 271 160825634578 = iter 271 1447430711201 := by
  decide +kernel
/-- Cell 17 at j = 2130: u = 224419 + 2130*262144 = 558591139, B = 321748496146, arrivals 189/197. -/
theorem cell17_arrivals :
    iter 189 321748496146 = 1 ∧ iter 197 2895736465313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321748496146 ↔ P 2895736465313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 321748496146 = iter 196 2895736465313 := by
  decide +kernel
/-- Cell 18 at j = 2130: u = 93347 + 2130*524288 = 1116826787, B = 643292229394, arrivals 274/274. -/
theorem cell18_arrivals :
    iter 274 643292229394 = 1 ∧ iter 274 5789630064545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 643292229394 ↔ P 5789630064545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 117, value 164126. -/
theorem cell18_meet : iter 117 643292229394 = iter 117 5789630064545 := by
  decide +kernel
/-- Cell 28 at j = 2130: u = 409824419 + 2130*452984832 = 965267516579, B = 555994089549586, arrivals 260/260. -/
theorem cell28_arrivals :
    iter 260 555994089549586 = 1 ∧ iter 260 5003946805946273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555994089549586 ↔ P 5003946805946273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 139, value 8219. -/
theorem cell28_meet : iter 139 555994089549586 = iter 139 5003946805946273 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2130: [0, 1, 2, 3, 6, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2453842 ≠ iter k 22084577 ∧
    iter k 4908178 ≠ iter k 44173601 ∧
    iter k 9819154 ≠ iter k 88372385 ∧
    iter k 19636498 ≠ iter k 176728481 ∧
    iter k 157097746 ≠ iter k 1413879713 ∧
    iter k 2512744210 ≠ iter k 22614697889 ∧
    iter k 5025984274 ≠ iter k 45233858465 ∧
    iter k 40208985874 ≠ iter k 361880872865 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2130
