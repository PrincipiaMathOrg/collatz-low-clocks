set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3984.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3984, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3984 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3984.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3984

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










/-- Cell 0 at j = 3984: u = 0 + 3984*2 = 7968, B = 4589650, arrivals 127/127. -/
theorem cell0_arrivals :
    iter 127 4589650 = 1 ∧ iter 127 41306849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4589650 ↔ P 41306849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 436151. -/
theorem cell0_meet : iter 24 4589650 = iter 24 41306849 := by
  decide +kernel
/-- Cell 1 at j = 3984: u = 1 + 3984*4 = 15937, B = 9179794, arrivals 82/147. -/
theorem cell1_arrivals :
    iter 82 9179794 = 1 ∧ iter 147 82618145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9179794 ↔ P 82618145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9179794 ≠ iter k 82618145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3984: u = 7 + 3984*8 = 31879, B = 18362386, arrivals 75/94. -/
theorem cell2_arrivals :
    iter 75 18362386 = 1 ∧ iter 94 165261473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18362386 ↔ P 165261473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18362386 ≠ iter k 165261473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3984: u = 11 + 3984*16 = 63755, B = 36722962, arrivals 130/95. -/
theorem cell3_arrivals :
    iter 130 36722962 = 1 ∧ iter 95 330506657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36722962 ↔ P 330506657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36722962 ≠ iter k 330506657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3984: u = 19 + 3984*32 = 127507, B = 73444114, arrivals 96/131. -/
theorem cell4_arrivals :
    iter 96 73444114 = 1 ∧ iter 131 660997025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73444114 ↔ P 660997025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73444114 ≠ iter k 660997025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3984: u = 3 + 3984*64 = 254979, B = 146867986, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 146867986 = 1 ∧ iter 159 1321811873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146867986 ↔ P 1321811873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 14147156. -/
theorem cell5_meet : iter 43 146867986 = iter 43 1321811873 := by
  decide +kernel
/-- Cell 6 at j = 3984: u = 99 + 3984*128 = 510051, B = 293789458, arrivals 171/133. -/
theorem cell6_arrivals :
    iter 171 293789458 = 1 ∧ iter 133 2644105121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293789458 ↔ P 2644105121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 293789458 = iter 170 2644105121 := by
  decide +kernel
/-- Cell 7 at j = 3984: u = 35 + 3984*256 = 1019939, B = 587484946, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 587484946 = 1 ∧ iter 161 5287364513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587484946 ↔ P 5287364513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 58814831. -/
theorem cell7_meet : iter 16 587484946 = iter 16 5287364513 := by
  decide +kernel
/-- Cell 8 at j = 3984: u = 419 + 3984*512 = 2040227, B = 1175170834, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1175170834 = 1 ∧ iter 173 10576537505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175170834 ↔ P 10576537505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 88237334. -/
theorem cell8_meet : iter 18 1175170834 = iter 18 10576537505 := by
  decide +kernel
/-- Cell 9 at j = 3984: u = 675 + 3984*1024 = 4080291, B = 2350247698, arrivals 220/163. -/
theorem cell9_arrivals :
    iter 220 2350247698 = 1 ∧ iter 163 21152229281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2350247698 ↔ P 21152229281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2350247698 ≠ iter k 21152229281 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3984: u = 163 + 3984*2048 = 8159395, B = 4699811602, arrivals 137/221. -/
theorem cell10_arrivals :
    iter 137 4699811602 = 1 ∧ iter 221 42298304417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4699811602 ↔ P 42298304417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 220, value 2. -/
theorem cell10_meet : iter 220 4699811602 = iter 220 42298304417 := by
  decide +kernel
/-- Cell 11 at j = 3984: u = 1187 + 3984*4096 = 16319651, B = 9400119058, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 9400119058 = 1 ∧ iter 138 84601071521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9400119058 ↔ P 84601071521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 120, value 101. -/
theorem cell11_meet : iter 120 9400119058 = iter 120 84601071521 := by
  decide +kernel
/-- Cell 12 at j = 3984: u = 7331 + 3984*8192 = 32644259, B = 18803093266, arrivals 104/185. -/
theorem cell12_arrivals :
    iter 104 18803093266 = 1 ∧ iter 185 169227839393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18803093266 ↔ P 169227839393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18803093266 ≠ iter k 169227839393 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3984: u = 3235 + 3984*16384 = 65277091, B = 37599604498, arrivals 140/224. -/
theorem cell13_arrivals :
    iter 140 37599604498 = 1 ∧ iter 224 338396440481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37599604498 ↔ P 338396440481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 37599604498 = iter 223 338396440481 := by
  decide +kernel
/-- Cell 14 at j = 3984: u = 11427 + 3984*32768 = 130559139, B = 75202064146, arrivals 106/168. -/
theorem cell14_arrivals :
    iter 106 75202064146 = 1 ∧ iter 168 676818577313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75202064146 ↔ P 676818577313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 75202064146 = iter 167 676818577313 := by
  decide +kernel
/-- Cell 16 at j = 3984: u = 27811 + 3984*131072 = 522218659, B = 300797947666, arrivals 227/227. -/
theorem cell16_arrivals :
    iter 227 300797947666 = 1 ∧ iter 227 2707181528993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300797947666 ↔ P 2707181528993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 132, value 5123. -/
theorem cell16_meet : iter 132 300797947666 = iter 132 2707181528993 := by
  decide +kernel
/-- Cell 17 at j = 3984: u = 224419 + 3984*262144 = 1044606115, B = 601693122322, arrivals 182/144. -/
theorem cell17_arrivals :
    iter 182 601693122322 = 1 ∧ iter 144 5415238100897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601693122322 ↔ P 5415238100897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 601693122322 = iter 181 5415238100897 := by
  decide +kernel
/-- Cell 18 at j = 3984: u = 93347 + 3984*524288 = 2088856739, B = 1203181481746, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 1203181481746 = 1 ∧ iter 202 10828633335713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203181481746 ↔ P 10828633335713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 4715867. -/
theorem cell18_meet : iter 56 1203181481746 = iter 56 10828633335713 := by
  decide +kernel
/-- Cell 28 at j = 3984: u = 409824419 + 3984*452984832 = 1805101395107, B = 1039738403581714, arrivals 150/150. -/
theorem cell28_arrivals :
    iter 150 1039738403581714 = 1 ∧ iter 150 9357645632235425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039738403581714 ↔ P 9357645632235425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 274769236568. -/
theorem cell28_meet : iter 42 1039738403581714 = iter 42 9357645632235425 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3984: [1, 2, 3, 4, 9, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9179794 ≠ iter k 82618145 ∧
    iter k 18362386 ≠ iter k 165261473 ∧
    iter k 36722962 ≠ iter k 330506657 ∧
    iter k 73444114 ≠ iter k 660997025 ∧
    iter k 2350247698 ≠ iter k 21152229281 ∧
    iter k 18803093266 ≠ iter k 169227839393 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3984
