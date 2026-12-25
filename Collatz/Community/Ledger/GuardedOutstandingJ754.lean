set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 754.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 754, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 754 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 754.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ754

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










/-- Cell 0 at j = 754: u = 0 + 754*2 = 1508, B = 868690, arrivals 123/123. -/
theorem cell0_arrivals :
    iter 123 868690 = 1 ∧ iter 123 7818209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 868690 ↔ P 7818209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 4898. -/
theorem cell0_meet : iter 36 868690 = iter 36 7818209 := by
  decide +kernel
/-- Cell 1 at j = 754: u = 1 + 754*4 = 3017, B = 1737874, arrivals 105/132. -/
theorem cell1_arrivals :
    iter 105 1737874 = 1 ∧ iter 132 15640865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1737874 ↔ P 15640865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1737874 ≠ iter k 15640865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 754: u = 7 + 754*8 = 6039, B = 3478546, arrivals 136/144. -/
theorem cell2_arrivals :
    iter 136 3478546 = 1 ∧ iter 144 31306913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3478546 ↔ P 31306913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 3478546 = iter 143 31306913 := by
  decide +kernel
/-- Cell 3 at j = 754: u = 11 + 754*16 = 12075, B = 6955282, arrivals 107/107. -/
theorem cell3_arrivals :
    iter 107 6955282 = 1 ∧ iter 107 62597537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6955282 ↔ P 62597537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 4718. -/
theorem cell3_meet : iter 66 6955282 = iter 66 62597537 := by
  decide +kernel
/-- Cell 4 at j = 754: u = 19 + 754*32 = 24147, B = 13908754, arrivals 70/92. -/
theorem cell4_arrivals :
    iter 70 13908754 = 1 ∧ iter 92 125178785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13908754 ↔ P 125178785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 91, value 2. -/
theorem cell4_meet : iter 91 13908754 = iter 91 125178785 := by
  decide +kernel
/-- Cell 5 at j = 754: u = 3 + 754*64 = 48259, B = 27797266, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 27797266 = 1 ∧ iter 166 250175393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27797266 ↔ P 250175393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 2228807. -/
theorem cell5_meet : iter 29 27797266 = iter 29 250175393 := by
  decide +kernel
/-- Cell 6 at j = 754: u = 99 + 754*128 = 96611, B = 55648018, arrivals 121/194. -/
theorem cell6_arrivals :
    iter 121 55648018 = 1 ∧ iter 194 500832161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55648018 ↔ P 500832161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 55648018 ≠ iter k 500832161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 754: u = 35 + 754*256 = 193059, B = 111202066, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 111202066 = 1 ∧ iter 149 1000818593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111202066 ↔ P 1000818593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 52, value 188291. -/
theorem cell7_meet : iter 52 111202066 = iter 52 1000818593 := by
  decide +kernel
/-- Cell 8 at j = 754: u = 419 + 754*512 = 386467, B = 222605074, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 222605074 = 1 ∧ iter 161 2003445665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222605074 ↔ P 2003445665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 37607024. -/
theorem cell8_meet : iter 20 222605074 = iter 20 2003445665 := by
  decide +kernel
/-- Cell 9 at j = 754: u = 675 + 754*1024 = 772771, B = 445116178, arrivals 151/151. -/
theorem cell9_arrivals :
    iter 151 445116178 = 1 ∧ iter 151 4006045601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445116178 ↔ P 4006045601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 15862115. -/
theorem cell9_meet : iter 27 445116178 = iter 27 4006045601 := by
  decide +kernel
/-- Cell 10 at j = 754: u = 163 + 754*2048 = 1544355, B = 889548562, arrivals 160/152. -/
theorem cell10_arrivals :
    iter 160 889548562 = 1 ∧ iter 152 8005937057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889548562 ↔ P 8005937057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 889548562 = iter 159 8005937057 := by
  decide +kernel
/-- Cell 11 at j = 754: u = 1187 + 754*4096 = 3089571, B = 1779592978, arrivals 142/218. -/
theorem cell11_arrivals :
    iter 142 1779592978 = 1 ∧ iter 218 16016336801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1779592978 ↔ P 16016336801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 217, value 2. -/
theorem cell11_meet : iter 217 1779592978 = iter 217 16016336801 := by
  decide +kernel
/-- Cell 12 at j = 754: u = 7331 + 754*8192 = 6184099, B = 3562041106, arrivals 116/219. -/
theorem cell12_arrivals :
    iter 116 3562041106 = 1 ∧ iter 219 32058369953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3562041106 ↔ P 32058369953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3562041106 ≠ iter k 32058369953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 754: u = 3235 + 754*16384 = 12356771, B = 7117500178, arrivals 144/220. -/
theorem cell13_arrivals :
    iter 144 7117500178 = 1 ∧ iter 220 64057501601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7117500178 ↔ P 64057501601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 7117500178 = iter 219 64057501601 := by
  decide +kernel
/-- Cell 14 at j = 754: u = 11427 + 754*32768 = 24718499, B = 14237855506, arrivals 145/145. -/
theorem cell14_arrivals :
    iter 145 14237855506 = 1 ∧ iter 145 128140699553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14237855506 ↔ P 128140699553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 55, value 111611. -/
theorem cell14_meet : iter 55 14237855506 = iter 55 128140699553 := by
  decide +kernel
/-- Cell 16 at j = 754: u = 27811 + 754*131072 = 98856099, B = 56941113106, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 56941113106 = 1 ∧ iter 147 512470017953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56941113106 ↔ P 512470017953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 22571543. -/
theorem cell16_meet : iter 43 56941113106 = iter 43 512470017953 := by
  decide +kernel
/-- Cell 17 at j = 754: u = 224419 + 754*262144 = 197880995, B = 113979453202, arrivals 121/151. -/
theorem cell17_arrivals :
    iter 121 113979453202 = 1 ∧ iter 151 1025815078817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113979453202 ↔ P 1025815078817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 150, value 2. -/
theorem cell17_meet : iter 150 113979453202 = iter 150 1025815078817 := by
  decide +kernel
/-- Cell 18 at j = 754: u = 93347 + 754*524288 = 395406499, B = 227754143506, arrivals 225/168. -/
theorem cell18_arrivals :
    iter 225 227754143506 = 1 ∧ iter 168 2049787291553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227754143506 ↔ P 2049787291553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 227754143506 ≠ iter k 2049787291553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 754: u = 409824419 + 754*452984832 = 341960387747, B = 196969183342354, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 196969183342354 = 1 ∧ iter 230 1772722650081185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196969183342354 ↔ P 1772722650081185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 78, value 97819130. -/
theorem cell28_meet : iter 78 196969183342354 = iter 78 1772722650081185 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 754: [1, 6, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1737874 ≠ iter k 15640865 ∧
    iter k 55648018 ≠ iter k 500832161 ∧
    iter k 3562041106 ≠ iter k 32058369953 ∧
    iter k 227754143506 ≠ iter k 2049787291553 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ754
