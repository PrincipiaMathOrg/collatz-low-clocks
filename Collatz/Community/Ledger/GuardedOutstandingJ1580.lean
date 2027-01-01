set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1580.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1580, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1580 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1580.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1580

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










/-- Cell 0 at j = 1580: u = 0 + 1580*2 = 3160, B = 1820242, arrivals 75/211. -/
theorem cell0_arrivals :
    iter 75 1820242 = 1 ∧ iter 211 16382177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1820242 ↔ P 16382177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 210, value 2. -/
theorem cell0_meet : iter 210 1820242 = iter 210 16382177 := by
  decide +kernel
/-- Cell 1 at j = 1580: u = 1 + 1580*4 = 6321, B = 3640978, arrivals 171/79. -/
theorem cell1_arrivals :
    iter 171 3640978 = 1 ∧ iter 79 32768801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3640978 ↔ P 32768801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 170, value 2. -/
theorem cell1_meet : iter 170 3640978 = iter 170 32768801 := by
  decide +kernel
/-- Cell 2 at j = 1580: u = 7 + 1580*8 = 12647, B = 7284754, arrivals 134/126. -/
theorem cell2_arrivals :
    iter 134 7284754 = 1 ∧ iter 126 65562785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7284754 ↔ P 65562785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7284754 = iter 133 65562785 := by
  decide +kernel
/-- Cell 3 at j = 1580: u = 11 + 1580*16 = 25291, B = 14567698, arrivals 78/135. -/
theorem cell3_arrivals :
    iter 78 14567698 = 1 ∧ iter 135 131109281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14567698 ↔ P 131109281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14567698 ≠ iter k 131109281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1580: u = 19 + 1580*32 = 50579, B = 29133586, arrivals 174/109. -/
theorem cell4_arrivals :
    iter 174 29133586 = 1 ∧ iter 109 262202273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29133586 ↔ P 262202273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29133586 ≠ iter k 262202273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1580: u = 3 + 1580*64 = 101123, B = 58246930, arrivals 305/305. -/
theorem cell5_arrivals :
    iter 305 58246930 = 1 ∧ iter 305 524222369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58246930 ↔ P 524222369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 583787. -/
theorem cell5_meet : iter 32 58246930 = iter 32 524222369 := by
  decide +kernel
/-- Cell 6 at j = 1580: u = 99 + 1580*128 = 202339, B = 116547346, arrivals 149/149. -/
theorem cell6_arrivals :
    iter 149 116547346 = 1 ∧ iter 149 1048926113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116547346 ↔ P 1048926113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 9844787. -/
theorem cell6_meet : iter 21 116547346 = iter 21 1048926113 := by
  decide +kernel
/-- Cell 7 at j = 1580: u = 35 + 1580*256 = 404515, B = 233000722, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 233000722 = 1 ∧ iter 82 2097006497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233000722 ↔ P 2097006497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23326382. -/
theorem cell7_meet : iter 16 233000722 = iter 16 2097006497 := by
  decide +kernel
/-- Cell 8 at j = 1580: u = 419 + 1580*512 = 809379, B = 466202386, arrivals 197/197. -/
theorem cell8_arrivals :
    iter 197 466202386 = 1 ∧ iter 197 4195821473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466202386 ↔ P 4195821473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 106, value 81200. -/
theorem cell8_meet : iter 106 466202386 = iter 106 4195821473 := by
  decide +kernel
/-- Cell 9 at j = 1580: u = 675 + 1580*1024 = 1618595, B = 932310802, arrivals 87/136. -/
theorem cell9_arrivals :
    iter 87 932310802 = 1 ∧ iter 136 8390797217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932310802 ↔ P 8390797217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 932310802 ≠ iter k 8390797217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1580: u = 163 + 1580*2048 = 3236003, B = 1863937810, arrivals 88/88. -/
theorem cell10_arrivals :
    iter 88 1863937810 = 1 ∧ iter 88 16775440289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1863937810 ↔ P 16775440289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 55, value 4871. -/
theorem cell10_meet : iter 55 1863937810 = iter 55 16775440289 := by
  decide +kernel
/-- Cell 11 at j = 1580: u = 1187 + 1580*4096 = 6472867, B = 3728371474, arrivals 219/219. -/
theorem cell11_arrivals :
    iter 219 3728371474 = 1 ∧ iter 219 33555343265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3728371474 ↔ P 33555343265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 24911975. -/
theorem cell11_meet : iter 31 3728371474 = iter 31 33555343265 := by
  decide +kernel
/-- Cell 12 at j = 1580: u = 7331 + 1580*8192 = 12950691, B = 7459598098, arrivals 163/201. -/
theorem cell12_arrivals :
    iter 163 7459598098 = 1 ∧ iter 201 67136382881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7459598098 ↔ P 67136382881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 200, value 2. -/
theorem cell12_meet : iter 200 7459598098 = iter 200 67136382881 := by
  decide +kernel
/-- Cell 13 at j = 1580: u = 3235 + 1580*16384 = 25889955, B = 14912614162, arrivals 118/172. -/
theorem cell13_arrivals :
    iter 118 14912614162 = 1 ∧ iter 172 134213527457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14912614162 ↔ P 134213527457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 171, value 2. -/
theorem cell13_meet : iter 171 14912614162 = iter 171 134213527457 := by
  decide +kernel
/-- Cell 14 at j = 1580: u = 11427 + 1580*32768 = 51784867, B = 29828083474, arrivals 92/184. -/
theorem cell14_arrivals :
    iter 92 29828083474 = 1 ∧ iter 184 268452751265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29828083474 ↔ P 268452751265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 29828083474 = iter 183 268452751265 := by
  decide +kernel
/-- Cell 16 at j = 1580: u = 27811 + 1580*131072 = 207121571, B = 119302024978, arrivals 227/167. -/
theorem cell16_arrivals :
    iter 227 119302024978 = 1 ∧ iter 167 1073718224801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119302024978 ↔ P 1073718224801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 119302024978 = iter 226 1073718224801 := by
  decide +kernel
/-- Cell 17 at j = 1580: u = 224419 + 1580*262144 = 414411939, B = 238701276946, arrivals 149/160. -/
theorem cell17_arrivals :
    iter 149 238701276946 = 1 ∧ iter 160 2148311492513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238701276946 ↔ P 2148311492513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 238701276946 ≠ iter k 2148311492513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1580: u = 93347 + 1580*524288 = 828468387, B = 477197790994, arrivals 229/196. -/
theorem cell18_arrivals :
    iter 229 477197790994 = 1 ∧ iter 196 4294780118945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477197790994 ↔ P 4294780118945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 477197790994 ≠ iter k 4294780118945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1580: u = 409824419 + 1580*452984832 = 716125858979, B = 412488494771986, arrivals 250/250. -/
theorem cell28_arrivals :
    iter 250 412488494771986 = 1 ∧ iter 250 3712396452947873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412488494771986 ↔ P 3712396452947873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 13110441644. -/
theorem cell28_meet : iter 72 412488494771986 = iter 72 3712396452947873 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1580: [3, 4, 9, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14567698 ≠ iter k 131109281 ∧
    iter k 29133586 ≠ iter k 262202273 ∧
    iter k 932310802 ≠ iter k 8390797217 ∧
    iter k 238701276946 ≠ iter k 2148311492513 ∧
    iter k 477197790994 ≠ iter k 4294780118945 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1580
