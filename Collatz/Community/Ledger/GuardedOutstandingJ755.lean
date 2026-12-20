set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 755.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 755, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 755 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 755.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ755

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










/-- Cell 0 at j = 755: u = 0 + 755*2 = 1510, B = 869842, arrivals 142/104. -/
theorem cell0_arrivals :
    iter 142 869842 = 1 ∧ iter 104 7828577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869842 ↔ P 7828577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 869842 = iter 141 7828577 := by
  decide +kernel
/-- Cell 1 at j = 755: u = 1 + 755*4 = 3021, B = 1740178, arrivals 124/116. -/
theorem cell1_arrivals :
    iter 124 1740178 = 1 ∧ iter 116 15661601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1740178 ↔ P 15661601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 1740178 = iter 123 15661601 := by
  decide +kernel
/-- Cell 2 at j = 755: u = 7 + 755*8 = 6047, B = 3483154, arrivals 163/106. -/
theorem cell2_arrivals :
    iter 163 3483154 = 1 ∧ iter 106 31348385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3483154 ↔ P 31348385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3483154 ≠ iter k 31348385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 755: u = 11 + 755*16 = 12091, B = 6964498, arrivals 126/107. -/
theorem cell3_arrivals :
    iter 126 6964498 = 1 ∧ iter 107 62680481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6964498 ↔ P 62680481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6964498 ≠ iter k 62680481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 755: u = 19 + 755*32 = 24179, B = 13927186, arrivals 146/211. -/
theorem cell4_arrivals :
    iter 146 13927186 = 1 ∧ iter 211 125344673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13927186 ↔ P 125344673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13927186 ≠ iter k 125344673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 755: u = 3 + 755*64 = 48323, B = 27834130, arrivals 109/139. -/
theorem cell5_arrivals :
    iter 109 27834130 = 1 ∧ iter 139 250507169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27834130 ↔ P 250507169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 27834130 = iter 138 250507169 := by
  decide +kernel
/-- Cell 6 at j = 755: u = 99 + 755*128 = 96739, B = 55721746, arrivals 110/129. -/
theorem cell6_arrivals :
    iter 110 55721746 = 1 ∧ iter 129 501495713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55721746 ↔ P 501495713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 55721746 ≠ iter k 501495713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 755: u = 35 + 755*256 = 193315, B = 111349522, arrivals 233/233. -/
theorem cell7_arrivals :
    iter 233 111349522 = 1 ∧ iter 233 1002145697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111349522 ↔ P 1002145697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 37622900. -/
theorem cell7_meet : iter 19 111349522 = iter 19 1002145697 := by
  decide +kernel
/-- Cell 8 at j = 755: u = 419 + 755*512 = 386979, B = 222899986, arrivals 93/139. -/
theorem cell8_arrivals :
    iter 93 222899986 = 1 ∧ iter 139 2006099873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222899986 ↔ P 2006099873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 138, value 2. -/
theorem cell8_meet : iter 138 222899986 = iter 138 2006099873 := by
  decide +kernel
/-- Cell 9 at j = 755: u = 675 + 755*1024 = 773795, B = 445706002, arrivals 75/113. -/
theorem cell9_arrivals :
    iter 75 445706002 = 1 ∧ iter 113 4011354017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445706002 ↔ P 4011354017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 2. -/
theorem cell9_meet : iter 112 445706002 = iter 112 4011354017 := by
  decide +kernel
/-- Cell 10 at j = 755: u = 163 + 755*2048 = 1546403, B = 890728210, arrivals 133/114. -/
theorem cell10_arrivals :
    iter 133 890728210 = 1 ∧ iter 114 8016553889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890728210 ↔ P 8016553889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 890728210 ≠ iter k 8016553889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 755: u = 1187 + 755*4096 = 3093667, B = 1781952274, arrivals 126/142. -/
theorem cell11_arrivals :
    iter 126 1781952274 = 1 ∧ iter 142 16037570465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1781952274 ↔ P 16037570465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 1781952274 = iter 141 16037570465 := by
  decide +kernel
/-- Cell 12 at j = 755: u = 7331 + 755*8192 = 6192291, B = 3566759698, arrivals 173/257. -/
theorem cell12_arrivals :
    iter 173 3566759698 = 1 ∧ iter 257 32100837281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3566759698 ↔ P 32100837281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 256, value 2. -/
theorem cell12_meet : iter 256 3566759698 = iter 256 32100837281 := by
  decide +kernel
/-- Cell 13 at j = 755: u = 3235 + 755*16384 = 12373155, B = 7126937362, arrivals 117/117. -/
theorem cell13_arrivals :
    iter 117 7126937362 = 1 ∧ iter 117 64142436257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7126937362 ↔ P 64142436257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 81, value 443. -/
theorem cell13_meet : iter 81 7126937362 = iter 81 64142436257 := by
  decide +kernel
/-- Cell 14 at j = 755: u = 11427 + 755*32768 = 24751267, B = 14256729874, arrivals 175/205. -/
theorem cell14_arrivals :
    iter 175 14256729874 = 1 ∧ iter 205 128310568865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14256729874 ↔ P 128310568865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 14256729874 = iter 204 128310568865 := by
  decide +kernel
/-- Cell 16 at j = 755: u = 27811 + 755*131072 = 98987171, B = 57016610578, arrivals 223/147. -/
theorem cell16_arrivals :
    iter 223 57016610578 = 1 ∧ iter 147 513149495201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57016610578 ↔ P 513149495201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 222, value 2. -/
theorem cell16_meet : iter 222 57016610578 = iter 222 513149495201 := by
  decide +kernel
/-- Cell 17 at j = 755: u = 224419 + 755*262144 = 198143139, B = 114130448146, arrivals 121/224. -/
theorem cell17_arrivals :
    iter 121 114130448146 = 1 ∧ iter 224 1027174033313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114130448146 ↔ P 1027174033313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 114130448146 ≠ iter k 1027174033313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 755: u = 93347 + 755*524288 = 395930787, B = 228056133394, arrivals 225/206. -/
theorem cell18_arrivals :
    iter 225 228056133394 = 1 ∧ iter 206 2052505200545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228056133394 ↔ P 2052505200545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 228056133394 ≠ iter k 2052505200545 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 755: u = 409824419 + 755*452984832 = 342413372579, B = 197230102605586, arrivals 249/230. -/
theorem cell28_arrivals :
    iter 249 197230102605586 = 1 ∧ iter 230 1775070923450273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197230102605586 ↔ P 1775070923450273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 197230102605586 ≠ iter k 1775070923450273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 755: [2, 3, 4, 6, 10, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3483154 ≠ iter k 31348385 ∧
    iter k 6964498 ≠ iter k 62680481 ∧
    iter k 13927186 ≠ iter k 125344673 ∧
    iter k 55721746 ≠ iter k 501495713 ∧
    iter k 890728210 ≠ iter k 8016553889 ∧
    iter k 114130448146 ≠ iter k 1027174033313 ∧
    iter k 228056133394 ≠ iter k 2052505200545 ∧
    iter k 197230102605586 ≠ iter k 1775070923450273 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ755
