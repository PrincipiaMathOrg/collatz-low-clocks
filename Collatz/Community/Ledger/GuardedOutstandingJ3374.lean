set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3374.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3374, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3374 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3374.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3374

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










/-- Cell 0 at j = 3374: u = 0 + 3374*2 = 6748, B = 3886930, arrivals 149/141. -/
theorem cell0_arrivals :
    iter 149 3886930 = 1 ∧ iter 141 34982369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3886930 ↔ P 34982369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 3886930 = iter 148 34982369 := by
  decide +kernel
/-- Cell 1 at j = 3374: u = 1 + 3374*4 = 13497, B = 7774354, arrivals 188/142. -/
theorem cell1_arrivals :
    iter 188 7774354 = 1 ∧ iter 142 69969185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7774354 ↔ P 69969185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 187, value 2. -/
theorem cell1_meet : iter 187 7774354 = iter 187 69969185 := by
  decide +kernel
/-- Cell 2 at j = 3374: u = 7 + 3374*8 = 26999, B = 15551506, arrivals 162/97. -/
theorem cell2_arrivals :
    iter 162 15551506 = 1 ∧ iter 97 139963553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15551506 ↔ P 139963553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15551506 ≠ iter k 139963553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3374: u = 11 + 3374*16 = 53995, B = 31101202, arrivals 182/182. -/
theorem cell3_arrivals :
    iter 182 31101202 = 1 ∧ iter 182 279910817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31101202 ↔ P 279910817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 842582. -/
theorem cell3_meet : iter 48 31101202 = iter 48 279910817 := by
  decide +kernel
/-- Cell 4 at j = 3374: u = 19 + 3374*32 = 107987, B = 62200594, arrivals 145/145. -/
theorem cell4_arrivals :
    iter 145 62200594 = 1 ∧ iter 145 559805345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62200594 ↔ P 559805345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 311708. -/
theorem cell4_meet : iter 33 62200594 = iter 33 559805345 := by
  decide +kernel
/-- Cell 5 at j = 3374: u = 3 + 3374*64 = 215939, B = 124380946, arrivals 146/165. -/
theorem cell5_arrivals :
    iter 146 124380946 = 1 ∧ iter 165 1119428513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124380946 ↔ P 1119428513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 124380946 ≠ iter k 1119428513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3374: u = 99 + 3374*128 = 431971, B = 248815378, arrivals 166/128. -/
theorem cell6_arrivals :
    iter 166 248815378 = 1 ∧ iter 128 2239338401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248815378 ↔ P 2239338401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 248815378 = iter 165 2239338401 := by
  decide +kernel
/-- Cell 7 at j = 3374: u = 35 + 3374*256 = 863779, B = 497536786, arrivals 110/75. -/
theorem cell7_arrivals :
    iter 110 497536786 = 1 ∧ iter 75 4477831073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497536786 ↔ P 4477831073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 497536786 ≠ iter k 4477831073 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3374: u = 419 + 3374*512 = 1727907, B = 995274514, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 995274514 = 1 ∧ iter 149 8957470625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995274514 ↔ P 8957470625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 112094813. -/
theorem cell8_meet : iter 19 995274514 = iter 19 8957470625 := by
  decide +kernel
/-- Cell 9 at j = 3374: u = 675 + 3374*1024 = 3455651, B = 1990455058, arrivals 158/104. -/
theorem cell9_arrivals :
    iter 158 1990455058 = 1 ∧ iter 104 17914095521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1990455058 ↔ P 17914095521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 1990455058 = iter 157 17914095521 := by
  decide +kernel
/-- Cell 10 at j = 3374: u = 163 + 3374*2048 = 6910115, B = 3980226322, arrivals 159/227. -/
theorem cell10_arrivals :
    iter 159 3980226322 = 1 ∧ iter 227 35822036897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3980226322 ↔ P 35822036897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 226, value 2. -/
theorem cell10_meet : iter 226 3980226322 = iter 226 35822036897 := by
  decide +kernel
/-- Cell 11 at j = 3374: u = 1187 + 3374*4096 = 13821091, B = 7960948498, arrivals 160/328. -/
theorem cell11_arrivals :
    iter 160 7960948498 = 1 ∧ iter 328 71648536481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7960948498 ↔ P 71648536481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 327, value 2. -/
theorem cell11_meet : iter 327 7960948498 = iter 327 71648536481 := by
  decide +kernel
/-- Cell 12 at j = 3374: u = 7331 + 3374*8192 = 27647139, B = 15924752146, arrivals 172/191. -/
theorem cell12_arrivals :
    iter 172 15924752146 = 1 ∧ iter 191 143322769313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15924752146 ↔ P 143322769313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15924752146 ≠ iter k 143322769313 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3374: u = 3235 + 3374*16384 = 55282851, B = 31842922258, arrivals 211/211. -/
theorem cell13_arrivals :
    iter 211 31842922258 = 1 ∧ iter 211 286586300321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31842922258 ↔ P 286586300321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 140, value 13898. -/
theorem cell13_meet : iter 140 31842922258 = iter 140 286586300321 := by
  decide +kernel
/-- Cell 14 at j = 3374: u = 11427 + 3374*32768 = 110570659, B = 63688699666, arrivals 155/231. -/
theorem cell14_arrivals :
    iter 155 63688699666 = 1 ∧ iter 231 573198296993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63688699666 ↔ P 573198296993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 63688699666 = iter 230 573198296993 := by
  decide +kernel
/-- Cell 16 at j = 3374: u = 27811 + 3374*131072 = 442264739, B = 254744489746, arrivals 157/138. -/
theorem cell16_arrivals :
    iter 157 254744489746 = 1 ∧ iter 138 2292700407713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254744489746 ↔ P 2292700407713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 254744489746 ≠ iter k 2292700407713 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3374: u = 224419 + 3374*262144 = 884698275, B = 509586206482, arrivals 177/302. -/
theorem cell17_arrivals :
    iter 177 509586206482 = 1 ∧ iter 302 4586275858337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509586206482 ↔ P 4586275858337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 509586206482 ≠ iter k 4586275858337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3374: u = 93347 + 3374*524288 = 1769041059, B = 1018967650066, arrivals 135/178. -/
theorem cell18_arrivals :
    iter 135 1018967650066 = 1 ∧ iter 178 9170708850593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018967650066 ↔ P 9170708850593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1018967650066 ≠ iter k 9170708850593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3374: u = 409824419 + 3374*452984832 = 1528780647587, B = 880577653010194, arrivals 240/256. -/
theorem cell28_arrivals :
    iter 240 880577653010194 = 1 ∧ iter 256 7925198877091745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 880577653010194 ↔ P 7925198877091745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 255, value 2. -/
theorem cell28_meet : iter 255 880577653010194 = iter 255 7925198877091745 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3374: [2, 5, 7, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15551506 ≠ iter k 139963553 ∧
    iter k 124380946 ≠ iter k 1119428513 ∧
    iter k 497536786 ≠ iter k 4477831073 ∧
    iter k 15924752146 ≠ iter k 143322769313 ∧
    iter k 254744489746 ≠ iter k 2292700407713 ∧
    iter k 509586206482 ≠ iter k 4586275858337 ∧
    iter k 1018967650066 ≠ iter k 9170708850593 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3374
