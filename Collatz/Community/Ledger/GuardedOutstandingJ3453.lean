set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3453.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3453, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3453 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3453.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3453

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










/-- Cell 0 at j = 3453: u = 0 + 3453*2 = 6906, B = 3977938, arrivals 49/111. -/
theorem cell0_arrivals :
    iter 49 3977938 = 1 ∧ iter 111 35801441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3977938 ↔ P 35801441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 3977938 = iter 110 35801441 := by
  decide +kernel
/-- Cell 1 at j = 3453: u = 1 + 3453*4 = 13813, B = 7956370, arrivals 50/150. -/
theorem cell1_arrivals :
    iter 50 7956370 = 1 ∧ iter 150 71607329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7956370 ↔ P 71607329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 7956370 = iter 149 71607329 := by
  decide +kernel
/-- Cell 2 at j = 3453: u = 7 + 3453*8 = 27631, B = 15915538, arrivals 143/170. -/
theorem cell2_arrivals :
    iter 143 15915538 = 1 ∧ iter 170 143239841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15915538 ↔ P 143239841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15915538 ≠ iter k 143239841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3453: u = 11 + 3453*16 = 55259, B = 31829266, arrivals 87/87. -/
theorem cell3_arrivals :
    iter 87 31829266 = 1 ∧ iter 87 286463393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31829266 ↔ P 286463393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 1344314. -/
theorem cell3_meet : iter 22 31829266 = iter 22 286463393 := by
  decide +kernel
/-- Cell 4 at j = 3453: u = 19 + 3453*32 = 110515, B = 63656722, arrivals 191/191. -/
theorem cell4_arrivals :
    iter 191 63656722 = 1 ∧ iter 191 572910497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63656722 ↔ P 572910497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 2871026. -/
theorem cell4_meet : iter 33 63656722 = iter 33 572910497 := by
  decide +kernel
/-- Cell 5 at j = 3453: u = 3 + 3453*64 = 220995, B = 127293202, arrivals 276/230. -/
theorem cell5_arrivals :
    iter 276 127293202 = 1 ∧ iter 230 1145638817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127293202 ↔ P 1145638817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 275, value 2. -/
theorem cell5_meet : iter 275 127293202 = iter 275 1145638817 := by
  decide +kernel
/-- Cell 6 at j = 3453: u = 99 + 3453*128 = 442083, B = 254639890, arrivals 174/147. -/
theorem cell6_arrivals :
    iter 174 254639890 = 1 ∧ iter 147 2291759009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254639890 ↔ P 2291759009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 254639890 ≠ iter k 2291759009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3453: u = 35 + 3453*256 = 884003, B = 509185810, arrivals 167/259. -/
theorem cell7_arrivals :
    iter 167 509185810 = 1 ∧ iter 259 4582672289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509185810 ↔ P 4582672289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 258, value 2. -/
theorem cell7_meet : iter 258 509185810 = iter 258 4582672289 := by
  decide +kernel
/-- Cell 8 at j = 3453: u = 419 + 3453*512 = 1768355, B = 1018572562, arrivals 149/187. -/
theorem cell8_arrivals :
    iter 149 1018572562 = 1 ∧ iter 187 9167153057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018572562 ↔ P 9167153057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 1018572562 = iter 186 9167153057 := by
  decide +kernel
/-- Cell 9 at j = 3453: u = 675 + 3453*1024 = 3536547, B = 2037051154, arrivals 177/150. -/
theorem cell9_arrivals :
    iter 177 2037051154 = 1 ∧ iter 150 18333460385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2037051154 ↔ P 18333460385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2037051154 ≠ iter k 18333460385 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3453: u = 163 + 3453*2048 = 7071907, B = 4073418514, arrivals 197/235. -/
theorem cell10_arrivals :
    iter 197 4073418514 = 1 ∧ iter 235 36660766625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4073418514 ↔ P 36660766625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 234, value 2. -/
theorem cell10_meet : iter 234 4073418514 = iter 234 36660766625 := by
  decide +kernel
/-- Cell 11 at j = 3453: u = 1187 + 3453*4096 = 14144675, B = 8147332882, arrivals 160/122. -/
theorem cell11_arrivals :
    iter 160 8147332882 = 1 ∧ iter 122 73325995937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8147332882 ↔ P 73325995937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 159, value 2. -/
theorem cell11_meet : iter 159 8147332882 = iter 159 73325995937 := by
  decide +kernel
/-- Cell 12 at j = 3453: u = 7331 + 3453*8192 = 28294307, B = 16297520914, arrivals 153/199. -/
theorem cell12_arrivals :
    iter 153 16297520914 = 1 ∧ iter 199 146677688225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16297520914 ↔ P 146677688225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 16297520914 = iter 198 146677688225 := by
  decide +kernel
/-- Cell 13 at j = 3453: u = 3235 + 3453*16384 = 56577187, B = 32588459794, arrivals 124/200. -/
theorem cell13_arrivals :
    iter 124 32588459794 = 1 ∧ iter 200 293296138145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32588459794 ↔ P 293296138145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 32588459794 = iter 199 293296138145 := by
  decide +kernel
/-- Cell 14 at j = 3453: u = 11427 + 3453*32768 = 113159331, B = 65179774738, arrivals 239/239. -/
theorem cell14_arrivals :
    iter 239 65179774738 = 1 ∧ iter 239 586617972641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65179774738 ↔ P 586617972641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 1334. -/
theorem cell14_meet : iter 146 65179774738 = iter 146 586617972641 := by
  decide +kernel
/-- Cell 16 at j = 3453: u = 27811 + 3453*131072 = 452619427, B = 260708790034, arrivals 100/100. -/
theorem cell16_arrivals :
    iter 100 260708790034 = 1 ∧ iter 100 2346379110305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260708790034 ↔ P 2346379110305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 63866. -/
theorem cell16_meet : iter 60 260708790034 = iter 60 2346379110305 := by
  decide +kernel
/-- Cell 17 at j = 3453: u = 224419 + 3453*262144 = 905407651, B = 521514807058, arrivals 185/307. -/
theorem cell17_arrivals :
    iter 185 521514807058 = 1 ∧ iter 307 4693633263521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521514807058 ↔ P 4693633263521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 306, value 2. -/
theorem cell17_meet : iter 306 521514807058 = iter 306 4693633263521 := by
  decide +kernel
/-- Cell 18 at j = 3453: u = 93347 + 3453*524288 = 1810459811, B = 1042824851218, arrivals 205/205. -/
theorem cell18_arrivals :
    iter 205 1042824851218 = 1 ∧ iter 205 9385423660961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042824851218 ↔ P 9385423660961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 109, value 10388. -/
theorem cell18_meet : iter 109 1042824851218 = iter 109 9385423660961 := by
  decide +kernel
/-- Cell 28 at j = 3453: u = 409824419 + 3453*452984832 = 1564566449315, B = 901190274805522, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 901190274805522 = 1 ∧ iter 202 8110712473249697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901190274805522 ↔ P 8110712473249697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 144, value 11240. -/
theorem cell28_meet : iter 144 901190274805522 = iter 144 8110712473249697 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3453: [2, 6, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15915538 ≠ iter k 143239841 ∧
    iter k 254639890 ≠ iter k 2291759009 ∧
    iter k 2037051154 ≠ iter k 18333460385 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ3453
