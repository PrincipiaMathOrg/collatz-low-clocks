set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 585.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 585, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 585 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 585.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ585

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










/-- Cell 0 at j = 585: u = 0 + 585*2 = 1170, B = 674002, arrivals 59/186. -/
theorem cell0_arrivals :
    iter 59 674002 = 1 ∧ iter 186 6066017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674002 ↔ P 6066017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 674002 ≠ iter k 6066017 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 585: u = 1 + 585*4 = 2341, B = 1348498, arrivals 60/60. -/
theorem cell1_arrivals :
    iter 60 1348498 = 1 ∧ iter 60 12136481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1348498 ↔ P 12136481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 40, value 4277. -/
theorem cell1_meet : iter 40 1348498 = iter 40 12136481 := by
  decide +kernel
/-- Cell 2 at j = 585: u = 7 + 585*8 = 4687, B = 2699794, arrivals 93/61. -/
theorem cell2_arrivals :
    iter 93 2699794 = 1 ∧ iter 61 24298145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2699794 ↔ P 24298145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 92, value 2. -/
theorem cell2_meet : iter 92 2699794 = iter 92 24298145 := by
  decide +kernel
/-- Cell 3 at j = 585: u = 11 + 585*16 = 9371, B = 5397778, arrivals 113/94. -/
theorem cell3_arrivals :
    iter 113 5397778 = 1 ∧ iter 94 48580001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5397778 ↔ P 48580001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5397778 ≠ iter k 48580001 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 585: u = 19 + 585*32 = 18739, B = 10793746, arrivals 95/171. -/
theorem cell4_arrivals :
    iter 95 10793746 = 1 ∧ iter 171 97143713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10793746 ↔ P 97143713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 170, value 2. -/
theorem cell4_meet : iter 170 10793746 = iter 170 97143713 := by
  decide +kernel
/-- Cell 5 at j = 585: u = 3 + 585*64 = 37443, B = 21567250, arrivals 172/99. -/
theorem cell5_arrivals :
    iter 172 21567250 = 1 ∧ iter 99 194105249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21567250 ↔ P 194105249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 21567250 ≠ iter k 194105249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 585: u = 99 + 585*128 = 74979, B = 43187986, arrivals 97/97. -/
theorem cell6_arrivals :
    iter 97 43187986 = 1 ∧ iter 97 388691873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43187986 ↔ P 388691873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 7296203. -/
theorem cell6_meet : iter 20 43187986 = iter 20 388691873 := by
  decide +kernel
/-- Cell 7 at j = 585: u = 35 + 585*256 = 149795, B = 86282002, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 86282002 = 1 ∧ iter 90 776538017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86282002 ↔ P 776538017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 12956915. -/
theorem cell7_meet : iter 17 86282002 = iter 17 776538017 := by
  decide +kernel
/-- Cell 8 at j = 585: u = 419 + 585*512 = 299939, B = 172764946, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 172764946 = 1 ∧ iter 110 1554884513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172764946 ↔ P 1554884513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 9729002. -/
theorem cell8_meet : iter 20 172764946 = iter 20 1554884513 := by
  decide +kernel
/-- Cell 9 at j = 585: u = 675 + 585*1024 = 599715, B = 345435922, arrivals 92/92. -/
theorem cell9_arrivals :
    iter 92 345435922 = 1 ∧ iter 92 3108923297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345435922 ↔ P 3108923297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 9726356. -/
theorem cell9_meet : iter 21 345435922 = iter 21 3108923297 := by
  decide +kernel
/-- Cell 10 at j = 585: u = 163 + 585*2048 = 1198243, B = 690188050, arrivals 196/196. -/
theorem cell10_arrivals :
    iter 196 690188050 = 1 ∧ iter 196 6211692449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690188050 ↔ P 6211692449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 90, value 14825. -/
theorem cell10_meet : iter 90 690188050 = iter 90 6211692449 := by
  decide +kernel
/-- Cell 11 at j = 585: u = 1187 + 585*4096 = 2397347, B = 1380871954, arrivals 197/197. -/
theorem cell11_arrivals :
    iter 197 1380871954 = 1 ∧ iter 197 12427847585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1380871954 ↔ P 12427847585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 13839923. -/
theorem cell11_meet : iter 32 1380871954 = iter 32 12427847585 := by
  decide +kernel
/-- Cell 12 at j = 585: u = 7331 + 585*8192 = 4799651, B = 2764599058, arrivals 71/152. -/
theorem cell12_arrivals :
    iter 71 2764599058 = 1 ∧ iter 152 24881391521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2764599058 ↔ P 24881391521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2764599058 ≠ iter k 24881391521 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 585: u = 3235 + 585*16384 = 9587875, B = 5522616082, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 5522616082 = 1 ∧ iter 153 49703544737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5522616082 ↔ P 49703544737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 15567455. -/
theorem cell13_meet : iter 37 5522616082 = iter 37 49703544737 := by
  decide +kernel
/-- Cell 14 at j = 585: u = 11427 + 585*32768 = 19180707, B = 11048087314, arrivals 157/349. -/
theorem cell14_arrivals :
    iter 157 11048087314 = 1 ∧ iter 349 99432785825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11048087314 ↔ P 99432785825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 348, value 2. -/
theorem cell14_meet : iter 348 11048087314 = iter 348 99432785825 := by
  decide +kernel
/-- Cell 16 at j = 585: u = 27811 + 585*131072 = 76704931, B = 44182040338, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 44182040338 = 1 ∧ iter 175 397638363041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44182040338 ↔ P 397638363041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 519515. -/
theorem cell16_meet : iter 56 44182040338 = iter 56 397638363041 := by
  decide +kernel
/-- Cell 17 at j = 585: u = 224419 + 585*262144 = 153578659, B = 88461307666, arrivals 165/149. -/
theorem cell17_arrivals :
    iter 165 88461307666 = 1 ∧ iter 149 796151768993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88461307666 ↔ P 796151768993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 88461307666 = iter 164 796151768993 := by
  decide +kernel
/-- Cell 18 at j = 585: u = 93347 + 585*524288 = 306801827, B = 176717852434, arrivals 161/166. -/
theorem cell18_arrivals :
    iter 161 176717852434 = 1 ∧ iter 166 1590460671905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176717852434 ↔ P 1590460671905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 176717852434 ≠ iter k 1590460671905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 585: u = 409824419 + 585*452984832 = 265405951139, B = 152873827856146, arrivals 293/293. -/
theorem cell28_arrivals :
    iter 293 152873827856146 = 1 ∧ iter 293 1375864450705313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152873827856146 ↔ P 1375864450705313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 818092082351. -/
theorem cell28_meet : iter 44 152873827856146 = iter 44 1375864450705313 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 585: [0, 3, 5, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 674002 ≠ iter k 6066017 ∧
    iter k 5397778 ≠ iter k 48580001 ∧
    iter k 21567250 ≠ iter k 194105249 ∧
    iter k 2764599058 ≠ iter k 24881391521 ∧
    iter k 176717852434 ≠ iter k 1590460671905 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ585
