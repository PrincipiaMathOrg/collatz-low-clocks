set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 928.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 928, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 928 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 928.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ928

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










/-- Cell 0 at j = 928: u = 0 + 928*2 = 1856, B = 1069138, arrivals 163/155. -/
theorem cell0_arrivals :
    iter 163 1069138 = 1 ∧ iter 155 9622241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069138 ↔ P 9622241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 1069138 = iter 162 9622241 := by
  decide +kernel
/-- Cell 1 at j = 928: u = 1 + 928*4 = 3713, B = 2138770, arrivals 99/91. -/
theorem cell1_arrivals :
    iter 99 2138770 = 1 ∧ iter 91 19248929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2138770 ↔ P 19248929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 2138770 = iter 98 19248929 := by
  decide +kernel
/-- Cell 2 at j = 928: u = 7 + 928*8 = 7431, B = 4280338, arrivals 68/184. -/
theorem cell2_arrivals :
    iter 68 4280338 = 1 ∧ iter 184 38523041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4280338 ↔ P 38523041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 183, value 2. -/
theorem cell2_meet : iter 183 4280338 = iter 183 38523041 := by
  decide +kernel
/-- Cell 3 at j = 928: u = 11 + 928*16 = 14859, B = 8558866, arrivals 166/101. -/
theorem cell3_arrivals :
    iter 166 8558866 = 1 ∧ iter 101 77029793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8558866 ↔ P 77029793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8558866 ≠ iter k 77029793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 928: u = 19 + 928*32 = 29715, B = 17115922, arrivals 159/205. -/
theorem cell4_arrivals :
    iter 159 17115922 = 1 ∧ iter 205 154043297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17115922 ↔ P 154043297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 204, value 2. -/
theorem cell4_meet : iter 204 17115922 = iter 204 154043297 := by
  decide +kernel
/-- Cell 5 at j = 928: u = 3 + 928*64 = 59395, B = 34211602, arrivals 87/87. -/
theorem cell5_arrivals :
    iter 87 34211602 = 1 ∧ iter 87 307904417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34211602 ↔ P 307904417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 65834714. -/
theorem cell5_meet : iter 26 34211602 = iter 26 307904417 := by
  decide +kernel
/-- Cell 6 at j = 928: u = 99 + 928*128 = 118883, B = 68476690, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 68476690 = 1 ∧ iter 123 616290209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68476690 ↔ P 616290209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 3088415. -/
theorem cell6_meet : iter 33 68476690 = iter 33 616290209 := by
  decide +kernel
/-- Cell 7 at j = 928: u = 35 + 928*256 = 237603, B = 136859410, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 136859410 = 1 ∧ iter 127 1231734689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136859410 ↔ P 1231734689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13701395. -/
theorem cell7_meet : iter 16 136859410 = iter 16 1231734689 := by
  decide +kernel
/-- Cell 8 at j = 928: u = 419 + 928*512 = 475555, B = 273919762, arrivals 74/74. -/
theorem cell8_arrivals :
    iter 74 273919762 = 1 ∧ iter 74 2465277857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273919762 ↔ P 2465277857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 20567180. -/
theorem cell8_meet : iter 18 273919762 = iter 18 2465277857 := by
  decide +kernel
/-- Cell 9 at j = 928: u = 675 + 928*1024 = 950947, B = 547745554, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 547745554 = 1 ∧ iter 164 4929709985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547745554 ↔ P 4929709985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 86, value 776. -/
theorem cell9_meet : iter 86 547745554 = iter 86 4929709985 := by
  decide +kernel
/-- Cell 10 at j = 928: u = 163 + 928*2048 = 1900707, B = 1094807314, arrivals 165/160. -/
theorem cell10_arrivals :
    iter 165 1094807314 = 1 ∧ iter 160 9853265825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094807314 ↔ P 9853265825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1094807314 ≠ iter k 9853265825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 928: u = 1187 + 928*4096 = 3802275, B = 2190110482, arrivals 128/128. -/
theorem cell11_arrivals :
    iter 128 2190110482 = 1 ∧ iter 128 19710994337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2190110482 ↔ P 19710994337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 7813469. -/
theorem cell11_meet : iter 43 2190110482 = iter 43 19710994337 := by
  decide +kernel
/-- Cell 12 at j = 928: u = 7331 + 928*8192 = 7609507, B = 4383076114, arrivals 110/194. -/
theorem cell12_arrivals :
    iter 110 4383076114 = 1 ∧ iter 194 39447685025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4383076114 ↔ P 39447685025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 4383076114 = iter 193 39447685025 := by
  decide +kernel
/-- Cell 13 at j = 928: u = 3235 + 928*16384 = 15207587, B = 8759570194, arrivals 133/187. -/
theorem cell13_arrivals :
    iter 133 8759570194 = 1 ∧ iter 187 78836131745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8759570194 ↔ P 78836131745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 8759570194 = iter 186 78836131745 := by
  decide +kernel
/-- Cell 14 at j = 928: u = 11427 + 928*32768 = 30420131, B = 17521995538, arrivals 131/104. -/
theorem cell14_arrivals :
    iter 131 17521995538 = 1 ∧ iter 104 157697959841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17521995538 ↔ P 157697959841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17521995538 ≠ iter k 157697959841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 928: u = 27811 + 928*131072 = 121662627, B = 70077673234, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 70077673234 = 1 ∧ iter 152 630699059105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70077673234 ↔ P 630699059105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 80183990. -/
theorem cell16_meet : iter 70 70077673234 = iter 70 630699059105 := by
  decide +kernel
/-- Cell 17 at j = 928: u = 224419 + 928*262144 = 243494051, B = 140252573458, arrivals 172/180. -/
theorem cell17_arrivals :
    iter 172 140252573458 = 1 ∧ iter 180 1262273161121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140252573458 ↔ P 1262273161121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 140252573458 = iter 179 1262273161121 := by
  decide +kernel
/-- Cell 18 at j = 928: u = 93347 + 928*524288 = 486632611, B = 280300384018, arrivals 200/200. -/
theorem cell18_arrivals :
    iter 200 280300384018 = 1 ∧ iter 200 2522703456161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280300384018 ↔ P 2522703456161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 19775459. -/
theorem cell18_meet : iter 55 280300384018 = iter 55 2522703456161 := by
  decide +kernel
/-- Cell 28 at j = 928: u = 409824419 + 928*452984832 = 420779748515, B = 242369135144722, arrivals 319/216. -/
theorem cell28_arrivals :
    iter 319 242369135144722 = 1 ∧ iter 216 2181322216302497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242369135144722 ↔ P 2181322216302497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 242369135144722 ≠ iter k 2181322216302497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 928: [3, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8558866 ≠ iter k 77029793 ∧
    iter k 1094807314 ≠ iter k 9853265825 ∧
    iter k 17521995538 ≠ iter k 157697959841 ∧
    iter k 242369135144722 ≠ iter k 2181322216302497 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ928
