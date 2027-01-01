set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1053.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1053, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1053 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1053.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1053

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










/-- Cell 0 at j = 1053: u = 0 + 1053*2 = 2106, B = 1213138, arrivals 133/152. -/
theorem cell0_arrivals :
    iter 133 1213138 = 1 ∧ iter 152 10918241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213138 ↔ P 10918241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1213138 ≠ iter k 10918241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1053: u = 1 + 1053*4 = 4213, B = 2426770, arrivals 134/153. -/
theorem cell1_arrivals :
    iter 134 2426770 = 1 ∧ iter 153 21840929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2426770 ↔ P 21840929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2426770 ≠ iter k 21840929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1053: u = 7 + 1053*8 = 8431, B = 4856338, arrivals 130/135. -/
theorem cell2_arrivals :
    iter 130 4856338 = 1 ∧ iter 135 43707041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4856338 ↔ P 43707041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4856338 ≠ iter k 43707041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1053: u = 11 + 1053*16 = 16859, B = 9710866, arrivals 155/109. -/
theorem cell3_arrivals :
    iter 155 9710866 = 1 ∧ iter 109 87397793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9710866 ↔ P 87397793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 9710866 = iter 154 87397793 := by
  decide +kernel
/-- Cell 4 at j = 1053: u = 19 + 1053*32 = 33715, B = 19419922, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 19419922 = 1 ∧ iter 156 174779297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19419922 ↔ P 174779297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 875873. -/
theorem cell4_meet : iter 33 19419922 = iter 33 174779297 := by
  decide +kernel
/-- Cell 5 at j = 1053: u = 3 + 1053*64 = 67395, B = 38819602, arrivals 119/203. -/
theorem cell5_arrivals :
    iter 119 38819602 = 1 ∧ iter 203 349376417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38819602 ↔ P 349376417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 202, value 2. -/
theorem cell5_meet : iter 202 38819602 = iter 202 349376417 := by
  decide +kernel
/-- Cell 6 at j = 1053: u = 99 + 1053*128 = 134883, B = 77692690, arrivals 158/85. -/
theorem cell6_arrivals :
    iter 158 77692690 = 1 ∧ iter 85 699234209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77692690 ↔ P 699234209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 77692690 ≠ iter k 699234209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1053: u = 35 + 1053*256 = 269603, B = 155291410, arrivals 243/159. -/
theorem cell7_arrivals :
    iter 243 155291410 = 1 ∧ iter 159 1397622689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155291410 ↔ P 1397622689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 242, value 2. -/
theorem cell7_meet : iter 242 155291410 = iter 242 1397622689 := by
  decide +kernel
/-- Cell 8 at j = 1053: u = 419 + 1053*512 = 539555, B = 310783762, arrivals 141/236. -/
theorem cell8_arrivals :
    iter 141 310783762 = 1 ∧ iter 236 2797053857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310783762 ↔ P 2797053857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 310783762 ≠ iter k 2797053857 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1053: u = 675 + 1053*1024 = 1078947, B = 621473554, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 621473554 = 1 ∧ iter 161 5593261985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621473554 ↔ P 5593261985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 57, value 295958. -/
theorem cell9_meet : iter 57 621473554 = iter 57 5593261985 := by
  decide +kernel
/-- Cell 10 at j = 1053: u = 163 + 1053*2048 = 2156707, B = 1242263314, arrivals 162/200. -/
theorem cell10_arrivals :
    iter 162 1242263314 = 1 ∧ iter 200 11180369825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1242263314 ↔ P 11180369825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 1242263314 = iter 199 11180369825 := by
  decide +kernel
/-- Cell 11 at j = 1053: u = 1187 + 1053*4096 = 4314275, B = 2485022482, arrivals 209/239. -/
theorem cell11_arrivals :
    iter 209 2485022482 = 1 ∧ iter 239 22365202337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2485022482 ↔ P 22365202337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 238, value 2. -/
theorem cell11_meet : iter 238 2485022482 = iter 238 22365202337 := by
  decide +kernel
/-- Cell 12 at j = 1053: u = 7331 + 1053*8192 = 8633507, B = 4972900114, arrivals 145/240. -/
theorem cell12_arrivals :
    iter 145 4972900114 = 1 ∧ iter 240 44756101025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4972900114 ↔ P 44756101025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4972900114 ≠ iter k 44756101025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1053: u = 3235 + 1053*16384 = 17255587, B = 9939218194, arrivals 203/241. -/
theorem cell13_arrivals :
    iter 203 9939218194 = 1 ∧ iter 241 89452963745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9939218194 ↔ P 89452963745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 240, value 2. -/
theorem cell13_meet : iter 240 9939218194 = iter 240 89452963745 := by
  decide +kernel
/-- Cell 14 at j = 1053: u = 11427 + 1053*32768 = 34516131, B = 19881291538, arrivals 93/93. -/
theorem cell14_arrivals :
    iter 93 19881291538 = 1 ∧ iter 93 178931623841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19881291538 ↔ P 178931623841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 62, value 98624. -/
theorem cell14_meet : iter 62 19881291538 = iter 62 178931623841 := by
  decide +kernel
/-- Cell 16 at j = 1053: u = 27811 + 1053*131072 = 138046627, B = 79514857234, arrivals 168/176. -/
theorem cell16_arrivals :
    iter 168 79514857234 = 1 ∧ iter 176 715633715105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79514857234 ↔ P 715633715105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 79514857234 = iter 175 715633715105 := by
  decide +kernel
/-- Cell 17 at j = 1053: u = 224419 + 1053*262144 = 276262051, B = 159126941458, arrivals 253/169. -/
theorem cell17_arrivals :
    iter 253 159126941458 = 1 ∧ iter 169 1432142473121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159126941458 ↔ P 1432142473121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 252, value 2. -/
theorem cell17_meet : iter 252 159126941458 = iter 252 1432142473121 := by
  decide +kernel
/-- Cell 18 at j = 1053: u = 93347 + 1053*524288 = 552168611, B = 318049120018, arrivals 162/227. -/
theorem cell18_arrivals :
    iter 162 318049120018 = 1 ∧ iter 227 2862442080161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318049120018 ↔ P 2862442080161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 318049120018 ≠ iter k 2862442080161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1053: u = 409824419 + 1053*452984832 = 477402852515, B = 274984043048722, arrivals 151/194. -/
theorem cell28_arrivals :
    iter 151 274984043048722 = 1 ∧ iter 194 2474856387438497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274984043048722 ↔ P 2474856387438497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 274984043048722 ≠ iter k 2474856387438497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1053: [0, 1, 2, 6, 8, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1213138 ≠ iter k 10918241 ∧
    iter k 2426770 ≠ iter k 21840929 ∧
    iter k 4856338 ≠ iter k 43707041 ∧
    iter k 77692690 ≠ iter k 699234209 ∧
    iter k 310783762 ≠ iter k 2797053857 ∧
    iter k 4972900114 ≠ iter k 44756101025 ∧
    iter k 318049120018 ≠ iter k 2862442080161 ∧
    iter k 274984043048722 ≠ iter k 2474856387438497 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1053
