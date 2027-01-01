set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3522.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3522, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3522 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3522.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3522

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










/-- Cell 0 at j = 3522: u = 0 + 3522*2 = 7044, B = 4057426, arrivals 149/176. -/
theorem cell0_arrivals :
    iter 149 4057426 = 1 ∧ iter 176 36516833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4057426 ↔ P 36516833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4057426 ≠ iter k 36516833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3522: u = 1 + 3522*4 = 14089, B = 8115346, arrivals 93/93. -/
theorem cell1_arrivals :
    iter 93 8115346 = 1 ∧ iter 93 73038113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8115346 ↔ P 73038113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 406226. -/
theorem cell1_meet : iter 17 8115346 = iter 17 73038113 := by
  decide +kernel
/-- Cell 2 at j = 3522: u = 7 + 3522*8 = 28183, B = 16233490, arrivals 116/116. -/
theorem cell2_arrivals :
    iter 116 16233490 = 1 ∧ iter 116 146101409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16233490 ↔ P 146101409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 497. -/
theorem cell2_meet : iter 99 16233490 = iter 99 146101409 := by
  decide +kernel
/-- Cell 3 at j = 3522: u = 11 + 3522*16 = 56363, B = 32465170, arrivals 79/117. -/
theorem cell3_arrivals :
    iter 79 32465170 = 1 ∧ iter 117 292186529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32465170 ↔ P 292186529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 32465170 = iter 116 292186529 := by
  decide +kernel
/-- Cell 4 at j = 3522: u = 19 + 3522*32 = 112723, B = 64928530, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 64928530 = 1 ∧ iter 153 584356769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64928530 ↔ P 584356769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 40, value 617708. -/
theorem cell4_meet : iter 40 64928530 = iter 40 584356769 := by
  decide +kernel
/-- Cell 5 at j = 3522: u = 3 + 3522*64 = 225411, B = 129836818, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 129836818 = 1 ∧ iter 119 1168531361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129836818 ↔ P 1168531361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 87, value 22310. -/
theorem cell5_meet : iter 87 129836818 = iter 87 1168531361 := by
  decide +kernel
/-- Cell 6 at j = 3522: u = 99 + 3522*128 = 450915, B = 259727122, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 259727122 = 1 ∧ iter 174 2337544097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259727122 ↔ P 2337544097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 20. -/
theorem cell6_meet : iter 168 259727122 = iter 168 2337544097 := by
  decide +kernel
/-- Cell 7 at j = 3522: u = 35 + 3522*256 = 901667, B = 519360274, arrivals 121/156. -/
theorem cell7_arrivals :
    iter 121 519360274 = 1 ∧ iter 156 4674242465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519360274 ↔ P 4674242465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 519360274 ≠ iter k 4674242465 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3522: u = 419 + 3522*512 = 1803683, B = 1038921490, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1038921490 = 1 ∧ iter 195 9350293409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038921490 ↔ P 9350293409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 20825381. -/
theorem cell8_meet : iter 31 1038921490 = iter 31 9350293409 := by
  decide +kernel
/-- Cell 9 at j = 3522: u = 675 + 3522*1024 = 3607203, B = 2077749010, arrivals 185/85. -/
theorem cell9_arrivals :
    iter 185 2077749010 = 1 ∧ iter 85 18699741089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2077749010 ↔ P 18699741089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 2077749010 = iter 184 18699741089 := by
  decide +kernel
/-- Cell 10 at j = 3522: u = 163 + 3522*2048 = 7213219, B = 4154814226, arrivals 186/102. -/
theorem cell10_arrivals :
    iter 186 4154814226 = 1 ∧ iter 102 37393328033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4154814226 ↔ P 37393328033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4154814226 = iter 185 37393328033 := by
  decide +kernel
/-- Cell 11 at j = 3522: u = 1187 + 3522*4096 = 14427299, B = 8310124306, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 8310124306 = 1 ∧ iter 160 74791118753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8310124306 ↔ P 74791118753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 1389719. -/
theorem cell11_meet : iter 49 8310124306 = iter 49 74791118753 := by
  decide +kernel
/-- Cell 12 at j = 3522: u = 7331 + 3522*8192 = 28859555, B = 16623103762, arrivals 199/126. -/
theorem cell12_arrivals :
    iter 199 16623103762 = 1 ∧ iter 126 149607933857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16623103762 ↔ P 149607933857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16623103762 ≠ iter k 149607933857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3522: u = 3235 + 3522*16384 = 57707683, B = 33239625490, arrivals 162/143. -/
theorem cell13_arrivals :
    iter 162 33239625490 = 1 ∧ iter 143 299156629409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33239625490 ↔ P 299156629409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33239625490 ≠ iter k 299156629409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3522: u = 11427 + 3522*32768 = 115420323, B = 66482106130, arrivals 163/128. -/
theorem cell14_arrivals :
    iter 163 66482106130 = 1 ∧ iter 128 598338955169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66482106130 ↔ P 598338955169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66482106130 ≠ iter k 598338955169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3522: u = 27811 + 3522*131072 = 461663395, B = 265918115602, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 265918115602 = 1 ∧ iter 160 2393263040417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265918115602 ↔ P 2393263040417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 3294074. -/
theorem cell16_meet : iter 48 265918115602 = iter 48 2393263040417 := by
  decide +kernel
/-- Cell 17 at j = 3522: u = 224419 + 3522*262144 = 923495587, B = 531933458194, arrivals 161/185. -/
theorem cell17_arrivals :
    iter 161 531933458194 = 1 ∧ iter 185 4787401123745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531933458194 ↔ P 4787401123745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 531933458194 = iter 184 4787401123745 := by
  decide +kernel
/-- Cell 18 at j = 3522: u = 93347 + 3522*524288 = 1846635683, B = 1063662153490, arrivals 148/194. -/
theorem cell18_arrivals :
    iter 148 1063662153490 = 1 ∧ iter 194 9572959381409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063662153490 ↔ P 9572959381409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1063662153490 = iter 193 9572959381409 := by
  decide +kernel
/-- Cell 28 at j = 3522: u = 409824419 + 3522*452984832 = 1595822402723, B = 919193703968530, arrivals 210/237. -/
theorem cell28_arrivals :
    iter 210 919193703968530 = 1 ∧ iter 237 8272743335716769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919193703968530 ↔ P 8272743335716769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 919193703968530 ≠ iter k 8272743335716769 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3522: [0, 7, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4057426 ≠ iter k 36516833 ∧
    iter k 519360274 ≠ iter k 4674242465 ∧
    iter k 16623103762 ≠ iter k 149607933857 ∧
    iter k 33239625490 ≠ iter k 299156629409 ∧
    iter k 66482106130 ≠ iter k 598338955169 ∧
    iter k 919193703968530 ≠ iter k 8272743335716769 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3522
