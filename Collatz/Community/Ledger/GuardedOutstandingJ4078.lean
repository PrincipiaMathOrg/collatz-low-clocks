set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4078.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4078, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4078 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4078.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4078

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










/-- Cell 0 at j = 4078: u = 0 + 4078*2 = 8156, B = 4697938, arrivals 192/127. -/
theorem cell0_arrivals :
    iter 192 4697938 = 1 ∧ iter 127 42281441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4697938 ↔ P 42281441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4697938 ≠ iter k 42281441 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4078: u = 1 + 4078*4 = 16313, B = 9396370, arrivals 147/55. -/
theorem cell1_arrivals :
    iter 147 9396370 = 1 ∧ iter 55 84567329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9396370 ↔ P 84567329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 9396370 = iter 146 84567329 := by
  decide +kernel
/-- Cell 2 at j = 4078: u = 7 + 4078*8 = 32631, B = 18795538, arrivals 148/121. -/
theorem cell2_arrivals :
    iter 148 18795538 = 1 ∧ iter 121 169159841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18795538 ↔ P 169159841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18795538 ≠ iter k 169159841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4078: u = 11 + 4078*16 = 65259, B = 37589266, arrivals 176/195. -/
theorem cell3_arrivals :
    iter 176 37589266 = 1 ∧ iter 195 338303393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37589266 ↔ P 338303393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37589266 ≠ iter k 338303393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4078: u = 19 + 4078*32 = 130515, B = 75176722, arrivals 123/93. -/
theorem cell4_arrivals :
    iter 123 75176722 = 1 ∧ iter 93 676590497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75176722 ↔ P 676590497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 75176722 = iter 122 676590497 := by
  decide +kernel
/-- Cell 5 at j = 4078: u = 3 + 4078*64 = 260995, B = 150333202, arrivals 121/197. -/
theorem cell5_arrivals :
    iter 121 150333202 = 1 ∧ iter 197 1352998817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150333202 ↔ P 1352998817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 150333202 = iter 196 1352998817 := by
  decide +kernel
/-- Cell 6 at j = 4078: u = 99 + 4078*128 = 522083, B = 300719890, arrivals 125/141. -/
theorem cell6_arrivals :
    iter 125 300719890 = 1 ∧ iter 141 2706479009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300719890 ↔ P 2706479009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 300719890 = iter 140 2706479009 := by
  decide +kernel
/-- Cell 7 at j = 4078: u = 35 + 4078*256 = 1044003, B = 601345810, arrivals 199/161. -/
theorem cell7_arrivals :
    iter 199 601345810 = 1 ∧ iter 161 5412112289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601345810 ↔ P 5412112289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 198, value 2. -/
theorem cell7_meet : iter 198 601345810 = iter 198 5412112289 := by
  decide +kernel
/-- Cell 8 at j = 4078: u = 419 + 4078*512 = 2088355, B = 1202892562, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1202892562 = 1 ∧ iter 184 10826033057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202892562 ↔ P 10826033057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 135478217. -/
theorem cell8_meet : iter 19 1202892562 = iter 19 10826033057 := by
  decide +kernel
/-- Cell 9 at j = 4078: u = 675 + 4078*1024 = 4176547, B = 2405691154, arrivals 174/125. -/
theorem cell9_arrivals :
    iter 174 2405691154 = 1 ∧ iter 125 21651220385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2405691154 ↔ P 21651220385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2405691154 ≠ iter k 21651220385 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4078: u = 163 + 4078*2048 = 8351907, B = 4810698514, arrivals 118/202. -/
theorem cell10_arrivals :
    iter 118 4810698514 = 1 ∧ iter 202 43296286625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4810698514 ↔ P 43296286625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 4810698514 = iter 201 43296286625 := by
  decide +kernel
/-- Cell 11 at j = 4078: u = 1187 + 4078*4096 = 16704675, B = 9621892882, arrivals 146/127. -/
theorem cell11_arrivals :
    iter 146 9621892882 = 1 ∧ iter 127 86597035937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9621892882 ↔ P 86597035937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9621892882 ≠ iter k 86597035937 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4078: u = 7331 + 4078*8192 = 33414307, B = 19246640914, arrivals 131/131. -/
theorem cell12_arrivals :
    iter 131 19246640914 = 1 ∧ iter 131 173219768225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19246640914 ↔ P 173219768225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 102, value 911. -/
theorem cell12_meet : iter 102 19246640914 = iter 102 173219768225 := by
  decide +kernel
/-- Cell 13 at j = 4078: u = 3235 + 4078*16384 = 66817187, B = 38486699794, arrivals 205/205. -/
theorem cell13_arrivals :
    iter 205 38486699794 = 1 ∧ iter 205 346380298145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38486699794 ↔ P 346380298145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 3054683. -/
theorem cell13_meet : iter 58 38486699794 = iter 58 346380298145 := by
  decide +kernel
/-- Cell 14 at j = 4078: u = 11427 + 4078*32768 = 133639331, B = 76976254738, arrivals 103/149. -/
theorem cell14_arrivals :
    iter 103 76976254738 = 1 ∧ iter 149 692786292641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76976254738 ↔ P 692786292641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 148, value 2. -/
theorem cell14_meet : iter 148 76976254738 = iter 148 692786292641 := by
  decide +kernel
/-- Cell 16 at j = 4078: u = 27811 + 4078*131072 = 534539427, B = 307894710034, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 307894710034 = 1 ∧ iter 208 2771052390305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307894710034 ↔ P 2771052390305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 578607041. -/
theorem cell16_meet : iter 36 307894710034 = iter 36 2771052390305 := by
  decide +kernel
/-- Cell 17 at j = 4078: u = 224419 + 4078*262144 = 1069247651, B = 615886647058, arrivals 136/293. -/
theorem cell17_arrivals :
    iter 136 615886647058 = 1 ∧ iter 293 5542979823521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 615886647058 ↔ P 5542979823521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 615886647058 ≠ iter k 5542979823521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4078: u = 93347 + 4078*524288 = 2138139811, B = 1231568531218, arrivals 210/267. -/
theorem cell18_arrivals :
    iter 210 1231568531218 = 1 ∧ iter 267 11084116780961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1231568531218 ↔ P 11084116780961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1231568531218 ≠ iter k 11084116780961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4078: u = 409824419 + 4078*452984832 = 1847681969315, B = 1064264814325522, arrivals 261/261. -/
theorem cell28_arrivals :
    iter 261 1064264814325522 = 1 ∧ iter 261 9578383328929697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064264814325522 ↔ P 9578383328929697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 50056595237. -/
theorem cell28_meet : iter 54 1064264814325522 = iter 54 9578383328929697 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4078: [0, 2, 3, 9, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4697938 ≠ iter k 42281441 ∧
    iter k 18795538 ≠ iter k 169159841 ∧
    iter k 37589266 ≠ iter k 338303393 ∧
    iter k 2405691154 ≠ iter k 21651220385 ∧
    iter k 9621892882 ≠ iter k 86597035937 ∧
    iter k 615886647058 ≠ iter k 5542979823521 ∧
    iter k 1231568531218 ≠ iter k 11084116780961 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4078
