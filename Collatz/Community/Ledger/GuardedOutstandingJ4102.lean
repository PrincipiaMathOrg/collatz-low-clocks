set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4102.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4102, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4102 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4102.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4102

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










/-- Cell 0 at j = 4102: u = 0 + 4102*2 = 8204, B = 4725586, arrivals 100/100. -/
theorem cell0_arrivals :
    iter 100 4725586 = 1 ∧ iter 100 42530273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4725586 ↔ P 42530273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 11240. -/
theorem cell0_meet : iter 42 4725586 = iter 42 42530273 := by
  decide +kernel
/-- Cell 1 at j = 4102: u = 1 + 4102*4 = 16409, B = 9451666, arrivals 85/155. -/
theorem cell1_arrivals :
    iter 85 9451666 = 1 ∧ iter 155 85064993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9451666 ↔ P 85064993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 9451666 = iter 154 85064993 := by
  decide +kernel
/-- Cell 2 at j = 4102: u = 7 + 4102*8 = 32823, B = 18906130, arrivals 91/110. -/
theorem cell2_arrivals :
    iter 91 18906130 = 1 ∧ iter 110 170155169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18906130 ↔ P 170155169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18906130 ≠ iter k 170155169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4102: u = 11 + 4102*16 = 65643, B = 37810450, arrivals 87/171. -/
theorem cell3_arrivals :
    iter 87 37810450 = 1 ∧ iter 171 340294049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37810450 ↔ P 340294049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 37810450 = iter 170 340294049 := by
  decide +kernel
/-- Cell 4 at j = 4102: u = 19 + 4102*32 = 131283, B = 75619090, arrivals 158/112. -/
theorem cell4_arrivals :
    iter 158 75619090 = 1 ∧ iter 112 680571809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75619090 ↔ P 680571809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 75619090 = iter 157 680571809 := by
  decide +kernel
/-- Cell 5 at j = 4102: u = 3 + 4102*64 = 262531, B = 151217938, arrivals 151/89. -/
theorem cell5_arrivals :
    iter 151 151217938 = 1 ∧ iter 89 1360961441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151217938 ↔ P 1360961441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 151217938 = iter 150 1360961441 := by
  decide +kernel
/-- Cell 6 at j = 4102: u = 99 + 4102*128 = 525155, B = 302489362, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 302489362 = 1 ∧ iter 174 2722404257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302489362 ↔ P 2722404257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 12949982. -/
theorem cell6_meet : iter 41 302489362 = iter 41 2722404257 := by
  decide +kernel
/-- Cell 7 at j = 4102: u = 35 + 4102*256 = 1050147, B = 604884754, arrivals 218/96. -/
theorem cell7_arrivals :
    iter 218 604884754 = 1 ∧ iter 96 5443962785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604884754 ↔ P 5443962785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 217, value 2. -/
theorem cell7_meet : iter 217 604884754 = iter 217 5443962785 := by
  decide +kernel
/-- Cell 8 at j = 4102: u = 419 + 4102*512 = 2100643, B = 1209970450, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1209970450 = 1 ∧ iter 154 10889734049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209970450 ↔ P 10889734049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 1438904. -/
theorem cell8_meet : iter 43 1209970450 = iter 43 10889734049 := by
  decide +kernel
/-- Cell 9 at j = 4102: u = 675 + 4102*1024 = 4201123, B = 2419846930, arrivals 117/220. -/
theorem cell9_arrivals :
    iter 117 2419846930 = 1 ∧ iter 220 21778622369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2419846930 ↔ P 21778622369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2419846930 ≠ iter k 21778622369 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4102: u = 163 + 4102*2048 = 8401059, B = 4839010066, arrivals 156/178. -/
theorem cell10_arrivals :
    iter 156 4839010066 = 1 ∧ iter 178 43551090593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4839010066 ↔ P 43551090593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4839010066 = iter 177 43551090593 := by
  decide +kernel
/-- Cell 11 at j = 4102: u = 1187 + 4102*4096 = 16802979, B = 9678515986, arrivals 130/203. -/
theorem cell11_arrivals :
    iter 130 9678515986 = 1 ∧ iter 203 87106643873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9678515986 ↔ P 87106643873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9678515986 ≠ iter k 87106643873 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4102: u = 7331 + 4102*8192 = 33610915, B = 19359887122, arrivals 120/185. -/
theorem cell12_arrivals :
    iter 120 19359887122 = 1 ∧ iter 185 174238984097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19359887122 ↔ P 174238984097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19359887122 ≠ iter k 174238984097 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4102: u = 3235 + 4102*16384 = 67210403, B = 38713192210, arrivals 132/224. -/
theorem cell13_arrivals :
    iter 132 38713192210 = 1 ∧ iter 224 348418729889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38713192210 ↔ P 348418729889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 38713192210 = iter 223 348418729889 := by
  decide +kernel
/-- Cell 14 at j = 4102: u = 11427 + 4102*32768 = 134425763, B = 77429239570, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 77429239570 = 1 ∧ iter 182 696863156129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77429239570 ↔ P 696863156129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 149, value 5348. -/
theorem cell14_meet : iter 149 77429239570 = iter 149 696863156129 := by
  decide +kernel
/-- Cell 16 at j = 4102: u = 27811 + 4102*131072 = 537685155, B = 309706649362, arrivals 227/162. -/
theorem cell16_arrivals :
    iter 227 309706649362 = 1 ∧ iter 162 2787359844257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309706649362 ↔ P 2787359844257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 309706649362 ≠ iter k 2787359844257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4102: u = 224419 + 4102*262144 = 1075539107, B = 619510525714, arrivals 182/185. -/
theorem cell17_arrivals :
    iter 182 619510525714 = 1 ∧ iter 185 5575594731425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619510525714 ↔ P 5575594731425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 619510525714 ≠ iter k 5575594731425 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4102: u = 93347 + 4102*524288 = 2150722723, B = 1238816288530, arrivals 229/183. -/
theorem cell18_arrivals :
    iter 229 1238816288530 = 1 ∧ iter 183 11149346596769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1238816288530 ↔ P 11149346596769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 228, value 2. -/
theorem cell18_meet : iter 228 1238816288530 = iter 228 11149346596769 := by
  decide +kernel
/-- Cell 28 at j = 4102: u = 409824419 + 4102*452984832 = 1858553605283, B = 1070526876643090, arrivals 261/261. -/
theorem cell28_arrivals :
    iter 261 1070526876643090 = 1 ∧ iter 261 9634741889787809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070526876643090 ↔ P 9634741889787809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 211, value 9902. -/
theorem cell28_meet : iter 211 1070526876643090 = iter 211 9634741889787809 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4102: [2, 9, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18906130 ≠ iter k 170155169 ∧
    iter k 2419846930 ≠ iter k 21778622369 ∧
    iter k 9678515986 ≠ iter k 87106643873 ∧
    iter k 19359887122 ≠ iter k 174238984097 ∧
    iter k 309706649362 ≠ iter k 2787359844257 ∧
    iter k 619510525714 ≠ iter k 5575594731425 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4102
