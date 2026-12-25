set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1399.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1399, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1399 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1399.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1399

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










/-- Cell 0 at j = 1399: u = 0 + 1399*2 = 2798, B = 1611730, arrivals 154/78. -/
theorem cell0_arrivals :
    iter 154 1611730 = 1 ∧ iter 78 14505569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1611730 ↔ P 14505569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 1611730 = iter 153 14505569 := by
  decide +kernel
/-- Cell 1 at j = 1399: u = 1 + 1399*4 = 5597, B = 3223954, arrivals 52/239. -/
theorem cell1_arrivals :
    iter 52 3223954 = 1 ∧ iter 239 29015585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3223954 ↔ P 29015585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3223954 ≠ iter k 29015585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1399: u = 7 + 1399*8 = 11199, B = 6450706, arrivals 129/213. -/
theorem cell2_arrivals :
    iter 129 6450706 = 1 ∧ iter 213 58056353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6450706 ↔ P 58056353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 6450706 = iter 212 58056353 := by
  decide +kernel
/-- Cell 3 at j = 1399: u = 11 + 1399*16 = 22395, B = 12899602, arrivals 84/157. -/
theorem cell3_arrivals :
    iter 84 12899602 = 1 ∧ iter 157 116096417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12899602 ↔ P 116096417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12899602 ≠ iter k 116096417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1399: u = 19 + 1399*32 = 44787, B = 25797394, arrivals 158/158. -/
theorem cell4_arrivals :
    iter 158 25797394 = 1 ∧ iter 158 232176545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25797394 ↔ P 232176545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 53, value 65522. -/
theorem cell4_meet : iter 53 25797394 = iter 53 232176545 := by
  decide +kernel
/-- Cell 5 at j = 1399: u = 3 + 1399*64 = 89539, B = 51574546, arrivals 159/113. -/
theorem cell5_arrivals :
    iter 159 51574546 = 1 ∧ iter 113 464170913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51574546 ↔ P 464170913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 158, value 2. -/
theorem cell5_meet : iter 158 51574546 = iter 158 464170913 := by
  decide +kernel
/-- Cell 6 at j = 1399: u = 99 + 1399*128 = 179171, B = 103202578, arrivals 160/71. -/
theorem cell6_arrivals :
    iter 160 103202578 = 1 ∧ iter 71 928823201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103202578 ↔ P 928823201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 103202578 ≠ iter k 928823201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1399: u = 35 + 1399*256 = 358179, B = 206311186, arrivals 161/142. -/
theorem cell7_arrivals :
    iter 161 206311186 = 1 ∧ iter 142 1856800673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206311186 ↔ P 1856800673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 206311186 ≠ iter k 1856800673 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1399: u = 419 + 1399*512 = 716707, B = 412823314, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 412823314 = 1 ∧ iter 162 3715409825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412823314 ↔ P 3715409825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 8717825. -/
theorem cell8_meet : iter 23 412823314 = iter 23 3715409825 := by
  decide +kernel
/-- Cell 9 at j = 1399: u = 675 + 1399*1024 = 1433251, B = 825552658, arrivals 163/163. -/
theorem cell9_arrivals :
    iter 163 825552658 = 1 ∧ iter 163 7429973921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 825552658 ↔ P 7429973921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 19612874. -/
theorem cell9_meet : iter 26 825552658 = iter 26 7429973921 := by
  decide +kernel
/-- Cell 10 at j = 1399: u = 163 + 1399*2048 = 2865315, B = 1650421522, arrivals 110/145. -/
theorem cell10_arrivals :
    iter 110 1650421522 = 1 ∧ iter 145 14853793697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1650421522 ↔ P 14853793697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1650421522 ≠ iter k 14853793697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1399: u = 1187 + 1399*4096 = 5731491, B = 3301338898, arrivals 146/146. -/
theorem cell11_arrivals :
    iter 146 3301338898 = 1 ∧ iter 146 29712050081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3301338898 ↔ P 29712050081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 29411543. -/
theorem cell11_meet : iter 29 3301338898 = iter 29 29712050081 := by
  decide +kernel
/-- Cell 12 at j = 1399: u = 7331 + 1399*8192 = 11467939, B = 6605532946, arrivals 147/112. -/
theorem cell12_arrivals :
    iter 147 6605532946 = 1 ∧ iter 112 59449796513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6605532946 ↔ P 59449796513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6605532946 ≠ iter k 59449796513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1399: u = 3235 + 1399*16384 = 22924451, B = 13204483858, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 13204483858 = 1 ∧ iter 167 118840354721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13204483858 ↔ P 118840354721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 49628702. -/
theorem cell13_meet : iter 35 13204483858 = iter 35 118840354721 := by
  decide +kernel
/-- Cell 14 at j = 1399: u = 11427 + 1399*32768 = 45853859, B = 26411822866, arrivals 114/114. -/
theorem cell14_arrivals :
    iter 114 26411822866 = 1 ∧ iter 114 237706405793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26411822866 ↔ P 237706405793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 2627. -/
theorem cell14_meet : iter 93 26411822866 = iter 93 237706405793 := by
  decide +kernel
/-- Cell 16 at j = 1399: u = 27811 + 1399*131072 = 183397539, B = 105636982546, arrivals 170/230. -/
theorem cell16_arrivals :
    iter 170 105636982546 = 1 ∧ iter 230 950732842913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105636982546 ↔ P 950732842913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 229, value 2. -/
theorem cell16_meet : iter 229 105636982546 = iter 229 950732842913 := by
  decide +kernel
/-- Cell 17 at j = 1399: u = 224419 + 1399*262144 = 366963875, B = 211371192082, arrivals 236/117. -/
theorem cell17_arrivals :
    iter 236 211371192082 = 1 ∧ iter 117 1902340728737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211371192082 ↔ P 1902340728737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 211371192082 ≠ iter k 1902340728737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1399: u = 93347 + 1399*524288 = 733572259, B = 422537621266, arrivals 107/232. -/
theorem cell18_arrivals :
    iter 107 422537621266 = 1 ∧ iter 232 3802838591393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422537621266 ↔ P 3802838591393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 422537621266 ≠ iter k 3802838591393 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1399: u = 409824419 + 1399*452984832 = 634135604387, B = 365262108126994, arrivals 188/196. -/
theorem cell28_arrivals :
    iter 188 365262108126994 = 1 ∧ iter 196 3287358973142945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365262108126994 ↔ P 3287358973142945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 195, value 2. -/
theorem cell28_meet : iter 195 365262108126994 = iter 195 3287358973142945 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1399: [1, 3, 6, 7, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3223954 ≠ iter k 29015585 ∧
    iter k 12899602 ≠ iter k 116096417 ∧
    iter k 103202578 ≠ iter k 928823201 ∧
    iter k 206311186 ≠ iter k 1856800673 ∧
    iter k 1650421522 ≠ iter k 14853793697 ∧
    iter k 6605532946 ≠ iter k 59449796513 ∧
    iter k 211371192082 ≠ iter k 1902340728737 ∧
    iter k 422537621266 ≠ iter k 3802838591393 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1399
