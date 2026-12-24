set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1484.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1484, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1484 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1484.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1484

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










/-- Cell 0 at j = 1484: u = 0 + 1484*2 = 2968, B = 1709650, arrivals 143/227. -/
theorem cell0_arrivals :
    iter 143 1709650 = 1 ∧ iter 227 15386849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1709650 ↔ P 15386849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 226, value 2. -/
theorem cell0_meet : iter 226 1709650 = iter 226 15386849 := by
  decide +kernel
/-- Cell 1 at j = 1484: u = 1 + 1484*4 = 5937, B = 3419794, arrivals 155/144. -/
theorem cell1_arrivals :
    iter 155 3419794 = 1 ∧ iter 144 30778145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3419794 ↔ P 30778145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3419794 ≠ iter k 30778145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1484: u = 7 + 1484*8 = 11879, B = 6842386, arrivals 145/140. -/
theorem cell2_arrivals :
    iter 145 6842386 = 1 ∧ iter 140 61581473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6842386 ↔ P 61581473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6842386 ≠ iter k 61581473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1484: u = 11 + 1484*16 = 23755, B = 13682962, arrivals 92/173. -/
theorem cell3_arrivals :
    iter 92 13682962 = 1 ∧ iter 173 123146657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13682962 ↔ P 123146657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13682962 ≠ iter k 123146657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1484: u = 19 + 1484*32 = 47507, B = 27364114, arrivals 93/93. -/
theorem cell4_arrivals :
    iter 93 27364114 = 1 ∧ iter 93 246277025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27364114 ↔ P 246277025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 1155728. -/
theorem cell4_meet : iter 22 27364114 = iter 22 246277025 := by
  decide +kernel
/-- Cell 5 at j = 1484: u = 3 + 1484*64 = 94979, B = 54707986, arrivals 148/75. -/
theorem cell5_arrivals :
    iter 148 54707986 = 1 ∧ iter 75 492371873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54707986 ↔ P 492371873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 54707986 ≠ iter k 492371873 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1484: u = 99 + 1484*128 = 190051, B = 109469458, arrivals 92/92. -/
theorem cell6_arrivals :
    iter 92 109469458 = 1 ∧ iter 92 985225121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109469458 ↔ P 985225121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 487631. -/
theorem cell6_meet : iter 30 109469458 = iter 30 985225121 := by
  decide +kernel
/-- Cell 7 at j = 1484: u = 35 + 1484*256 = 379939, B = 218844946, arrivals 177/177. -/
theorem cell7_arrivals :
    iter 177 218844946 = 1 ∧ iter 177 1969604513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218844946 ↔ P 1969604513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21909206. -/
theorem cell7_meet : iter 16 218844946 = iter 16 1969604513 := by
  decide +kernel
/-- Cell 8 at j = 1484: u = 419 + 1484*512 = 760227, B = 437890834, arrivals 146/62. -/
theorem cell8_arrivals :
    iter 146 437890834 = 1 ∧ iter 62 3941017505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437890834 ↔ P 3941017505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 437890834 = iter 145 3941017505 := by
  decide +kernel
/-- Cell 9 at j = 1484: u = 675 + 1484*1024 = 1520291, B = 875687698, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 875687698 = 1 ∧ iter 98 7881189281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875687698 ↔ P 7881189281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 185348. -/
theorem cell9_meet : iter 55 875687698 = iter 55 7881189281 := by
  decide +kernel
/-- Cell 10 at j = 1484: u = 163 + 1484*2048 = 3039395, B = 1750691602, arrivals 172/202. -/
theorem cell10_arrivals :
    iter 172 1750691602 = 1 ∧ iter 202 15756224417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1750691602 ↔ P 15756224417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 1750691602 = iter 201 15756224417 := by
  decide +kernel
/-- Cell 11 at j = 1484: u = 1187 + 1484*4096 = 6079651, B = 3501879058, arrivals 154/65. -/
theorem cell11_arrivals :
    iter 154 3501879058 = 1 ∧ iter 65 31516911521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3501879058 ↔ P 31516911521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3501879058 ≠ iter k 31516911521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1484: u = 7331 + 1484*8192 = 12164259, B = 7006613266, arrivals 155/239. -/
theorem cell12_arrivals :
    iter 155 7006613266 = 1 ∧ iter 239 63059519393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7006613266 ↔ P 63059519393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 238, value 2. -/
theorem cell12_meet : iter 238 7006613266 = iter 238 63059519393 := by
  decide +kernel
/-- Cell 13 at j = 1484: u = 3235 + 1484*16384 = 24317091, B = 14006644498, arrivals 175/167. -/
theorem cell13_arrivals :
    iter 175 14006644498 = 1 ∧ iter 167 126059800481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14006644498 ↔ P 126059800481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 174, value 2. -/
theorem cell13_meet : iter 174 14006644498 = iter 174 126059800481 := by
  decide +kernel
/-- Cell 14 at j = 1484: u = 11427 + 1484*32768 = 48639139, B = 28016144146, arrivals 195/195. -/
theorem cell14_arrivals :
    iter 195 28016144146 = 1 ∧ iter 195 252145297313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28016144146 ↔ P 252145297313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 55, value 160101812. -/
theorem cell14_meet : iter 55 28016144146 = iter 55 252145297313 := by
  decide +kernel
/-- Cell 16 at j = 1484: u = 27811 + 1484*131072 = 194538659, B = 112054267666, arrivals 178/197. -/
theorem cell16_arrivals :
    iter 178 112054267666 = 1 ∧ iter 197 1008488408993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112054267666 ↔ P 1008488408993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 112054267666 ≠ iter k 1008488408993 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1484: u = 224419 + 1484*262144 = 389246115, B = 224205762322, arrivals 171/225. -/
theorem cell17_arrivals :
    iter 171 224205762322 = 1 ∧ iter 225 2017851860897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224205762322 ↔ P 2017851860897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 224, value 2. -/
theorem cell17_meet : iter 224 224205762322 = iter 224 2017851860897 := by
  decide +kernel
/-- Cell 18 at j = 1484: u = 93347 + 1484*524288 = 778136739, B = 448206761746, arrivals 172/188. -/
theorem cell18_arrivals :
    iter 172 448206761746 = 1 ∧ iter 188 4033860855713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448206761746 ↔ P 4033860855713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 187, value 2. -/
theorem cell18_meet : iter 187 448206761746 = iter 187 4033860855713 := by
  decide +kernel
/-- Cell 28 at j = 1484: u = 409824419 + 1484*452984832 = 672639315107, B = 387440245501714, arrivals 269/269. -/
theorem cell28_arrivals :
    iter 269 387440245501714 = 1 ∧ iter 269 3486962209515425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387440245501714 ↔ P 3486962209515425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 18222851387. -/
theorem cell28_meet : iter 54 387440245501714 = iter 54 3486962209515425 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1484: [1, 2, 3, 5, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3419794 ≠ iter k 30778145 ∧
    iter k 6842386 ≠ iter k 61581473 ∧
    iter k 13682962 ≠ iter k 123146657 ∧
    iter k 54707986 ≠ iter k 492371873 ∧
    iter k 3501879058 ≠ iter k 31516911521 ∧
    iter k 112054267666 ≠ iter k 1008488408993 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1484
