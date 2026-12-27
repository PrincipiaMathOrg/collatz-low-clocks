set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1898.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1898, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1898 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1898.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1898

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










/-- Cell 0 at j = 1898: u = 0 + 1898*2 = 3796, B = 2186578, arrivals 229/183. -/
theorem cell0_arrivals :
    iter 229 2186578 = 1 ∧ iter 183 19679201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2186578 ↔ P 19679201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 228, value 2. -/
theorem cell0_meet : iter 228 2186578 = iter 228 19679201 := by
  decide +kernel
/-- Cell 1 at j = 1898: u = 1 + 1898*4 = 7593, B = 4373650, arrivals 157/195. -/
theorem cell1_arrivals :
    iter 157 4373650 = 1 ∧ iter 195 39362849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4373650 ↔ P 39362849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 194, value 2. -/
theorem cell1_meet : iter 194 4373650 = iter 194 39362849 := by
  decide +kernel
/-- Cell 2 at j = 1898: u = 7 + 1898*8 = 15191, B = 8750098, arrivals 120/204. -/
theorem cell2_arrivals :
    iter 120 8750098 = 1 ∧ iter 204 78750881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8750098 ↔ P 78750881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 203, value 2. -/
theorem cell2_meet : iter 203 8750098 = iter 203 78750881 := by
  decide +kernel
/-- Cell 3 at j = 1898: u = 11 + 1898*16 = 30379, B = 17498386, arrivals 224/178. -/
theorem cell3_arrivals :
    iter 224 17498386 = 1 ∧ iter 178 157485473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17498386 ↔ P 157485473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 223, value 2. -/
theorem cell3_meet : iter 223 17498386 = iter 223 157485473 := by
  decide +kernel
/-- Cell 4 at j = 1898: u = 19 + 1898*32 = 60755, B = 34994962, arrivals 141/187. -/
theorem cell4_arrivals :
    iter 141 34994962 = 1 ∧ iter 187 314954657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34994962 ↔ P 314954657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 186, value 2. -/
theorem cell4_meet : iter 186 34994962 = iter 186 314954657 := by
  decide +kernel
/-- Cell 5 at j = 1898: u = 3 + 1898*64 = 121475, B = 69969682, arrivals 142/142. -/
theorem cell5_arrivals :
    iter 142 69969682 = 1 ∧ iter 142 629727137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69969682 ↔ P 629727137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 76, value 47. -/
theorem cell5_meet : iter 76 69969682 = iter 76 629727137 := by
  decide +kernel
/-- Cell 6 at j = 1898: u = 99 + 1898*128 = 243043, B = 139992850, arrivals 70/143. -/
theorem cell6_arrivals :
    iter 70 139992850 = 1 ∧ iter 143 1259935649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139992850 ↔ P 1259935649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 139992850 ≠ iter k 1259935649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1898: u = 35 + 1898*256 = 485923, B = 279891730, arrivals 144/106. -/
theorem cell7_arrivals :
    iter 144 279891730 = 1 ∧ iter 106 2519025569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279891730 ↔ P 2519025569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 143, value 2. -/
theorem cell7_meet : iter 143 279891730 = iter 143 2519025569 := by
  decide +kernel
/-- Cell 8 at j = 1898: u = 419 + 1898*512 = 972195, B = 559984402, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 559984402 = 1 ∧ iter 164 5039859617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559984402 ↔ P 5039859617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 141906107. -/
theorem cell8_meet : iter 21 559984402 = iter 21 5039859617 := by
  decide +kernel
/-- Cell 9 at j = 1898: u = 675 + 1898*1024 = 1944227, B = 1119874834, arrivals 192/122. -/
theorem cell9_arrivals :
    iter 192 1119874834 = 1 ∧ iter 122 10078873505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1119874834 ↔ P 10078873505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 191, value 2. -/
theorem cell9_meet : iter 191 1119874834 = iter 191 10078873505 := by
  decide +kernel
/-- Cell 10 at j = 1898: u = 163 + 1898*2048 = 3887267, B = 2239065874, arrivals 147/155. -/
theorem cell10_arrivals :
    iter 147 2239065874 = 1 ∧ iter 155 20151592865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2239065874 ↔ P 20151592865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2239065874 = iter 154 20151592865 := by
  decide +kernel
/-- Cell 11 at j = 1898: u = 1187 + 1898*4096 = 7775395, B = 4478627602, arrivals 156/124. -/
theorem cell11_arrivals :
    iter 156 4478627602 = 1 ∧ iter 124 40307648417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4478627602 ↔ P 40307648417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 4478627602 = iter 155 40307648417 := by
  decide +kernel
/-- Cell 12 at j = 1898: u = 7331 + 1898*8192 = 15555747, B = 8960110354, arrivals 76/103. -/
theorem cell12_arrivals :
    iter 76 8960110354 = 1 ∧ iter 103 80640993185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8960110354 ↔ P 80640993185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8960110354 ≠ iter k 80640993185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1898: u = 3235 + 1898*16384 = 31100067, B = 17913638674, arrivals 126/234. -/
theorem cell13_arrivals :
    iter 126 17913638674 = 1 ∧ iter 234 161222748065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17913638674 ↔ P 161222748065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 233, value 2. -/
theorem cell13_meet : iter 233 17913638674 = iter 233 161222748065 := by
  decide +kernel
/-- Cell 14 at j = 1898: u = 11427 + 1898*32768 = 62205091, B = 35830132498, arrivals 105/211. -/
theorem cell14_arrivals :
    iter 105 35830132498 = 1 ∧ iter 211 322471192481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35830132498 ↔ P 322471192481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 210, value 2. -/
theorem cell14_meet : iter 210 35830132498 = iter 210 322471192481 := by
  decide +kernel
/-- Cell 16 at j = 1898: u = 27811 + 1898*131072 = 248802467, B = 143310221074, arrivals 129/129. -/
theorem cell16_arrivals :
    iter 129 143310221074 = 1 ∧ iter 129 1289791989665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143310221074 ↔ P 1289791989665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 506108. -/
theorem cell16_meet : iter 72 143310221074 = iter 72 1289791989665 := by
  decide +kernel
/-- Cell 17 at j = 1898: u = 224419 + 1898*262144 = 497773731, B = 286717669138, arrivals 173/238. -/
theorem cell17_arrivals :
    iter 173 286717669138 = 1 ∧ iter 238 2580459022241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286717669138 ↔ P 2580459022241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 286717669138 ≠ iter k 2580459022241 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1898: u = 93347 + 1898*524288 = 995191971, B = 573230575378, arrivals 131/204. -/
theorem cell18_arrivals :
    iter 131 573230575378 = 1 ∧ iter 204 5159075178401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573230575378 ↔ P 5159075178401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 573230575378 ≠ iter k 5159075178401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1898: u = 409824419 + 1898*452984832 = 860175035555, B = 495460820479762, arrivals 309/309. -/
theorem cell28_arrivals :
    iter 309 495460820479762 = 1 ∧ iter 309 4459147384317857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495460820479762 ↔ P 4459147384317857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 116, value 252816320. -/
theorem cell28_meet : iter 116 495460820479762 = iter 116 4459147384317857 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1898: [6, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 139992850 ≠ iter k 1259935649 ∧
    iter k 8960110354 ≠ iter k 80640993185 ∧
    iter k 286717669138 ≠ iter k 2580459022241 ∧
    iter k 573230575378 ≠ iter k 5159075178401 :=
  ⟨cell6_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1898
