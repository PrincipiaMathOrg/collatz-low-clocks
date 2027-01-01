set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1045.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1045, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1045 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1045.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1045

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










/-- Cell 0 at j = 1045: u = 0 + 1045*2 = 2090, B = 1203922, arrivals 63/95. -/
theorem cell0_arrivals :
    iter 63 1203922 = 1 ∧ iter 95 10835297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203922 ↔ P 10835297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 94, value 2. -/
theorem cell0_meet : iter 94 1203922 = iter 94 10835297 := by
  decide +kernel
/-- Cell 1 at j = 1045: u = 1 + 1045*4 = 4181, B = 2408338, arrivals 96/50. -/
theorem cell1_arrivals :
    iter 96 2408338 = 1 ∧ iter 50 21675041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2408338 ↔ P 21675041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 2. -/
theorem cell1_meet : iter 95 2408338 = iter 95 21675041 := by
  decide +kernel
/-- Cell 2 at j = 1045: u = 7 + 1045*8 = 8367, B = 4819474, arrivals 146/146. -/
theorem cell2_arrivals :
    iter 146 4819474 = 1 ∧ iter 146 43375265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4819474 ↔ P 43375265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 49, value 1762661. -/
theorem cell2_meet : iter 49 4819474 = iter 49 43375265 := by
  decide +kernel
/-- Cell 3 at j = 1045: u = 11 + 1045*16 = 16731, B = 9637138, arrivals 66/136. -/
theorem cell3_arrivals :
    iter 66 9637138 = 1 ∧ iter 136 86734241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9637138 ↔ P 86734241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 9637138 = iter 135 86734241 := by
  decide +kernel
/-- Cell 4 at j = 1045: u = 19 + 1045*32 = 33459, B = 19272466, arrivals 67/67. -/
theorem cell4_arrivals :
    iter 67 19272466 = 1 ∧ iter 67 173452193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19272466 ↔ P 173452193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 60, value 128. -/
theorem cell4_meet : iter 60 19272466 = iter 60 173452193 := by
  decide +kernel
/-- Cell 5 at j = 1045: u = 3 + 1045*64 = 66883, B = 38524690, arrivals 100/184. -/
theorem cell5_arrivals :
    iter 100 38524690 = 1 ∧ iter 184 346722209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38524690 ↔ P 346722209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 38524690 = iter 183 346722209 := by
  decide +kernel
/-- Cell 6 at j = 1045: u = 99 + 1045*128 = 133859, B = 77102866, arrivals 166/158. -/
theorem cell6_arrivals :
    iter 166 77102866 = 1 ∧ iter 158 693925793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77102866 ↔ P 693925793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 77102866 = iter 165 693925793 := by
  decide +kernel
/-- Cell 7 at j = 1045: u = 35 + 1045*256 = 267555, B = 154111762, arrivals 102/140. -/
theorem cell7_arrivals :
    iter 102 154111762 = 1 ∧ iter 140 1387005857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154111762 ↔ P 1387005857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 139, value 2. -/
theorem cell7_meet : iter 139 154111762 = iter 139 1387005857 := by
  decide +kernel
/-- Cell 8 at j = 1045: u = 419 + 1045*512 = 535459, B = 308424466, arrivals 71/71. -/
theorem cell8_arrivals :
    iter 71 308424466 = 1 ∧ iter 71 2775820193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308424466 ↔ P 2775820193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 13026350. -/
theorem cell8_meet : iter 22 308424466 = iter 22 2775820193 := by
  decide +kernel
/-- Cell 9 at j = 1045: u = 675 + 1045*1024 = 1070755, B = 616754962, arrivals 104/142. -/
theorem cell9_arrivals :
    iter 104 616754962 = 1 ∧ iter 142 5550794657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616754962 ↔ P 5550794657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 141, value 2. -/
theorem cell9_meet : iter 141 616754962 = iter 141 5550794657 := by
  decide +kernel
/-- Cell 10 at j = 1045: u = 163 + 1045*2048 = 2140323, B = 1232826130, arrivals 105/124. -/
theorem cell10_arrivals :
    iter 105 1232826130 = 1 ∧ iter 124 11095435169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1232826130 ↔ P 11095435169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1232826130 ≠ iter k 11095435169 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1045: u = 1187 + 1045*4096 = 4281507, B = 2466148114, arrivals 190/171. -/
theorem cell11_arrivals :
    iter 190 2466148114 = 1 ∧ iter 171 22195333025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2466148114 ↔ P 22195333025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2466148114 ≠ iter k 22195333025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1045: u = 7331 + 1045*8192 = 8567971, B = 4935151378, arrivals 156/156. -/
theorem cell12_arrivals :
    iter 156 4935151378 = 1 ∧ iter 156 44416362401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4935151378 ↔ P 44416362401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 59, value 1762661. -/
theorem cell12_meet : iter 59 4935151378 = iter 59 44416362401 := by
  decide +kernel
/-- Cell 13 at j = 1045: u = 3235 + 1045*16384 = 17124515, B = 9863720722, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 9863720722 = 1 ∧ iter 146 88773486497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9863720722 ↔ P 88773486497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 8238341. -/
theorem cell13_meet : iter 34 9863720722 = iter 34 88773486497 := by
  decide +kernel
/-- Cell 14 at j = 1045: u = 11427 + 1045*32768 = 34253987, B = 19730296594, arrivals 139/250. -/
theorem cell14_arrivals :
    iter 139 19730296594 = 1 ∧ iter 250 177572669345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19730296594 ↔ P 177572669345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19730296594 ≠ iter k 177572669345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1045: u = 27811 + 1045*131072 = 136998051, B = 78910877458, arrivals 149/168. -/
theorem cell16_arrivals :
    iter 149 78910877458 = 1 ∧ iter 168 710197897121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78910877458 ↔ P 710197897121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 78910877458 ≠ iter k 710197897121 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1045: u = 224419 + 1045*262144 = 274164899, B = 157918981906, arrivals 134/169. -/
theorem cell17_arrivals :
    iter 134 157918981906 = 1 ∧ iter 169 1421270837153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157918981906 ↔ P 1421270837153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 157918981906 ≠ iter k 1421270837153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1045: u = 93347 + 1045*524288 = 547974307, B = 315633200914, arrivals 170/254. -/
theorem cell18_arrivals :
    iter 170 315633200914 = 1 ∧ iter 254 2840698808225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315633200914 ↔ P 2840698808225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 253, value 2. -/
theorem cell18_meet : iter 253 315633200914 = iter 253 2840698808225 := by
  decide +kernel
/-- Cell 28 at j = 1045: u = 409824419 + 1045*452984832 = 473778973859, B = 272896688942866, arrivals 186/186. -/
theorem cell28_arrivals :
    iter 186 272896688942866 = 1 ∧ iter 186 2456070200485793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272896688942866 ↔ P 2456070200485793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 100276670. -/
theorem cell28_meet : iter 61 272896688942866 = iter 61 2456070200485793 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1045: [10, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1232826130 ≠ iter k 11095435169 ∧
    iter k 2466148114 ≠ iter k 22195333025 ∧
    iter k 19730296594 ≠ iter k 177572669345 ∧
    iter k 78910877458 ≠ iter k 710197897121 ∧
    iter k 157918981906 ≠ iter k 1421270837153 :=
  ⟨cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1045
