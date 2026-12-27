set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2859.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2859, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2859 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2859.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2859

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










/-- Cell 0 at j = 2859: u = 0 + 2859*2 = 5718, B = 3293650, arrivals 60/82. -/
theorem cell0_arrivals :
    iter 60 3293650 = 1 ∧ iter 82 29642849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3293650 ↔ P 29642849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 81, value 2. -/
theorem cell0_meet : iter 81 3293650 = iter 81 29642849 := by
  decide +kernel
/-- Cell 1 at j = 2859: u = 1 + 2859*4 = 11437, B = 6587794, arrivals 145/83. -/
theorem cell1_arrivals :
    iter 145 6587794 = 1 ∧ iter 83 59290145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6587794 ↔ P 59290145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 6587794 = iter 144 59290145 := by
  decide +kernel
/-- Cell 2 at j = 2859: u = 7 + 2859*8 = 22879, B = 13178386, arrivals 138/146. -/
theorem cell2_arrivals :
    iter 138 13178386 = 1 ∧ iter 146 118605473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13178386 ↔ P 118605473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13178386 = iter 145 118605473 := by
  decide +kernel
/-- Cell 3 at j = 2859: u = 11 + 2859*16 = 45755, B = 26354962, arrivals 158/139. -/
theorem cell3_arrivals :
    iter 158 26354962 = 1 ∧ iter 139 237194657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26354962 ↔ P 237194657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26354962 ≠ iter k 237194657 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2859: u = 19 + 2859*32 = 91507, B = 52708114, arrivals 86/148. -/
theorem cell4_arrivals :
    iter 86 52708114 = 1 ∧ iter 148 474373025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52708114 ↔ P 474373025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 52708114 = iter 147 474373025 := by
  decide +kernel
/-- Cell 5 at j = 2859: u = 3 + 2859*64 = 182979, B = 105395986, arrivals 141/133. -/
theorem cell5_arrivals :
    iter 141 105395986 = 1 ∧ iter 133 948563873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105395986 ↔ P 948563873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 105395986 = iter 140 948563873 := by
  decide +kernel
/-- Cell 6 at j = 2859: u = 99 + 2859*128 = 366051, B = 210845458, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 210845458 = 1 ∧ iter 134 1897609121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210845458 ↔ P 1897609121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 39, value 4011815. -/
theorem cell6_meet : iter 39 210845458 = iter 39 1897609121 := by
  decide +kernel
/-- Cell 7 at j = 2859: u = 35 + 2859*256 = 731939, B = 421596946, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 421596946 = 1 ∧ iter 105 3794372513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421596946 ↔ P 3794372513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 213674456. -/
theorem cell7_meet : iter 20 421596946 = iter 20 3794372513 := by
  decide +kernel
/-- Cell 8 at j = 2859: u = 419 + 2859*512 = 1464227, B = 843394834, arrivals 152/136. -/
theorem cell8_arrivals :
    iter 152 843394834 = 1 ∧ iter 136 7590553505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843394834 ↔ P 7590553505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 843394834 = iter 151 7590553505 := by
  decide +kernel
/-- Cell 9 at j = 2859: u = 675 + 2859*1024 = 2928291, B = 1686695698, arrivals 145/91. -/
theorem cell9_arrivals :
    iter 145 1686695698 = 1 ∧ iter 91 15180261281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1686695698 ↔ P 15180261281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 1686695698 = iter 144 15180261281 := by
  decide +kernel
/-- Cell 10 at j = 2859: u = 163 + 2859*2048 = 5855395, B = 3372707602, arrivals 89/165. -/
theorem cell10_arrivals :
    iter 89 3372707602 = 1 ∧ iter 165 30354368417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3372707602 ↔ P 30354368417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3372707602 = iter 164 30354368417 := by
  decide +kernel
/-- Cell 11 at j = 2859: u = 1187 + 2859*4096 = 11711651, B = 6745911058, arrivals 220/139. -/
theorem cell11_arrivals :
    iter 220 6745911058 = 1 ∧ iter 139 60713199521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6745911058 ↔ P 60713199521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6745911058 ≠ iter k 60713199521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2859: u = 7331 + 2859*8192 = 23428259, B = 13494677266, arrivals 156/148. -/
theorem cell12_arrivals :
    iter 156 13494677266 = 1 ∧ iter 148 121452095393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13494677266 ↔ P 121452095393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 13494677266 = iter 155 121452095393 := by
  decide +kernel
/-- Cell 13 at j = 2859: u = 3235 + 2859*16384 = 46845091, B = 26982772498, arrivals 141/195. -/
theorem cell13_arrivals :
    iter 141 26982772498 = 1 ∧ iter 195 242844952481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26982772498 ↔ P 242844952481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 26982772498 = iter 194 242844952481 := by
  decide +kernel
/-- Cell 14 at j = 2859: u = 11427 + 2859*32768 = 93695139, B = 53968400146, arrivals 215/158. -/
theorem cell14_arrivals :
    iter 215 53968400146 = 1 ∧ iter 158 485715601313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53968400146 ↔ P 485715601313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53968400146 ≠ iter k 485715601313 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2859: u = 27811 + 2859*131072 = 374762659, B = 215863291666, arrivals 160/114. -/
theorem cell16_arrivals :
    iter 160 215863291666 = 1 ∧ iter 114 1942769624993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215863291666 ↔ P 1942769624993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 159, value 2. -/
theorem cell16_meet : iter 159 215863291666 = iter 159 1942769624993 := by
  decide +kernel
/-- Cell 17 at j = 2859: u = 224419 + 2859*262144 = 749694115, B = 431823810322, arrivals 161/199. -/
theorem cell17_arrivals :
    iter 161 431823810322 = 1 ∧ iter 199 3886414292897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431823810322 ↔ P 3886414292897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 431823810322 = iter 198 3886414292897 := by
  decide +kernel
/-- Cell 18 at j = 2859: u = 93347 + 2859*524288 = 1499032739, B = 863442857746, arrivals 116/146. -/
theorem cell18_arrivals :
    iter 116 863442857746 = 1 ∧ iter 146 7770985719713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863442857746 ↔ P 7770985719713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 2. -/
theorem cell18_meet : iter 145 863442857746 = iter 145 7770985719713 := by
  decide +kernel
/-- Cell 28 at j = 2859: u = 409824419 + 2859*452984832 = 1295493459107, B = 746204232445714, arrivals 308/308. -/
theorem cell28_arrivals :
    iter 308 746204232445714 = 1 ∧ iter 308 6715838092011425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746204232445714 ↔ P 6715838092011425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 102, value 3912887. -/
theorem cell28_meet : iter 102 746204232445714 = iter 102 6715838092011425 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2859: [3, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26354962 ≠ iter k 237194657 ∧
    iter k 6745911058 ≠ iter k 60713199521 ∧
    iter k 53968400146 ≠ iter k 485715601313 :=
  ⟨cell3_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2859
