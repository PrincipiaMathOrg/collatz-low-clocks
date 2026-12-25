set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2451.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2451, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2451 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2451.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2451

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










/-- Cell 0 at j = 2451: u = 0 + 2451*2 = 4902, B = 2823634, arrivals 74/158. -/
theorem cell0_arrivals :
    iter 74 2823634 = 1 ∧ iter 158 25412705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2823634 ↔ P 25412705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 2823634 = iter 157 25412705 := by
  decide +kernel
/-- Cell 1 at j = 2451: u = 1 + 2451*4 = 9805, B = 5647762, arrivals 102/105. -/
theorem cell1_arrivals :
    iter 102 5647762 = 1 ∧ iter 105 50829857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5647762 ↔ P 50829857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5647762 ≠ iter k 50829857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2451: u = 7 + 2451*8 = 19615, B = 11298322, arrivals 60/179. -/
theorem cell2_arrivals :
    iter 60 11298322 = 1 ∧ iter 179 101684897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11298322 ↔ P 101684897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11298322 ≠ iter k 101684897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2451: u = 11 + 2451*16 = 39227, B = 22594834, arrivals 107/96. -/
theorem cell3_arrivals :
    iter 107 22594834 = 1 ∧ iter 96 203353505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22594834 ↔ P 203353505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22594834 ≠ iter k 203353505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2451: u = 19 + 2451*32 = 78451, B = 45187858, arrivals 135/162. -/
theorem cell4_arrivals :
    iter 135 45187858 = 1 ∧ iter 162 406690721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45187858 ↔ P 406690721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45187858 ≠ iter k 406690721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2451: u = 3 + 2451*64 = 156867, B = 90355474, arrivals 63/125. -/
theorem cell5_arrivals :
    iter 63 90355474 = 1 ∧ iter 125 813199265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90355474 ↔ P 813199265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 90355474 = iter 124 813199265 := by
  decide +kernel
/-- Cell 6 at j = 2451: u = 99 + 2451*128 = 313827, B = 180764434, arrivals 129/164. -/
theorem cell6_arrivals :
    iter 129 180764434 = 1 ∧ iter 164 1626879905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180764434 ↔ P 1626879905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 180764434 ≠ iter k 1626879905 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2451: u = 35 + 2451*256 = 627491, B = 361434898, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 361434898 = 1 ∧ iter 165 3252914081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361434898 ↔ P 3252914081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 122122019. -/
theorem cell7_meet : iter 19 361434898 = iter 19 3252914081 := by
  decide +kernel
/-- Cell 8 at j = 2451: u = 419 + 2451*512 = 1255331, B = 723070738, arrivals 112/166. -/
theorem cell8_arrivals :
    iter 112 723070738 = 1 ∧ iter 166 6507636641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 723070738 ↔ P 6507636641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 723070738 = iter 165 6507636641 := by
  decide +kernel
/-- Cell 9 at j = 2451: u = 675 + 2451*1024 = 2510499, B = 1446047506, arrivals 129/102. -/
theorem cell9_arrivals :
    iter 129 1446047506 = 1 ∧ iter 102 13014427553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1446047506 ↔ P 13014427553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1446047506 ≠ iter k 13014427553 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2451: u = 163 + 2451*2048 = 5019811, B = 2891411218, arrivals 171/133. -/
theorem cell10_arrivals :
    iter 171 2891411218 = 1 ∧ iter 133 26022700961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2891411218 ↔ P 26022700961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2891411218 = iter 170 26022700961 := by
  decide +kernel
/-- Cell 11 at j = 2451: u = 1187 + 2451*4096 = 10040483, B = 5783318290, arrivals 188/123. -/
theorem cell11_arrivals :
    iter 188 5783318290 = 1 ∧ iter 123 52049864609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5783318290 ↔ P 52049864609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5783318290 ≠ iter k 52049864609 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2451: u = 7331 + 2451*8192 = 20085923, B = 11569491730, arrivals 189/189. -/
theorem cell12_arrivals :
    iter 189 11569491730 = 1 ∧ iter 189 104125425569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11569491730 ↔ P 104125425569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 123, value 47. -/
theorem cell12_meet : iter 123 11569491730 = iter 123 104125425569 := by
  decide +kernel
/-- Cell 13 at j = 2451: u = 3235 + 2451*16384 = 40160419, B = 23132401426, arrivals 133/174. -/
theorem cell13_arrivals :
    iter 133 23132401426 = 1 ∧ iter 174 208191612833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23132401426 ↔ P 208191612833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23132401426 ≠ iter k 208191612833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2451: u = 11427 + 2451*32768 = 80325795, B = 46267658002, arrivals 191/210. -/
theorem cell14_arrivals :
    iter 191 46267658002 = 1 ∧ iter 210 416408922017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46267658002 ↔ P 416408922017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 46267658002 ≠ iter k 416408922017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2451: u = 27811 + 2451*131072 = 321285283, B = 185060323090, arrivals 174/136. -/
theorem cell16_arrivals :
    iter 174 185060323090 = 1 ∧ iter 136 1665542907809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185060323090 ↔ P 1665542907809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 185060323090 = iter 173 1665542907809 := by
  decide +kernel
/-- Cell 17 at j = 2451: u = 224419 + 2451*262144 = 642739363, B = 370217873170, arrivals 140/137. -/
theorem cell17_arrivals :
    iter 140 370217873170 = 1 ∧ iter 137 3331960858529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370217873170 ↔ P 3331960858529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 370217873170 ≠ iter k 3331960858529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2451: u = 93347 + 2451*524288 = 1285123235, B = 740230983442, arrivals 195/141. -/
theorem cell18_arrivals :
    iter 195 740230983442 = 1 ∧ iter 141 6662078850977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740230983442 ↔ P 6662078850977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 740230983442 = iter 194 6662078850977 := by
  decide +kernel
/-- Cell 28 at j = 2451: u = 409824419 + 2451*452984832 = 1110675647651, B = 639749173047058, arrivals 200/238. -/
theorem cell28_arrivals :
    iter 200 639749173047058 = 1 ∧ iter 238 5757742557423521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 639749173047058 ↔ P 5757742557423521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 639749173047058 = iter 237 5757742557423521 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2451: [1, 2, 3, 4, 6, 9, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5647762 ≠ iter k 50829857 ∧
    iter k 11298322 ≠ iter k 101684897 ∧
    iter k 22594834 ≠ iter k 203353505 ∧
    iter k 45187858 ≠ iter k 406690721 ∧
    iter k 180764434 ≠ iter k 1626879905 ∧
    iter k 1446047506 ≠ iter k 13014427553 ∧
    iter k 5783318290 ≠ iter k 52049864609 ∧
    iter k 23132401426 ≠ iter k 208191612833 ∧
    iter k 46267658002 ≠ iter k 416408922017 ∧
    iter k 370217873170 ≠ iter k 3331960858529 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2451
