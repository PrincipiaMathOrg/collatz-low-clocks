set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 898.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 898, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 898 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 898.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ898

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










/-- Cell 0 at j = 898: u = 0 + 898*2 = 1796, B = 1034578, arrivals 90/193. -/
theorem cell0_arrivals :
    iter 90 1034578 = 1 ∧ iter 193 9311201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034578 ↔ P 9311201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1034578 ≠ iter k 9311201 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 898: u = 1 + 898*4 = 3593, B = 2069650, arrivals 56/64. -/
theorem cell1_arrivals :
    iter 56 2069650 = 1 ∧ iter 64 18626849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2069650 ↔ P 18626849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 63, value 2. -/
theorem cell1_meet : iter 63 2069650 = iter 63 18626849 := by
  decide +kernel
/-- Cell 2 at j = 898: u = 7 + 898*8 = 7191, B = 4142098, arrivals 65/168. -/
theorem cell2_arrivals :
    iter 65 4142098 = 1 ∧ iter 168 37278881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4142098 ↔ P 37278881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4142098 ≠ iter k 37278881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 898: u = 11 + 898*16 = 14379, B = 8282386, arrivals 93/253. -/
theorem cell3_arrivals :
    iter 93 8282386 = 1 ∧ iter 253 74541473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8282386 ↔ P 74541473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 252, value 2. -/
theorem cell3_meet : iter 252 8282386 = iter 252 74541473 := by
  decide +kernel
/-- Cell 4 at j = 898: u = 19 + 898*32 = 28755, B = 16562962, arrivals 105/113. -/
theorem cell4_arrivals :
    iter 105 16562962 = 1 ∧ iter 113 149066657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16562962 ↔ P 149066657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 112, value 2. -/
theorem cell4_meet : iter 112 16562962 = iter 112 149066657 := by
  decide +kernel
/-- Cell 5 at j = 898: u = 3 + 898*64 = 57475, B = 33105682, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 33105682 = 1 ∧ iter 152 297951137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33105682 ↔ P 297951137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 1769627. -/
theorem cell5_meet : iter 28 33105682 = iter 28 297951137 := by
  decide +kernel
/-- Cell 6 at j = 898: u = 99 + 898*128 = 115043, B = 66264850, arrivals 172/153. -/
theorem cell6_arrivals :
    iter 172 66264850 = 1 ∧ iter 153 596383649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66264850 ↔ P 596383649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 66264850 ≠ iter k 596383649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 898: u = 35 + 898*256 = 229923, B = 132435730, arrivals 143/97. -/
theorem cell7_arrivals :
    iter 143 132435730 = 1 ∧ iter 97 1191921569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132435730 ↔ P 1191921569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 142, value 2. -/
theorem cell7_meet : iter 142 132435730 = iter 142 1191921569 := by
  decide +kernel
/-- Cell 8 at j = 898: u = 419 + 898*512 = 460195, B = 265072402, arrivals 220/117. -/
theorem cell8_arrivals :
    iter 220 265072402 = 1 ∧ iter 117 2385651617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265072402 ↔ P 2385651617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 265072402 ≠ iter k 2385651617 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 898: u = 675 + 898*1024 = 920227, B = 530050834, arrivals 148/259. -/
theorem cell9_arrivals :
    iter 148 530050834 = 1 ∧ iter 259 4770457505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530050834 ↔ P 4770457505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 530050834 ≠ iter k 4770457505 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 898: u = 163 + 898*2048 = 1839267, B = 1059417874, arrivals 100/138. -/
theorem cell10_arrivals :
    iter 100 1059417874 = 1 ∧ iter 138 9534760865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059417874 ↔ P 9534760865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 1059417874 = iter 137 9534760865 := by
  decide +kernel
/-- Cell 11 at j = 898: u = 1187 + 898*4096 = 3679395, B = 2119331602, arrivals 223/150. -/
theorem cell11_arrivals :
    iter 223 2119331602 = 1 ∧ iter 150 19073984417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2119331602 ↔ P 19073984417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2119331602 ≠ iter k 19073984417 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 898: u = 7331 + 898*8192 = 7363747, B = 4241518354, arrivals 148/178. -/
theorem cell12_arrivals :
    iter 148 4241518354 = 1 ∧ iter 178 38173665185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4241518354 ↔ P 38173665185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 4241518354 = iter 177 38173665185 := by
  decide +kernel
/-- Cell 13 at j = 898: u = 3235 + 898*16384 = 14716067, B = 8476454674, arrivals 160/152. -/
theorem cell13_arrivals :
    iter 160 8476454674 = 1 ∧ iter 152 76288092065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8476454674 ↔ P 76288092065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 8476454674 = iter 159 76288092065 := by
  decide +kernel
/-- Cell 14 at j = 898: u = 11427 + 898*32768 = 29437091, B = 16955764498, arrivals 77/123. -/
theorem cell14_arrivals :
    iter 77 16955764498 = 1 ∧ iter 123 152601880481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16955764498 ↔ P 152601880481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 2. -/
theorem cell14_meet : iter 122 16955764498 = iter 122 152601880481 := by
  decide +kernel
/-- Cell 16 at j = 898: u = 27811 + 898*131072 = 117730467, B = 67812749074, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 67812749074 = 1 ∧ iter 125 610314741665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67812749074 ↔ P 610314741665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 100690337. -/
theorem cell16_meet : iter 30 67812749074 = iter 30 610314741665 := by
  decide +kernel
/-- Cell 17 at j = 898: u = 224419 + 898*262144 = 235629731, B = 135722725138, arrivals 107/145. -/
theorem cell17_arrivals :
    iter 107 135722725138 = 1 ∧ iter 145 1221504526241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135722725138 ↔ P 1221504526241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 135722725138 = iter 144 1221504526241 := by
  decide +kernel
/-- Cell 18 at j = 898: u = 93347 + 898*524288 = 470903971, B = 271240687378, arrivals 184/230. -/
theorem cell18_arrivals :
    iter 184 271240687378 = 1 ∧ iter 230 2441166186401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271240687378 ↔ P 2441166186401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 271240687378 = iter 229 2441166186401 := by
  decide +kernel
/-- Cell 28 at j = 898: u = 409824419 + 898*452984832 = 407190203555, B = 234541557247762, arrivals 281/281. -/
theorem cell28_arrivals :
    iter 281 234541557247762 = 1 ∧ iter 281 2110874015229857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234541557247762 ↔ P 2110874015229857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 30990874439. -/
theorem cell28_meet : iter 43 234541557247762 = iter 43 2110874015229857 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 898: [0, 2, 6, 8, 9, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1034578 ≠ iter k 9311201 ∧
    iter k 4142098 ≠ iter k 37278881 ∧
    iter k 66264850 ≠ iter k 596383649 ∧
    iter k 265072402 ≠ iter k 2385651617 ∧
    iter k 530050834 ≠ iter k 4770457505 ∧
    iter k 2119331602 ≠ iter k 19073984417 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ898
