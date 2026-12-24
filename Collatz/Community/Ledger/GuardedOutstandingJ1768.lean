set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1768.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1768, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1768 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1768.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1768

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










/-- Cell 0 at j = 1768: u = 0 + 1768*2 = 3536, B = 2036818, arrivals 91/110. -/
theorem cell0_arrivals :
    iter 91 2036818 = 1 ∧ iter 110 18331361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2036818 ↔ P 18331361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2036818 ≠ iter k 18331361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1768: u = 1 + 1768*4 = 7073, B = 4074130, arrivals 111/92. -/
theorem cell1_arrivals :
    iter 111 4074130 = 1 ∧ iter 92 36667169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4074130 ↔ P 36667169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4074130 ≠ iter k 36667169 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1768: u = 7 + 1768*8 = 14151, B = 8151058, arrivals 85/93. -/
theorem cell2_arrivals :
    iter 85 8151058 = 1 ∧ iter 93 73359521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8151058 ↔ P 73359521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 92, value 2. -/
theorem cell2_meet : iter 92 8151058 = iter 92 73359521 := by
  decide +kernel
/-- Cell 3 at j = 1768: u = 11 + 1768*16 = 28299, B = 16300306, arrivals 132/94. -/
theorem cell3_arrivals :
    iter 132 16300306 = 1 ∧ iter 94 146702753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16300306 ↔ P 146702753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 131, value 2. -/
theorem cell3_meet : iter 131 16300306 = iter 131 146702753 := by
  decide +kernel
/-- Cell 4 at j = 1768: u = 19 + 1768*32 = 56595, B = 32598802, arrivals 144/144. -/
theorem cell4_arrivals :
    iter 144 32598802 = 1 ∧ iter 144 293389217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32598802 ↔ P 293389217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 85, value 7472. -/
theorem cell4_meet : iter 85 32598802 = iter 85 293389217 := by
  decide +kernel
/-- Cell 5 at j = 1768: u = 3 + 1768*64 = 113155, B = 65177362, arrivals 134/96. -/
theorem cell5_arrivals :
    iter 134 65177362 = 1 ∧ iter 96 586596257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65177362 ↔ P 586596257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 65177362 = iter 133 586596257 := by
  decide +kernel
/-- Cell 6 at j = 1768: u = 99 + 1768*128 = 226403, B = 130408210, arrivals 97/100. -/
theorem cell6_arrivals :
    iter 97 130408210 = 1 ∧ iter 100 1173673889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130408210 ↔ P 1173673889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 130408210 ≠ iter k 1173673889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1768: u = 35 + 1768*256 = 452643, B = 260722450, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 260722450 = 1 ∧ iter 82 2346502049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260722450 ↔ P 2346502049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26101685. -/
theorem cell7_meet : iter 16 260722450 = iter 16 2346502049 := by
  decide +kernel
/-- Cell 8 at j = 1768: u = 419 + 1768*512 = 905635, B = 521645842, arrivals 202/202. -/
theorem cell8_arrivals :
    iter 202 521645842 = 1 ∧ iter 202 4694812577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521645842 ↔ P 4694812577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 39167615. -/
theorem cell8_meet : iter 18 521645842 = iter 18 4694812577 := by
  decide +kernel
/-- Cell 9 at j = 1768: u = 675 + 1768*1024 = 1811107, B = 1043197714, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 1043197714 = 1 ∧ iter 138 9388779425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043197714 ↔ P 9388779425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 33044699. -/
theorem cell9_meet : iter 24 1043197714 = iter 24 9388779425 := by
  decide +kernel
/-- Cell 10 at j = 1768: u = 163 + 1768*2048 = 3621027, B = 2085711634, arrivals 101/142. -/
theorem cell10_arrivals :
    iter 101 2085711634 = 1 ∧ iter 142 18771404705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2085711634 ↔ P 18771404705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2085711634 ≠ iter k 18771404705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1768: u = 1187 + 1768*4096 = 7242915, B = 4171919122, arrivals 216/102. -/
theorem cell11_arrivals :
    iter 216 4171919122 = 1 ∧ iter 102 37547272097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4171919122 ↔ P 37547272097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 215, value 2. -/
theorem cell11_meet : iter 215 4171919122 = iter 215 37547272097 := by
  decide +kernel
/-- Cell 12 at j = 1768: u = 7331 + 1768*8192 = 14490787, B = 8346693394, arrivals 106/106. -/
theorem cell12_arrivals :
    iter 106 8346693394 = 1 ∧ iter 106 75120240545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8346693394 ↔ P 75120240545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 81, value 4664. -/
theorem cell12_meet : iter 81 8346693394 = iter 81 75120240545 := by
  decide +kernel
/-- Cell 13 at j = 1768: u = 3235 + 1768*16384 = 28970147, B = 16686804754, arrivals 123/180. -/
theorem cell13_arrivals :
    iter 123 16686804754 = 1 ∧ iter 180 150181242785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16686804754 ↔ P 150181242785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16686804754 ≠ iter k 150181242785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1768: u = 11427 + 1768*32768 = 57945251, B = 33376464658, arrivals 200/173. -/
theorem cell14_arrivals :
    iter 200 33376464658 = 1 ∧ iter 173 300388181921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33376464658 ↔ P 300388181921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33376464658 ≠ iter k 300388181921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1768: u = 27811 + 1768*131072 = 231763107, B = 133495549714, arrivals 145/183. -/
theorem cell16_arrivals :
    iter 145 133495549714 = 1 ∧ iter 183 1201459947425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133495549714 ↔ P 1201459947425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 133495549714 = iter 182 1201459947425 := by
  decide +kernel
/-- Cell 17 at j = 1768: u = 224419 + 1768*262144 = 463695011, B = 267088326418, arrivals 260/249. -/
theorem cell17_arrivals :
    iter 260 267088326418 = 1 ∧ iter 249 2403794937761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267088326418 ↔ P 2403794937761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 267088326418 ≠ iter k 2403794937761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1768: u = 93347 + 1768*524288 = 927034531, B = 533971889938, arrivals 204/158. -/
theorem cell18_arrivals :
    iter 204 533971889938 = 1 ∧ iter 158 4805747009441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533971889938 ↔ P 4805747009441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 533971889938 = iter 203 4805747009441 := by
  decide +kernel
/-- Cell 28 at j = 1768: u = 409824419 + 1768*452984832 = 801287007395, B = 461541316259602, arrivals 293/133. -/
theorem cell28_arrivals :
    iter 293 461541316259602 = 1 ∧ iter 133 4153871846336417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461541316259602 ↔ P 4153871846336417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 292, value 2. -/
theorem cell28_meet : iter 292 461541316259602 = iter 292 4153871846336417 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1768: [0, 1, 6, 10, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2036818 ≠ iter k 18331361 ∧
    iter k 4074130 ≠ iter k 36667169 ∧
    iter k 130408210 ≠ iter k 1173673889 ∧
    iter k 2085711634 ≠ iter k 18771404705 ∧
    iter k 16686804754 ≠ iter k 150181242785 ∧
    iter k 33376464658 ≠ iter k 300388181921 ∧
    iter k 267088326418 ≠ iter k 2403794937761 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1768
