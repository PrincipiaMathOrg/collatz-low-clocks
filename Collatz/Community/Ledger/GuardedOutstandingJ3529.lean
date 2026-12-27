set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3529.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3529, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3529 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3529.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3529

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










/-- Cell 0 at j = 3529: u = 0 + 3529*2 = 7058, B = 4065490, arrivals 60/92. -/
theorem cell0_arrivals :
    iter 60 4065490 = 1 ∧ iter 92 36589409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4065490 ↔ P 36589409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 2. -/
theorem cell0_meet : iter 91 4065490 = iter 91 36589409 := by
  decide +kernel
/-- Cell 1 at j = 3529: u = 1 + 3529*4 = 14117, B = 8131474, arrivals 131/215. -/
theorem cell1_arrivals :
    iter 131 8131474 = 1 ∧ iter 215 73183265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8131474 ↔ P 73183265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 214, value 2. -/
theorem cell1_meet : iter 214 8131474 = iter 214 73183265 := by
  decide +kernel
/-- Cell 2 at j = 3529: u = 7 + 3529*8 = 28239, B = 16265746, arrivals 94/143. -/
theorem cell2_arrivals :
    iter 94 16265746 = 1 ∧ iter 143 146391713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16265746 ↔ P 146391713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16265746 ≠ iter k 146391713 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3529: u = 11 + 3529*16 = 56475, B = 32529682, arrivals 133/63. -/
theorem cell3_arrivals :
    iter 133 32529682 = 1 ∧ iter 63 292767137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32529682 ↔ P 292767137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 32529682 = iter 132 292767137 := by
  decide +kernel
/-- Cell 4 at j = 3529: u = 19 + 3529*32 = 112947, B = 65057554, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 65057554 = 1 ∧ iter 134 585517985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65057554 ↔ P 585517985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 38. -/
theorem cell4_meet : iter 119 65057554 = iter 119 585517985 := by
  decide +kernel
/-- Cell 5 at j = 3529: u = 3 + 3529*64 = 225859, B = 130094866, arrivals 165/65. -/
theorem cell5_arrivals :
    iter 165 130094866 = 1 ∧ iter 65 1170853793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130094866 ↔ P 1170853793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 164, value 2. -/
theorem cell5_meet : iter 164 130094866 = iter 164 1170853793 := by
  decide +kernel
/-- Cell 6 at j = 3529: u = 99 + 3529*128 = 451811, B = 260243218, arrivals 66/66. -/
theorem cell6_arrivals :
    iter 66 260243218 = 1 ∧ iter 66 2342188961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260243218 ↔ P 2342188961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 43965632. -/
theorem cell6_meet : iter 20 260243218 = iter 20 2342188961 := by
  decide +kernel
/-- Cell 7 at j = 3529: u = 35 + 3529*256 = 903459, B = 520392466, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 520392466 = 1 ∧ iter 156 4683532193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520392466 ↔ P 4683532193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 78147011. -/
theorem cell7_meet : iter 17 520392466 = iter 17 4683532193 := by
  decide +kernel
/-- Cell 8 at j = 3529: u = 419 + 3529*512 = 1807267, B = 1040985874, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 1040985874 = 1 ∧ iter 122 9368872865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040985874 ↔ P 9368872865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 58621574. -/
theorem cell8_meet : iter 20 1040985874 = iter 20 9368872865 := by
  decide +kernel
/-- Cell 9 at j = 3529: u = 675 + 3529*1024 = 3614371, B = 2081877778, arrivals 69/69. -/
theorem cell9_arrivals :
    iter 69 2081877778 = 1 ∧ iter 69 18736900001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2081877778 ↔ P 18736900001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 58618928. -/
theorem cell9_meet : iter 21 2081877778 = iter 21 18736900001 := by
  decide +kernel
/-- Cell 10 at j = 3529: u = 163 + 3529*2048 = 7227555, B = 4163071762, arrivals 102/159. -/
theorem cell10_arrivals :
    iter 102 4163071762 = 1 ∧ iter 159 37467645857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4163071762 ↔ P 37467645857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4163071762 ≠ iter k 37467645857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3529: u = 1187 + 3529*4096 = 14455971, B = 8326639378, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 8326639378 = 1 ∧ iter 168 74939754401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8326639378 ↔ P 74939754401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 62590907. -/
theorem cell11_meet : iter 34 8326639378 = iter 34 74939754401 := by
  decide +kernel
/-- Cell 12 at j = 3529: u = 7331 + 3529*8192 = 28916899, B = 16656133906, arrivals 153/172. -/
theorem cell12_arrivals :
    iter 153 16656133906 = 1 ∧ iter 172 149905205153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16656133906 ↔ P 149905205153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16656133906 ≠ iter k 149905205153 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3529: u = 3235 + 3529*16384 = 57822371, B = 33305685778, arrivals 162/200. -/
theorem cell13_arrivals :
    iter 162 33305685778 = 1 ∧ iter 200 299751172001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33305685778 ↔ P 299751172001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 33305685778 = iter 199 299751172001 := by
  decide +kernel
/-- Cell 14 at j = 3529: u = 11427 + 3529*32768 = 115649699, B = 66614226706, arrivals 109/171. -/
theorem cell14_arrivals :
    iter 109 66614226706 = 1 ∧ iter 171 599528040353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66614226706 ↔ P 599528040353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 66614226706 = iter 170 599528040353 := by
  decide +kernel
/-- Cell 16 at j = 3529: u = 27811 + 3529*131072 = 462580899, B = 266446597906, arrivals 173/165. -/
theorem cell16_arrivals :
    iter 173 266446597906 = 1 ∧ iter 165 2398019381153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266446597906 ↔ P 2398019381153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 266446597906 = iter 172 2398019381153 := by
  decide +kernel
/-- Cell 17 at j = 3529: u = 224419 + 3529*262144 = 925330595, B = 532990422802, arrivals 131/242. -/
theorem cell17_arrivals :
    iter 131 532990422802 = 1 ∧ iter 242 4796913805217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532990422802 ↔ P 4796913805217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 532990422802 ≠ iter k 4796913805217 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3529: u = 93347 + 3529*524288 = 1850305699, B = 1065776082706, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1065776082706 = 1 ∧ iter 175 9591984744353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065776082706 ↔ P 9591984744353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 78, value 1587863. -/
theorem cell18_meet : iter 78 1065776082706 = iter 78 9591984744353 := by
  decide +kernel
/-- Cell 28 at j = 3529: u = 409824419 + 3529*452984832 = 1598993296547, B = 921020138811154, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 921020138811154 = 1 ∧ iter 248 8289181249300385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921020138811154 ↔ P 8289181249300385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 649055568935. -/
theorem cell28_meet : iter 39 921020138811154 = iter 39 8289181249300385 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3529: [2, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16265746 ≠ iter k 146391713 ∧
    iter k 4163071762 ≠ iter k 37467645857 ∧
    iter k 16656133906 ≠ iter k 149905205153 ∧
    iter k 532990422802 ≠ iter k 4796913805217 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3529
