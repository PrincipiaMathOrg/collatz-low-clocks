set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2980.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2980, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2980 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2980.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2980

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










/-- Cell 0 at j = 2980: u = 0 + 2980*2 = 5960, B = 3433042, arrivals 163/125. -/
theorem cell0_arrivals :
    iter 163 3433042 = 1 ∧ iter 125 30897377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3433042 ↔ P 30897377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3433042 = iter 162 30897377 := by
  decide +kernel
/-- Cell 1 at j = 2980: u = 1 + 2980*4 = 11921, B = 6866578, arrivals 145/56. -/
theorem cell1_arrivals :
    iter 145 6866578 = 1 ∧ iter 56 61799201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6866578 ↔ P 61799201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6866578 ≠ iter k 61799201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2980: u = 7 + 2980*8 = 23847, B = 13735954, arrivals 57/127. -/
theorem cell2_arrivals :
    iter 57 13735954 = 1 ∧ iter 127 123623585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13735954 ↔ P 123623585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13735954 = iter 126 123623585 := by
  decide +kernel
/-- Cell 3 at j = 2980: u = 11 + 2980*16 = 47691, B = 27470098, arrivals 155/128. -/
theorem cell3_arrivals :
    iter 155 27470098 = 1 ∧ iter 128 247230881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27470098 ↔ P 247230881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27470098 ≠ iter k 247230881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2980: u = 19 + 2980*32 = 95379, B = 54938386, arrivals 148/91. -/
theorem cell4_arrivals :
    iter 148 54938386 = 1 ∧ iter 91 494445473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54938386 ↔ P 494445473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54938386 ≠ iter k 494445473 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2980: u = 3 + 2980*64 = 190723, B = 109856530, arrivals 160/160. -/
theorem cell5_arrivals :
    iter 160 109856530 = 1 ∧ iter 160 988708769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109856530 ↔ P 988708769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 8361083. -/
theorem cell5_meet : iter 37 109856530 = iter 37 988708769 := by
  decide +kernel
/-- Cell 6 at j = 2980: u = 99 + 2980*128 = 381539, B = 219766546, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 219766546 = 1 ∧ iter 150 1977898913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219766546 ↔ P 1977898913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 63, value 4907. -/
theorem cell6_meet : iter 63 219766546 = iter 63 1977898913 := by
  decide +kernel
/-- Cell 7 at j = 2980: u = 35 + 2980*256 = 762915, B = 439439122, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 439439122 = 1 ∧ iter 159 3954952097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439439122 ↔ P 3954952097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43993532. -/
theorem cell7_meet : iter 16 439439122 = iter 16 3954952097 := by
  decide +kernel
/-- Cell 8 at j = 2980: u = 419 + 2980*512 = 1526179, B = 879079186, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 879079186 = 1 ∧ iter 133 7911712673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879079186 ↔ P 7911712673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 118, value 38. -/
theorem cell8_meet : iter 118 879079186 = iter 118 7911712673 := by
  decide +kernel
/-- Cell 9 at j = 2980: u = 675 + 2980*1024 = 3052195, B = 1758064402, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 1758064402 = 1 ∧ iter 172 15822579617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1758064402 ↔ P 15822579617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 5575196. -/
theorem cell9_meet : iter 40 1758064402 = iter 40 15822579617 := by
  decide +kernel
/-- Cell 10 at j = 2980: u = 163 + 2980*2048 = 6103203, B = 3515445010, arrivals 173/162. -/
theorem cell10_arrivals :
    iter 173 3515445010 = 1 ∧ iter 162 31639005089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3515445010 ↔ P 31639005089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3515445010 ≠ iter k 31639005089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2980: u = 1187 + 2980*4096 = 12207267, B = 7031385874, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 7031385874 = 1 ∧ iter 147 63282472865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7031385874 ↔ P 63282472865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 111364328. -/
theorem cell11_meet : iter 25 7031385874 = iter 25 63282472865 := by
  decide +kernel
/-- Cell 12 at j = 2980: u = 7331 + 2980*8192 = 24419491, B = 14065626898, arrivals 148/194. -/
theorem cell12_arrivals :
    iter 148 14065626898 = 1 ∧ iter 194 126590642081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14065626898 ↔ P 126590642081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 14065626898 = iter 193 126590642081 := by
  decide +kernel
/-- Cell 13 at j = 2980: u = 3235 + 2980*16384 = 48827555, B = 28124671762, arrivals 138/241. -/
theorem cell13_arrivals :
    iter 138 28124671762 = 1 ∧ iter 241 253122045857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28124671762 ↔ P 253122045857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28124671762 ≠ iter k 253122045857 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2980: u = 11427 + 2980*32768 = 97660067, B = 56252198674, arrivals 150/139. -/
theorem cell14_arrivals :
    iter 150 56252198674 = 1 ∧ iter 139 506269788065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56252198674 ↔ P 506269788065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56252198674 ≠ iter k 506269788065 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2980: u = 27811 + 2980*131072 = 390622371, B = 224998485778, arrivals 225/225. -/
theorem cell16_arrivals :
    iter 225 224998485778 = 1 ∧ iter 225 2024986372001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224998485778 ↔ P 2024986372001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 68, value 343262468. -/
theorem cell16_meet : iter 68 224998485778 = iter 68 2024986372001 := by
  decide +kernel
/-- Cell 17 at j = 2980: u = 224419 + 2980*262144 = 781413539, B = 450094198546, arrivals 142/142. -/
theorem cell17_arrivals :
    iter 142 450094198546 = 1 ∧ iter 142 4050847786913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450094198546 ↔ P 4050847786913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 108, value 26885. -/
theorem cell17_meet : iter 108 450094198546 = iter 108 4050847786913 := by
  decide +kernel
/-- Cell 18 at j = 2980: u = 93347 + 2980*524288 = 1562471587, B = 899983634194, arrivals 265/265. -/
theorem cell18_arrivals :
    iter 265 899983634194 = 1 ∧ iter 265 8099852707745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899983634194 ↔ P 8099852707745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 54, value 42329801. -/
theorem cell18_meet : iter 54 899983634194 = iter 54 8099852707745 := by
  decide +kernel
/-- Cell 28 at j = 2980: u = 409824419 + 2980*452984832 = 1350304623779, B = 777775463296786, arrivals 262/259. -/
theorem cell28_arrivals :
    iter 262 777775463296786 = 1 ∧ iter 259 6999979169671073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777775463296786 ↔ P 6999979169671073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 777775463296786 ≠ iter k 6999979169671073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2980: [1, 3, 4, 10, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6866578 ≠ iter k 61799201 ∧
    iter k 27470098 ≠ iter k 247230881 ∧
    iter k 54938386 ≠ iter k 494445473 ∧
    iter k 3515445010 ≠ iter k 31639005089 ∧
    iter k 28124671762 ≠ iter k 253122045857 ∧
    iter k 56252198674 ≠ iter k 506269788065 ∧
    iter k 777775463296786 ≠ iter k 6999979169671073 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2980
