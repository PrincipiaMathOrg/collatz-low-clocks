set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1899.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1899, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1899 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1899.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1899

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










/-- Cell 0 at j = 1899: u = 0 + 1899*2 = 3798, B = 2187730, arrivals 156/118. -/
theorem cell0_arrivals :
    iter 156 2187730 = 1 ∧ iter 118 19689569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2187730 ↔ P 19689569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 155, value 2. -/
theorem cell0_meet : iter 155 2187730 = iter 155 19689569 := by
  decide +kernel
/-- Cell 1 at j = 1899: u = 1 + 1899*4 = 7597, B = 4375954, arrivals 157/157. -/
theorem cell1_arrivals :
    iter 157 4375954 = 1 ∧ iter 157 39383585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4375954 ↔ P 39383585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 69, value 3341. -/
theorem cell1_meet : iter 69 4375954 = iter 69 39383585 := by
  decide +kernel
/-- Cell 2 at j = 1899: u = 7 + 1899*8 = 15199, B = 8754706, arrivals 112/66. -/
theorem cell2_arrivals :
    iter 112 8754706 = 1 ∧ iter 66 78792353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8754706 ↔ P 78792353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 8754706 = iter 111 78792353 := by
  decide +kernel
/-- Cell 3 at j = 1899: u = 11 + 1899*16 = 30395, B = 17507602, arrivals 159/159. -/
theorem cell3_arrivals :
    iter 159 17507602 = 1 ∧ iter 159 157568417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17507602 ↔ P 157568417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 394814. -/
theorem cell3_meet : iter 34 17507602 = iter 34 157568417 := by
  decide +kernel
/-- Cell 4 at j = 1899: u = 19 + 1899*32 = 60787, B = 35013394, arrivals 160/133. -/
theorem cell4_arrivals :
    iter 160 35013394 = 1 ∧ iter 133 315120545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35013394 ↔ P 315120545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35013394 ≠ iter k 315120545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1899: u = 3 + 1899*64 = 121539, B = 70006546, arrivals 118/199. -/
theorem cell5_arrivals :
    iter 118 70006546 = 1 ∧ iter 199 630058913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70006546 ↔ P 630058913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70006546 ≠ iter k 630058913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1899: u = 99 + 1899*128 = 243171, B = 140066578, arrivals 208/70. -/
theorem cell6_arrivals :
    iter 208 140066578 = 1 ∧ iter 70 1260599201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140066578 ↔ P 1260599201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 207, value 2. -/
theorem cell6_meet : iter 207 140066578 = iter 207 1260599201 := by
  decide +kernel
/-- Cell 7 at j = 1899: u = 35 + 1899*256 = 486179, B = 280039186, arrivals 190/190. -/
theorem cell7_arrivals :
    iter 190 280039186 = 1 ∧ iter 190 2520352673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280039186 ↔ P 2520352673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 141929921. -/
theorem cell7_meet : iter 20 280039186 = iter 20 2520352673 := by
  decide +kernel
/-- Cell 8 at j = 1899: u = 419 + 1899*512 = 972707, B = 560279314, arrivals 145/118. -/
theorem cell8_arrivals :
    iter 145 560279314 = 1 ∧ iter 118 5042513825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560279314 ↔ P 5042513825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 560279314 ≠ iter k 5042513825 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1899: u = 675 + 1899*1024 = 1945251, B = 1120464658, arrivals 119/127. -/
theorem cell9_arrivals :
    iter 119 1120464658 = 1 ∧ iter 127 10084181921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120464658 ↔ P 10084181921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 126, value 2. -/
theorem cell9_meet : iter 126 1120464658 = iter 126 10084181921 := by
  decide +kernel
/-- Cell 10 at j = 1899: u = 163 + 1899*2048 = 3889315, B = 2240245522, arrivals 109/147. -/
theorem cell10_arrivals :
    iter 109 2240245522 = 1 ∧ iter 147 20162209697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2240245522 ↔ P 20162209697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2240245522 = iter 146 20162209697 := by
  decide +kernel
/-- Cell 11 at j = 1899: u = 1187 + 1899*4096 = 7779491, B = 4480986898, arrivals 194/194. -/
theorem cell11_arrivals :
    iter 194 4480986898 = 1 ∧ iter 194 40328882081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4480986898 ↔ P 40328882081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 93, value 36092. -/
theorem cell11_meet : iter 93 4480986898 = iter 93 40328882081 := by
  decide +kernel
/-- Cell 12 at j = 1899: u = 7331 + 1899*8192 = 15563939, B = 8964828946, arrivals 141/149. -/
theorem cell12_arrivals :
    iter 141 8964828946 = 1 ∧ iter 149 80683460513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8964828946 ↔ P 80683460513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 148, value 2. -/
theorem cell12_meet : iter 148 8964828946 = iter 148 80683460513 := by
  decide +kernel
/-- Cell 13 at j = 1899: u = 3235 + 1899*16384 = 31116451, B = 17923075858, arrivals 112/196. -/
theorem cell13_arrivals :
    iter 112 17923075858 = 1 ∧ iter 196 161307682721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17923075858 ↔ P 161307682721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 17923075858 = iter 195 161307682721 := by
  decide +kernel
/-- Cell 14 at j = 1899: u = 11427 + 1899*32768 = 62237859, B = 35849006866, arrivals 127/197. -/
theorem cell14_arrivals :
    iter 127 35849006866 = 1 ∧ iter 197 322641061793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35849006866 ↔ P 322641061793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 35849006866 = iter 196 322641061793 := by
  decide +kernel
/-- Cell 16 at j = 1899: u = 27811 + 1899*131072 = 248933539, B = 143385718546, arrivals 172/153. -/
theorem cell16_arrivals :
    iter 172 143385718546 = 1 ∧ iter 153 1290471466913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143385718546 ↔ P 1290471466913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 143385718546 ≠ iter k 1290471466913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1899: u = 224419 + 1899*262144 = 498035875, B = 286868664082, arrivals 146/238. -/
theorem cell17_arrivals :
    iter 146 286868664082 = 1 ∧ iter 238 2581817976737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286868664082 ↔ P 2581817976737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 237, value 2. -/
theorem cell17_meet : iter 237 286868664082 = iter 237 2581817976737 := by
  decide +kernel
/-- Cell 18 at j = 1899: u = 93347 + 1899*524288 = 995716259, B = 573532565266, arrivals 193/193. -/
theorem cell18_arrivals :
    iter 193 573532565266 = 1 ∧ iter 193 5161793087393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573532565266 ↔ P 5161793087393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 42627971. -/
theorem cell18_meet : iter 47 573532565266 = iter 47 5161793087393 := by
  decide +kernel
/-- Cell 28 at j = 1899: u = 409824419 + 1899*452984832 = 860628020387, B = 495721739742994, arrivals 152/271. -/
theorem cell28_arrivals :
    iter 152 495721739742994 = 1 ∧ iter 271 4461495657686945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495721739742994 ↔ P 4461495657686945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 495721739742994 ≠ iter k 4461495657686945 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1899: [4, 5, 8, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35013394 ≠ iter k 315120545 ∧
    iter k 70006546 ≠ iter k 630058913 ∧
    iter k 560279314 ≠ iter k 5042513825 ∧
    iter k 143385718546 ≠ iter k 1290471466913 ∧
    iter k 495721739742994 ≠ iter k 4461495657686945 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1899
