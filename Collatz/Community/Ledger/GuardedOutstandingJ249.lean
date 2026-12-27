set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 249.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 249, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 249 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 249.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ249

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










/-- Cell 0 at j = 249: u = 0 + 249*2 = 498, B = 286930, arrivals 142/180. -/
theorem cell0_arrivals :
    iter 142 286930 = 1 ∧ iter 180 2582369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286930 ↔ P 2582369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 179, value 2. -/
theorem cell0_meet : iter 179 286930 = iter 179 2582369 := by
  decide +kernel
/-- Cell 1 at j = 249: u = 1 + 249*4 = 997, B = 574354, arrivals 97/181. -/
theorem cell1_arrivals :
    iter 97 574354 = 1 ∧ iter 181 5169185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574354 ↔ P 5169185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 180, value 2. -/
theorem cell1_meet : iter 180 574354 = iter 180 5169185 := by
  decide +kernel
/-- Cell 2 at j = 249: u = 7 + 249*8 = 1999, B = 1151506, arrivals 98/144. -/
theorem cell2_arrivals :
    iter 98 1151506 = 1 ∧ iter 144 10363553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1151506 ↔ P 10363553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 1151506 = iter 143 10363553 := by
  decide +kernel
/-- Cell 3 at j = 249: u = 11 + 249*16 = 3995, B = 2301202, arrivals 107/107. -/
theorem cell3_arrivals :
    iter 107 2301202 = 1 ∧ iter 107 20710817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2301202 ↔ P 20710817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 437363. -/
theorem cell3_meet : iter 23 2301202 = iter 23 20710817 := by
  decide +kernel
/-- Cell 4 at j = 249: u = 19 + 249*32 = 7987, B = 4600594, arrivals 100/127. -/
theorem cell4_arrivals :
    iter 100 4600594 = 1 ∧ iter 127 41405345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4600594 ↔ P 41405345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4600594 ≠ iter k 41405345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 249: u = 3 + 249*64 = 15939, B = 9180946, arrivals 93/166. -/
theorem cell5_arrivals :
    iter 93 9180946 = 1 ∧ iter 166 82628513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9180946 ↔ P 82628513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 9180946 ≠ iter k 82628513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 249: u = 99 + 249*128 = 31971, B = 18415378, arrivals 186/186. -/
theorem cell6_arrivals :
    iter 186 18415378 = 1 ∧ iter 186 165738401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18415378 ↔ P 165738401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 2074070. -/
theorem cell6_meet : iter 19 18415378 = iter 19 165738401 := by
  decide +kernel
/-- Cell 7 at j = 249: u = 35 + 249*256 = 63779, B = 36736786, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 36736786 = 1 ∧ iter 149 330631073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36736786 ↔ P 330631073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 5516741. -/
theorem cell7_meet : iter 17 36736786 = iter 17 330631073 := by
  decide +kernel
/-- Cell 8 at j = 249: u = 419 + 249*512 = 127907, B = 73674514, arrivals 131/150. -/
theorem cell8_arrivals :
    iter 131 73674514 = 1 ∧ iter 150 663070625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73674514 ↔ P 663070625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 73674514 ≠ iter k 663070625 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 249: u = 675 + 249*1024 = 255651, B = 147255058, arrivals 124/124. -/
theorem cell9_arrivals :
    iter 124 147255058 = 1 ∧ iter 124 1325295521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147255058 ↔ P 1325295521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 874595. -/
theorem cell9_meet : iter 28 147255058 = iter 28 1325295521 := by
  decide +kernel
/-- Cell 10 at j = 249: u = 163 + 249*2048 = 510115, B = 293826322, arrivals 190/95. -/
theorem cell10_arrivals :
    iter 190 293826322 = 1 ∧ iter 95 2644436897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293826322 ↔ P 2644436897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 293826322 ≠ iter k 2644436897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 249: u = 1187 + 249*4096 = 1021091, B = 588148498, arrivals 153/153. -/
theorem cell11_arrivals :
    iter 153 588148498 = 1 ∧ iter 153 5293336481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588148498 ↔ P 5293336481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 9315200. -/
theorem cell11_meet : iter 25 588148498 = iter 25 5293336481 := by
  decide +kernel
/-- Cell 12 at j = 249: u = 7331 + 249*8192 = 2047139, B = 1179152146, arrivals 192/116. -/
theorem cell12_arrivals :
    iter 192 1179152146 = 1 ∧ iter 116 10612369313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179152146 ↔ P 10612369313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 1179152146 = iter 191 10612369313 := by
  decide +kernel
/-- Cell 13 at j = 249: u = 3235 + 249*16384 = 4082851, B = 2351722258, arrivals 82/136. -/
theorem cell13_arrivals :
    iter 82 2351722258 = 1 ∧ iter 136 21165500321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2351722258 ↔ P 21165500321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 135, value 2. -/
theorem cell13_meet : iter 135 2351722258 = iter 135 21165500321 := by
  decide +kernel
/-- Cell 14 at j = 249: u = 11427 + 249*32768 = 8170659, B = 4706299666, arrivals 118/202. -/
theorem cell14_arrivals :
    iter 118 4706299666 = 1 ∧ iter 202 42356696993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4706299666 ↔ P 42356696993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 4706299666 = iter 201 42356696993 := by
  decide +kernel
/-- Cell 16 at j = 249: u = 27811 + 249*131072 = 32664739, B = 18814889746, arrivals 139/93. -/
theorem cell16_arrivals :
    iter 139 18814889746 = 1 ∧ iter 93 169334007713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18814889746 ↔ P 169334007713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 138, value 2. -/
theorem cell16_meet : iter 138 18814889746 = iter 138 169334007713 := by
  decide +kernel
/-- Cell 17 at j = 249: u = 224419 + 249*262144 = 65498275, B = 37727006482, arrivals 167/167. -/
theorem cell17_arrivals :
    iter 167 37727006482 = 1 ∧ iter 167 339543058337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37727006482 ↔ P 339543058337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 47, value 8412212. -/
theorem cell17_meet : iter 47 37727006482 = iter 47 339543058337 := by
  decide +kernel
/-- Cell 18 at j = 249: u = 93347 + 249*524288 = 130641059, B = 75249250066, arrivals 133/168. -/
theorem cell18_arrivals :
    iter 133 75249250066 = 1 ∧ iter 168 677243250593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75249250066 ↔ P 677243250593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 75249250066 ≠ iter k 677243250593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 249: u = 409824419 + 249*452984832 = 113203047587, B = 65204955410194, arrivals 157/211. -/
theorem cell28_arrivals :
    iter 157 65204955410194 = 1 ∧ iter 211 586844598691745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65204955410194 ↔ P 586844598691745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 210, value 2. -/
theorem cell28_meet : iter 210 65204955410194 = iter 210 586844598691745 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 249: [4, 5, 8, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4600594 ≠ iter k 41405345 ∧
    iter k 9180946 ≠ iter k 82628513 ∧
    iter k 73674514 ≠ iter k 663070625 ∧
    iter k 293826322 ≠ iter k 2644436897 ∧
    iter k 75249250066 ≠ iter k 677243250593 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ249
