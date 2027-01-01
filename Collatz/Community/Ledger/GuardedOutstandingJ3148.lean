set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3148.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3148, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3148 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3148.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3148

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










/-- Cell 0 at j = 3148: u = 0 + 3148*2 = 6296, B = 3626578, arrivals 133/79. -/
theorem cell0_arrivals :
    iter 133 3626578 = 1 ∧ iter 79 32639201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3626578 ↔ P 32639201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3626578 = iter 132 32639201 := by
  decide +kernel
/-- Cell 1 at j = 3148: u = 1 + 3148*4 = 12593, B = 7253650, arrivals 153/283. -/
theorem cell1_arrivals :
    iter 153 7253650 = 1 ∧ iter 283 65282849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7253650 ↔ P 65282849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 282, value 2. -/
theorem cell1_meet : iter 282 7253650 = iter 282 65282849 := by
  decide +kernel
/-- Cell 2 at j = 3148: u = 7 + 3148*8 = 25191, B = 14510098, arrivals 127/162. -/
theorem cell2_arrivals :
    iter 127 14510098 = 1 ∧ iter 162 130590881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14510098 ↔ P 130590881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14510098 ≠ iter k 130590881 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3148: u = 11 + 3148*16 = 50379, B = 29018386, arrivals 220/101. -/
theorem cell3_arrivals :
    iter 220 29018386 = 1 ∧ iter 101 261165473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29018386 ↔ P 261165473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29018386 ≠ iter k 261165473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3148: u = 19 + 3148*32 = 100755, B = 58034962, arrivals 137/221. -/
theorem cell4_arrivals :
    iter 137 58034962 = 1 ∧ iter 221 522314657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58034962 ↔ P 522314657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 220, value 2. -/
theorem cell4_meet : iter 220 58034962 = iter 220 522314657 := by
  decide +kernel
/-- Cell 5 at j = 3148: u = 3 + 3148*64 = 201475, B = 116049682, arrivals 138/81. -/
theorem cell5_arrivals :
    iter 138 116049682 = 1 ∧ iter 81 1044447137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116049682 ↔ P 1044447137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 116049682 ≠ iter k 1044447137 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3148: u = 99 + 3148*128 = 403043, B = 232152850, arrivals 242/104. -/
theorem cell6_arrivals :
    iter 242 232152850 = 1 ∧ iter 104 2089375649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232152850 ↔ P 2089375649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 241, value 2. -/
theorem cell6_meet : iter 241 232152850 = iter 241 2089375649 := by
  decide +kernel
/-- Cell 7 at j = 3148: u = 35 + 3148*256 = 805923, B = 464211730, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 464211730 = 1 ∧ iter 159 4177905569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464211730 ↔ P 4177905569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 46473590. -/
theorem cell7_meet : iter 16 464211730 = iter 16 4177905569 := by
  decide +kernel
/-- Cell 8 at j = 3148: u = 419 + 3148*512 = 1612195, B = 928624402, arrivals 87/133. -/
theorem cell8_arrivals :
    iter 87 928624402 = 1 ∧ iter 133 8357619617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928624402 ↔ P 8357619617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 928624402 = iter 132 8357619617 := by
  decide +kernel
/-- Cell 9 at j = 3148: u = 675 + 3148*1024 = 3224227, B = 1857154834, arrivals 180/142. -/
theorem cell9_arrivals :
    iter 180 1857154834 = 1 ∧ iter 142 16714393505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1857154834 ↔ P 16714393505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1857154834 = iter 179 16714393505 := by
  decide +kernel
/-- Cell 10 at j = 3148: u = 163 + 3148*2048 = 6447267, B = 3713625874, arrivals 97/284. -/
theorem cell10_arrivals :
    iter 97 3713625874 = 1 ∧ iter 284 33422632865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3713625874 ↔ P 33422632865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3713625874 ≠ iter k 33422632865 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3148: u = 1187 + 3148*4096 = 12895395, B = 7427747602, arrivals 163/109. -/
theorem cell11_arrivals :
    iter 163 7427747602 = 1 ∧ iter 109 66849728417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7427747602 ↔ P 66849728417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7427747602 = iter 162 66849728417 := by
  decide +kernel
/-- Cell 12 at j = 3148: u = 7331 + 3148*8192 = 25795747, B = 14858350354, arrivals 137/172. -/
theorem cell12_arrivals :
    iter 137 14858350354 = 1 ∧ iter 172 133725153185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14858350354 ↔ P 133725153185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14858350354 ≠ iter k 133725153185 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3148: u = 3235 + 3148*16384 = 51580067, B = 29710118674, arrivals 173/173. -/
theorem cell13_arrivals :
    iter 173 29710118674 = 1 ∧ iter 173 267391068065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29710118674 ↔ P 267391068065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 1512587. -/
theorem cell13_meet : iter 84 29710118674 = iter 84 267391068065 := by
  decide +kernel
/-- Cell 14 at j = 3148: u = 11427 + 3148*32768 = 103165091, B = 59423092498, arrivals 174/112. -/
theorem cell14_arrivals :
    iter 174 59423092498 = 1 ∧ iter 112 534807832481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59423092498 ↔ P 534807832481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 59423092498 = iter 173 534807832481 := by
  decide +kernel
/-- Cell 16 at j = 3148: u = 27811 + 3148*131072 = 412642467, B = 237682061074, arrivals 187/290. -/
theorem cell16_arrivals :
    iter 187 237682061074 = 1 ∧ iter 290 2139138549665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237682061074 ↔ P 2139138549665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 237682061074 ≠ iter k 2139138549665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3148: u = 224419 + 3148*262144 = 825453731, B = 475461349138, arrivals 177/253. -/
theorem cell17_arrivals :
    iter 177 475461349138 = 1 ∧ iter 253 4279152142241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475461349138 ↔ P 4279152142241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 252, value 2. -/
theorem cell17_meet : iter 252 475461349138 = iter 252 4279152142241 := by
  decide +kernel
/-- Cell 18 at j = 3148: u = 93347 + 3148*524288 = 1650551971, B = 950717935378, arrivals 178/105. -/
theorem cell18_arrivals :
    iter 178 950717935378 = 1 ∧ iter 105 8556461418401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950717935378 ↔ P 8556461418401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 950717935378 ≠ iter k 8556461418401 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3148: u = 409824419 + 3148*452984832 = 1426406075555, B = 821609899519762, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 821609899519762 = 1 ∧ iter 202 7394489095677857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821609899519762 ↔ P 7394489095677857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 7344524378. -/
theorem cell28_meet : iter 77 821609899519762 = iter 77 7394489095677857 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3148: [2, 3, 5, 10, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14510098 ≠ iter k 130590881 ∧
    iter k 29018386 ≠ iter k 261165473 ∧
    iter k 116049682 ≠ iter k 1044447137 ∧
    iter k 3713625874 ≠ iter k 33422632865 ∧
    iter k 14858350354 ≠ iter k 133725153185 ∧
    iter k 237682061074 ≠ iter k 2139138549665 ∧
    iter k 950717935378 ≠ iter k 8556461418401 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3148
