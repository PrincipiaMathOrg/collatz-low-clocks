set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3914.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3914, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3914 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3914.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3914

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










/-- Cell 0 at j = 3914: u = 0 + 3914*2 = 7828, B = 4509010, arrivals 81/192. -/
theorem cell0_arrivals :
    iter 81 4509010 = 1 ∧ iter 192 40581089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4509010 ↔ P 40581089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4509010 ≠ iter k 40581089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3914: u = 1 + 3914*4 = 15657, B = 9018514, arrivals 63/185. -/
theorem cell1_arrivals :
    iter 63 9018514 = 1 ∧ iter 185 81166625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9018514 ↔ P 81166625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 9018514 = iter 184 81166625 := by
  decide +kernel
/-- Cell 2 at j = 3914: u = 7 + 3914*8 = 31319, B = 18039826, arrivals 94/175. -/
theorem cell2_arrivals :
    iter 94 18039826 = 1 ∧ iter 175 162358433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18039826 ↔ P 162358433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18039826 ≠ iter k 162358433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3914: u = 11 + 3914*16 = 62635, B = 36077842, arrivals 79/187. -/
theorem cell3_arrivals :
    iter 79 36077842 = 1 ∧ iter 187 324700577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36077842 ↔ P 324700577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 36077842 = iter 186 324700577 := by
  decide +kernel
/-- Cell 4 at j = 3914: u = 19 + 3914*32 = 125267, B = 72153874, arrivals 80/66. -/
theorem cell4_arrivals :
    iter 80 72153874 = 1 ∧ iter 66 649384865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72153874 ↔ P 649384865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 79, value 2. -/
theorem cell4_meet : iter 79 72153874 = iter 79 649384865 := by
  decide +kernel
/-- Cell 5 at j = 3914: u = 3 + 3914*64 = 250499, B = 144287506, arrivals 170/170. -/
theorem cell5_arrivals :
    iter 170 144287506 = 1 ∧ iter 170 1298587553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144287506 ↔ P 1298587553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 3427877. -/
theorem cell5_meet : iter 26 144287506 = iter 26 1298587553 := by
  decide +kernel
/-- Cell 6 at j = 3914: u = 99 + 3914*128 = 501091, B = 288628498, arrivals 171/114. -/
theorem cell6_arrivals :
    iter 171 288628498 = 1 ∧ iter 114 2597656481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288628498 ↔ P 2597656481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 288628498 ≠ iter k 2597656481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3914: u = 35 + 3914*256 = 1002019, B = 577163026, arrivals 180/69. -/
theorem cell7_arrivals :
    iter 180 577163026 = 1 ∧ iter 69 5194467233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577163026 ↔ P 5194467233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 577163026 ≠ iter k 5194467233 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3914: u = 419 + 3914*512 = 2004387, B = 1154526994, arrivals 154/116. -/
theorem cell8_arrivals :
    iter 154 1154526994 = 1 ∧ iter 116 10390742945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154526994 ↔ P 10390742945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 153, value 2. -/
theorem cell8_meet : iter 153 1154526994 = iter 153 10390742945 := by
  decide +kernel
/-- Cell 9 at j = 3914: u = 675 + 3914*1024 = 4008611, B = 2308960018, arrivals 258/85. -/
theorem cell9_arrivals :
    iter 258 2308960018 = 1 ∧ iter 85 20780640161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2308960018 ↔ P 20780640161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2308960018 ≠ iter k 20780640161 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3914: u = 163 + 3914*2048 = 8016035, B = 4617236242, arrivals 91/175. -/
theorem cell10_arrivals :
    iter 91 4617236242 = 1 ∧ iter 175 41555126177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4617236242 ↔ P 41555126177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4617236242 = iter 174 41555126177 := by
  decide +kernel
/-- Cell 11 at j = 3914: u = 1187 + 3914*4096 = 16032931, B = 9234968338, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 9234968338 = 1 ∧ iter 195 83114715041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9234968338 ↔ P 83114715041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 83, value 104483. -/
theorem cell11_meet : iter 83 9234968338 = iter 83 83114715041 := by
  decide +kernel
/-- Cell 12 at j = 3914: u = 7331 + 3914*8192 = 32070819, B = 18472791826, arrivals 120/185. -/
theorem cell12_arrivals :
    iter 120 18472791826 = 1 ∧ iter 185 166255126433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18472791826 ↔ P 166255126433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18472791826 ≠ iter k 166255126433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3914: u = 3235 + 3914*16384 = 64130211, B = 36939001618, arrivals 151/89. -/
theorem cell13_arrivals :
    iter 151 36939001618 = 1 ∧ iter 89 332451014561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36939001618 ↔ P 332451014561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 36939001618 = iter 150 332451014561 := by
  decide +kernel
/-- Cell 14 at j = 3914: u = 11427 + 3914*32768 = 128265379, B = 73880858386, arrivals 206/190. -/
theorem cell14_arrivals :
    iter 206 73880858386 = 1 ∧ iter 190 664927725473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73880858386 ↔ P 664927725473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 73880858386 = iter 205 664927725473 := by
  decide +kernel
/-- Cell 16 at j = 3914: u = 27811 + 3914*131072 = 513043619, B = 295513124626, arrivals 246/200. -/
theorem cell16_arrivals :
    iter 246 295513124626 = 1 ∧ iter 200 2659618121633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295513124626 ↔ P 2659618121633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 245, value 2. -/
theorem cell16_meet : iter 245 295513124626 = iter 245 2659618121633 := by
  decide +kernel
/-- Cell 17 at j = 3914: u = 224419 + 3914*262144 = 1026256035, B = 591123476242, arrivals 125/190. -/
theorem cell17_arrivals :
    iter 125 591123476242 = 1 ∧ iter 190 5320111286177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591123476242 ↔ P 5320111286177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 591123476242 ≠ iter k 5320111286177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3914: u = 93347 + 3914*524288 = 2052156579, B = 1182042189586, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 1182042189586 = 1 ∧ iter 202 10638379706273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182042189586 ↔ P 10638379706273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 1266549392. -/
theorem cell18_meet : iter 59 1182042189586 = iter 59 10638379706273 := by
  decide +kernel
/-- Cell 28 at j = 3914: u = 409824419 + 3914*452984832 = 1773392456867, B = 1021474055155474, arrivals 272/215. -/
theorem cell28_arrivals :
    iter 272 1021474055155474 = 1 ∧ iter 215 9193266496399265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021474055155474 ↔ P 9193266496399265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1021474055155474 ≠ iter k 9193266496399265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3914: [0, 2, 6, 7, 9, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4509010 ≠ iter k 40581089 ∧
    iter k 18039826 ≠ iter k 162358433 ∧
    iter k 288628498 ≠ iter k 2597656481 ∧
    iter k 577163026 ≠ iter k 5194467233 ∧
    iter k 2308960018 ≠ iter k 20780640161 ∧
    iter k 18472791826 ≠ iter k 166255126433 ∧
    iter k 591123476242 ≠ iter k 5320111286177 ∧
    iter k 1021474055155474 ≠ iter k 9193266496399265 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3914
