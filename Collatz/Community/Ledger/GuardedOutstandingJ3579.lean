set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3579.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3579, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3579 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3579.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3579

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










/-- Cell 0 at j = 3579: u = 0 + 3579*2 = 7158, B = 4123090, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 4123090 = 1 ∧ iter 111 37107809 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4123090 ↔ P 37107809 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 209204. -/
theorem cell0_meet : iter 36 4123090 = iter 36 37107809 := by
  decide +kernel
/-- Cell 1 at j = 3579: u = 1 + 3579*4 = 14317, B = 8246674, arrivals 150/215. -/
theorem cell1_arrivals :
    iter 150 8246674 = 1 ∧ iter 215 74220065 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8246674 ↔ P 74220065 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8246674 ≠ iter k 74220065 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3579: u = 7 + 3579*8 = 28639, B = 16496146, arrivals 151/216. -/
theorem cell2_arrivals :
    iter 151 16496146 = 1 ∧ iter 216 148465313 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16496146 ↔ P 148465313 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16496146 ≠ iter k 148465313 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3579: u = 11 + 3579*16 = 57275, B = 32990482, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 32990482 = 1 ∧ iter 114 296914337 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32990482 ↔ P 296914337 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 106049. -/
theorem cell3_meet : iter 59 32990482 = iter 59 296914337 := by
  decide +kernel
/-- Cell 4 at j = 3579: u = 19 + 3579*32 = 114547, B = 65979154, arrivals 237/161. -/
theorem cell4_arrivals :
    iter 237 65979154 = 1 ∧ iter 161 593812385 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65979154 ↔ P 593812385 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 236, value 2. -/
theorem cell4_meet : iter 236 65979154 = iter 236 593812385 := by
  decide +kernel
/-- Cell 5 at j = 3579: u = 3 + 3579*64 = 229059, B = 131938066, arrivals 146/154. -/
theorem cell5_arrivals :
    iter 146 131938066 = 1 ∧ iter 154 1187442593 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131938066 ↔ P 1187442593 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 131938066 = iter 153 1187442593 := by
  decide +kernel
/-- Cell 6 at j = 3579: u = 99 + 3579*128 = 458211, B = 263929618, arrivals 136/117. -/
theorem cell6_arrivals :
    iter 136 263929618 = 1 ∧ iter 117 2375366561 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263929618 ↔ P 2375366561 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 263929618 ≠ iter k 2375366561 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3579: u = 35 + 3579*256 = 916259, B = 527765266, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 527765266 = 1 ∧ iter 118 4749887393 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527765266 ↔ P 4749887393 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 401224286. -/
theorem cell7_meet : iter 21 527765266 = iter 21 4749887393 := by
  decide +kernel
/-- Cell 8 at j = 3579: u = 419 + 3579*512 = 1832867, B = 1055731474, arrivals 222/157. -/
theorem cell8_arrivals :
    iter 222 1055731474 = 1 ∧ iter 157 9501583265 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055731474 ↔ P 9501583265 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1055731474 ≠ iter k 9501583265 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3579: u = 675 + 3579*1024 = 3665571, B = 2111368978, arrivals 104/204. -/
theorem cell9_arrivals :
    iter 104 2111368978 = 1 ∧ iter 204 19002320801 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2111368978 ↔ P 19002320801 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 203, value 2. -/
theorem cell9_meet : iter 203 2111368978 = iter 203 19002320801 := by
  decide +kernel
/-- Cell 10 at j = 3579: u = 163 + 3579*2048 = 7329955, B = 4222054162, arrivals 121/151. -/
theorem cell10_arrivals :
    iter 121 4222054162 = 1 ∧ iter 151 37998487457 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4222054162 ↔ P 37998487457 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 4222054162 = iter 150 37998487457 := by
  decide +kernel
/-- Cell 11 at j = 3579: u = 1187 + 3579*4096 = 14660771, B = 8444604178, arrivals 263/122. -/
theorem cell11_arrivals :
    iter 263 8444604178 = 1 ∧ iter 122 76001437601 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8444604178 ↔ P 76001437601 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8444604178 ≠ iter k 76001437601 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3579: u = 7331 + 3579*8192 = 29326499, B = 16892063506, arrivals 123/150. -/
theorem cell12_arrivals :
    iter 123 16892063506 = 1 ∧ iter 150 152028571553 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16892063506 ↔ P 152028571553 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16892063506 ≠ iter k 152028571553 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3579: u = 3235 + 3579*16384 = 58641571, B = 33777544978, arrivals 124/235. -/
theorem cell13_arrivals :
    iter 124 33777544978 = 1 ∧ iter 235 303997904801 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33777544978 ↔ P 303997904801 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33777544978 ≠ iter k 303997904801 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3579: u = 11427 + 3579*32768 = 117288099, B = 67557945106, arrivals 163/182. -/
theorem cell14_arrivals :
    iter 163 67557945106 = 1 ∧ iter 182 608021505953 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67557945106 ↔ P 608021505953 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67557945106 ≠ iter k 608021505953 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3579: u = 27811 + 3579*131072 = 469134499, B = 270221471506, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 270221471506 = 1 ∧ iter 127 2431993243553 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270221471506 ↔ P 2431993243553 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 534976904. -/
theorem cell16_meet : iter 28 270221471506 = iter 28 2431993243553 := by
  decide +kernel
/-- Cell 17 at j = 3579: u = 224419 + 3579*262144 = 938437795, B = 540540170002, arrivals 212/212. -/
theorem cell17_arrivals :
    iter 212 540540170002 = 1 ∧ iter 212 4864861530017 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540540170002 ↔ P 4864861530017 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 72, value 17180408. -/
theorem cell17_meet : iter 72 540540170002 = iter 72 4864861530017 := by
  decide +kernel
/-- Cell 18 at j = 3579: u = 93347 + 3579*524288 = 1876520099, B = 1080875577106, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1080875577106 = 1 ∧ iter 175 9727880193953 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080875577106 ↔ P 9727880193953 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 58, value 85788902. -/
theorem cell18_meet : iter 58 1080875577106 = iter 58 9727880193953 := by
  decide +kernel
/-- Cell 28 at j = 3579: u = 409824419 + 3579*452984832 = 1621642538147, B = 934066101972754, arrivals 164/340. -/
theorem cell28_arrivals :
    iter 164 934066101972754 = 1 ∧ iter 340 8406594917754785 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934066101972754 ↔ P 8406594917754785 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 339, value 2. -/
theorem cell28_meet : iter 339 934066101972754 = iter 339 8406594917754785 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3579: [1, 2, 6, 8, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8246674 ≠ iter k 74220065 ∧
    iter k 16496146 ≠ iter k 148465313 ∧
    iter k 263929618 ≠ iter k 2375366561 ∧
    iter k 1055731474 ≠ iter k 9501583265 ∧
    iter k 8444604178 ≠ iter k 76001437601 ∧
    iter k 16892063506 ≠ iter k 152028571553 ∧
    iter k 33777544978 ≠ iter k 303997904801 ∧
    iter k 67557945106 ≠ iter k 608021505953 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3579
