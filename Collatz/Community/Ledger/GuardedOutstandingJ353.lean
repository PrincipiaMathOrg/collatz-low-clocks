set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 353.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 353, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 353 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 353.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ353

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










/-- Cell 0 at j = 353: u = 0 + 353*2 = 706, B = 406738, arrivals 144/141. -/
theorem cell0_arrivals :
    iter 144 406738 = 1 ∧ iter 141 3660641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406738 ↔ P 3660641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 406738 ≠ iter k 3660641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 353: u = 1 + 353*4 = 1413, B = 813970, arrivals 45/77. -/
theorem cell1_arrivals :
    iter 45 813970 = 1 ∧ iter 77 7325729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813970 ↔ P 7325729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 2. -/
theorem cell1_meet : iter 76 813970 = iter 76 7325729 := by
  decide +kernel
/-- Cell 2 at j = 353: u = 7 + 353*8 = 2831, B = 1630738, arrivals 70/135. -/
theorem cell2_arrivals :
    iter 70 1630738 = 1 ∧ iter 135 14676641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1630738 ↔ P 14676641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1630738 ≠ iter k 14676641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 353: u = 11 + 353*16 = 5659, B = 3259666, arrivals 144/144. -/
theorem cell3_arrivals :
    iter 144 3259666 = 1 ∧ iter 144 29336993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3259666 ↔ P 29336993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 58, value 62876. -/
theorem cell3_meet : iter 58 3259666 = iter 58 29336993 := by
  decide +kernel
/-- Cell 4 at j = 353: u = 19 + 353*32 = 11315, B = 6517522, arrivals 110/145. -/
theorem cell4_arrivals :
    iter 110 6517522 = 1 ∧ iter 145 58657697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6517522 ↔ P 58657697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6517522 ≠ iter k 58657697 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 353: u = 3 + 353*64 = 22595, B = 13014802, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 13014802 = 1 ∧ iter 111 117133217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13014802 ↔ P 117133217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 18344. -/
theorem cell5_meet : iter 38 13014802 = iter 38 117133217 := by
  decide +kernel
/-- Cell 6 at j = 353: u = 99 + 353*128 = 45283, B = 26083090, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 26083090 = 1 ∧ iter 158 234747809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26083090 ↔ P 234747809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 397487. -/
theorem cell6_meet : iter 52 26083090 = iter 52 234747809 := by
  decide +kernel
/-- Cell 7 at j = 353: u = 35 + 353*256 = 90403, B = 52072210, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 52072210 = 1 ∧ iter 140 468649889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52072210 ↔ P 468649889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 7819652. -/
theorem cell7_meet : iter 17 52072210 = iter 17 468649889 := by
  decide +kernel
/-- Cell 8 at j = 353: u = 419 + 353*512 = 181155, B = 104345362, arrivals 225/122. -/
theorem cell8_arrivals :
    iter 225 104345362 = 1 ∧ iter 122 939108257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104345362 ↔ P 939108257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 104345362 ≠ iter k 939108257 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 353: u = 675 + 353*1024 = 362147, B = 208596754, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 208596754 = 1 ∧ iter 172 1877370785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208596754 ↔ P 1877370785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 13215170. -/
theorem cell9_meet : iter 23 208596754 = iter 23 1877370785 := by
  decide +kernel
/-- Cell 10 at j = 353: u = 163 + 353*2048 = 723107, B = 416509714, arrivals 154/151. -/
theorem cell10_arrivals :
    iter 154 416509714 = 1 ∧ iter 151 3748587425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416509714 ↔ P 3748587425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 416509714 ≠ iter k 3748587425 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 353: u = 1187 + 353*4096 = 1447075, B = 833515282, arrivals 152/125. -/
theorem cell11_arrivals :
    iter 152 833515282 = 1 ∧ iter 125 7501637537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833515282 ↔ P 7501637537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 833515282 ≠ iter k 7501637537 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 353: u = 7331 + 353*8192 = 2899107, B = 1669885714, arrivals 80/237. -/
theorem cell12_arrivals :
    iter 80 1669885714 = 1 ∧ iter 237 15028971425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1669885714 ↔ P 15028971425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1669885714 ≠ iter k 15028971425 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 353: u = 3235 + 353*16384 = 5786787, B = 3333189394, arrivals 146/154. -/
theorem cell13_arrivals :
    iter 146 3333189394 = 1 ∧ iter 154 29998704545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3333189394 ↔ P 29998704545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 3333189394 = iter 153 29998704545 := by
  decide +kernel
/-- Cell 14 at j = 353: u = 11427 + 353*32768 = 11578531, B = 6669233938, arrivals 174/212. -/
theorem cell14_arrivals :
    iter 174 6669233938 = 1 ∧ iter 212 60023105441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6669233938 ↔ P 60023105441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 6669233938 = iter 211 60023105441 := by
  decide +kernel
/-- Cell 16 at j = 353: u = 27811 + 353*131072 = 46296227, B = 26666626834, arrivals 176/187. -/
theorem cell16_arrivals :
    iter 176 26666626834 = 1 ∧ iter 187 239999641505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26666626834 ↔ P 239999641505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 26666626834 ≠ iter k 239999641505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 353: u = 224419 + 353*262144 = 92761251, B = 53430480658, arrivals 150/142. -/
theorem cell17_arrivals :
    iter 150 53430480658 = 1 ∧ iter 142 480874325921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53430480658 ↔ P 480874325921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 2. -/
theorem cell17_meet : iter 149 53430480658 = iter 149 480874325921 := by
  decide +kernel
/-- Cell 18 at j = 353: u = 93347 + 353*524288 = 185167011, B = 106656198418, arrivals 162/189. -/
theorem cell18_arrivals :
    iter 162 106656198418 = 1 ∧ iter 189 959905785761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106656198418 ↔ P 959905785761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 106656198418 ≠ iter k 959905785761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 353: u = 409824419 + 353*452984832 = 160313470115, B = 92340558786322, arrivals 156/278. -/
theorem cell28_arrivals :
    iter 156 92340558786322 = 1 ∧ iter 278 831065029076897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92340558786322 ↔ P 831065029076897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 277, value 2. -/
theorem cell28_meet : iter 277 92340558786322 = iter 277 831065029076897 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 353: [0, 2, 4, 8, 10, 11, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 406738 ≠ iter k 3660641 ∧
    iter k 1630738 ≠ iter k 14676641 ∧
    iter k 6517522 ≠ iter k 58657697 ∧
    iter k 104345362 ≠ iter k 939108257 ∧
    iter k 416509714 ≠ iter k 3748587425 ∧
    iter k 833515282 ≠ iter k 7501637537 ∧
    iter k 1669885714 ≠ iter k 15028971425 ∧
    iter k 26666626834 ≠ iter k 239999641505 ∧
    iter k 106656198418 ≠ iter k 959905785761 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ353
