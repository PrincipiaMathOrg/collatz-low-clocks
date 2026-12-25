set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2600.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2600, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2600 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2600.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2600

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










/-- Cell 0 at j = 2600: u = 0 + 2600*2 = 5200, B = 2995282, arrivals 177/120. -/
theorem cell0_arrivals :
    iter 177 2995282 = 1 ∧ iter 120 26957537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2995282 ↔ P 26957537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2995282 ≠ iter k 26957537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2600: u = 1 + 2600*4 = 10401, B = 5991058, arrivals 148/78. -/
theorem cell1_arrivals :
    iter 148 5991058 = 1 ∧ iter 78 53919521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5991058 ↔ P 53919521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 5991058 = iter 147 53919521 := by
  decide +kernel
/-- Cell 2 at j = 2600: u = 7 + 2600*8 = 20807, B = 11984914, arrivals 103/163. -/
theorem cell2_arrivals :
    iter 103 11984914 = 1 ∧ iter 163 107864225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11984914 ↔ P 107864225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 11984914 = iter 162 107864225 := by
  decide +kernel
/-- Cell 3 at j = 2600: u = 11 + 2600*16 = 41611, B = 23968018, arrivals 142/142. -/
theorem cell3_arrivals :
    iter 142 23968018 = 1 ∧ iter 142 215712161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23968018 ↔ P 215712161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 2855. -/
theorem cell3_meet : iter 59 23968018 = iter 59 215712161 := by
  decide +kernel
/-- Cell 4 at j = 2600: u = 19 + 2600*32 = 83219, B = 47934226, arrivals 181/162. -/
theorem cell4_arrivals :
    iter 181 47934226 = 1 ∧ iter 162 431408033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47934226 ↔ P 431408033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47934226 ≠ iter k 431408033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2600: u = 3 + 2600*64 = 166403, B = 95848210, arrivals 125/182. -/
theorem cell5_arrivals :
    iter 125 95848210 = 1 ∧ iter 182 862633889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95848210 ↔ P 862633889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 95848210 ≠ iter k 862633889 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2600: u = 99 + 2600*128 = 332899, B = 191749906, arrivals 145/172. -/
theorem cell6_arrivals :
    iter 145 191749906 = 1 ∧ iter 172 1725749153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191749906 ↔ P 1725749153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 191749906 ≠ iter k 1725749153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2600: u = 35 + 2600*256 = 665635, B = 383405842, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 383405842 = 1 ∧ iter 154 3450652577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383405842 ↔ P 3450652577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38383877. -/
theorem cell7_meet : iter 16 383405842 = iter 16 3450652577 := by
  decide +kernel
/-- Cell 8 at j = 2600: u = 419 + 2600*512 = 1331619, B = 767012626, arrivals 85/85. -/
theorem cell8_arrivals :
    iter 85 767012626 = 1 ∧ iter 85 6903113633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 767012626 ↔ P 6903113633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 57590903. -/
theorem cell8_meet : iter 18 767012626 = iter 18 6903113633 := by
  decide +kernel
/-- Cell 9 at j = 2600: u = 675 + 2600*1024 = 2663075, B = 1533931282, arrivals 121/86. -/
theorem cell9_arrivals :
    iter 121 1533931282 = 1 ∧ iter 86 13805381537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1533931282 ↔ P 13805381537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1533931282 ≠ iter k 13805381537 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2600: u = 163 + 2600*2048 = 5324963, B = 3067178770, arrivals 130/287. -/
theorem cell10_arrivals :
    iter 130 3067178770 = 1 ∧ iter 287 27604608929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3067178770 ↔ P 27604608929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3067178770 ≠ iter k 27604608929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2600: u = 1187 + 2600*4096 = 10650787, B = 6134853394, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 6134853394 = 1 ∧ iter 161 55213680545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6134853394 ↔ P 55213680545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 1080830. -/
theorem cell11_meet : iter 41 6134853394 = iter 41 55213680545 := by
  decide +kernel
/-- Cell 12 at j = 2600: u = 7331 + 2600*8192 = 21306531, B = 12272561938, arrivals 151/173. -/
theorem cell12_arrivals :
    iter 151 12272561938 = 1 ∧ iter 173 110453057441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12272561938 ↔ P 110453057441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 12272561938 = iter 172 110453057441 := by
  decide +kernel
/-- Cell 13 at j = 2600: u = 3235 + 2600*16384 = 42601635, B = 24538541842, arrivals 106/160. -/
theorem cell13_arrivals :
    iter 106 24538541842 = 1 ∧ iter 160 220846876577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24538541842 ↔ P 220846876577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 24538541842 = iter 159 220846876577 := by
  decide +kernel
/-- Cell 14 at j = 2600: u = 11427 + 2600*32768 = 85208227, B = 49079938834, arrivals 91/123. -/
theorem cell14_arrivals :
    iter 91 49079938834 = 1 ∧ iter 123 441719449505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49079938834 ↔ P 441719449505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 2. -/
theorem cell14_meet : iter 122 49079938834 = iter 122 441719449505 := by
  decide +kernel
/-- Cell 16 at j = 2600: u = 27811 + 2600*131072 = 340815011, B = 196309446418, arrivals 193/166. -/
theorem cell16_arrivals :
    iter 193 196309446418 = 1 ∧ iter 166 1766785017761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196309446418 ↔ P 1766785017761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 196309446418 ≠ iter k 1766785017761 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2600: u = 224419 + 2600*262144 = 681798819, B = 392716119826, arrivals 167/167. -/
theorem cell17_arrivals :
    iter 167 392716119826 = 1 ∧ iter 167 3534445078433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392716119826 ↔ P 3534445078433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 468605. -/
theorem cell17_meet : iter 91 392716119826 = iter 91 3534445078433 := by
  decide +kernel
/-- Cell 18 at j = 2600: u = 93347 + 2600*524288 = 1363242147, B = 785227476754, arrivals 176/165. -/
theorem cell18_arrivals :
    iter 176 785227476754 = 1 ∧ iter 165 7067047290785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785227476754 ↔ P 7067047290785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 785227476754 ≠ iter k 7067047290785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2600: u = 409824419 + 2600*452984832 = 1178170387619, B = 678626143268626, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 678626143268626 = 1 ∧ iter 273 6107635289417633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678626143268626 ↔ P 6107635289417633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 318824789276. -/
theorem cell28_meet : iter 38 678626143268626 = iter 38 6107635289417633 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2600: [0, 4, 5, 6, 9, 10, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2995282 ≠ iter k 26957537 ∧
    iter k 47934226 ≠ iter k 431408033 ∧
    iter k 95848210 ≠ iter k 862633889 ∧
    iter k 191749906 ≠ iter k 1725749153 ∧
    iter k 1533931282 ≠ iter k 13805381537 ∧
    iter k 3067178770 ≠ iter k 27604608929 ∧
    iter k 196309446418 ≠ iter k 1766785017761 ∧
    iter k 785227476754 ≠ iter k 7067047290785 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2600
