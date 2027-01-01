set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3904.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3904, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3904 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3904.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3904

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










/-- Cell 0 at j = 3904: u = 0 + 3904*2 = 7808, B = 4497490, arrivals 165/165. -/
theorem cell0_arrivals :
    iter 165 4497490 = 1 ∧ iter 165 40477409 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4497490 ↔ P 40477409 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 35, value 456401. -/
theorem cell0_meet : iter 35 4497490 = iter 35 40477409 := by
  decide +kernel
/-- Cell 1 at j = 3904: u = 1 + 3904*4 = 15617, B = 8995474, arrivals 93/185. -/
theorem cell1_arrivals :
    iter 93 8995474 = 1 ∧ iter 185 80959265 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8995474 ↔ P 80959265 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 8995474 = iter 184 80959265 := by
  decide +kernel
/-- Cell 2 at j = 3904: u = 7 + 3904*8 = 31239, B = 17993746, arrivals 121/167. -/
theorem cell2_arrivals :
    iter 121 17993746 = 1 ∧ iter 167 161943713 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17993746 ↔ P 161943713 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 17993746 = iter 166 161943713 := by
  decide +kernel
/-- Cell 3 at j = 3904: u = 11 + 3904*16 = 62475, B = 35985682, arrivals 168/187. -/
theorem cell3_arrivals :
    iter 168 35985682 = 1 ∧ iter 187 323871137 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35985682 ↔ P 323871137 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35985682 ≠ iter k 323871137 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3904: u = 19 + 3904*32 = 124947, B = 71969554, arrivals 80/188. -/
theorem cell4_arrivals :
    iter 80 71969554 = 1 ∧ iter 188 647725985 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71969554 ↔ P 647725985 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 187, value 2. -/
theorem cell4_meet : iter 187 71969554 = iter 187 647725985 := by
  decide +kernel
/-- Cell 5 at j = 3904: u = 3 + 3904*64 = 249859, B = 143918866, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 143918866 = 1 ∧ iter 151 1295269793 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143918866 ↔ P 1295269793 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 16209155. -/
theorem cell5_meet : iter 19 143918866 = iter 19 1295269793 := by
  decide +kernel
/-- Cell 6 at j = 3904: u = 99 + 3904*128 = 499811, B = 287891218, arrivals 114/190. -/
theorem cell6_arrivals :
    iter 114 287891218 = 1 ∧ iter 190 2591020961 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287891218 ↔ P 2591020961 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 287891218 = iter 189 2591020961 := by
  decide +kernel
/-- Cell 7 at j = 3904: u = 35 + 3904*256 = 999459, B = 575688466, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 575688466 = 1 ∧ iter 167 5181196193 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575688466 ↔ P 5181196193 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57633851. -/
theorem cell7_meet : iter 16 575688466 = iter 16 5181196193 := by
  decide +kernel
/-- Cell 8 at j = 3904: u = 419 + 3904*512 = 1999267, B = 1151577874, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1151577874 = 1 ∧ iter 192 10364200865 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1151577874 ↔ P 10364200865 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 86465864. -/
theorem cell8_meet : iter 18 1151577874 = iter 18 10364200865 := by
  decide +kernel
/-- Cell 9 at j = 3904: u = 675 + 3904*1024 = 3998371, B = 2303061778, arrivals 120/212. -/
theorem cell9_arrivals :
    iter 120 2303061778 = 1 ∧ iter 212 20727556001 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2303061778 ↔ P 20727556001 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2303061778 = iter 211 20727556001 := by
  decide +kernel
/-- Cell 10 at j = 3904: u = 163 + 3904*2048 = 7995555, B = 4605439762, arrivals 91/156. -/
theorem cell10_arrivals :
    iter 91 4605439762 = 1 ∧ iter 156 41448957857 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4605439762 ↔ P 41448957857 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4605439762 ≠ iter k 41448957857 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3904: u = 1187 + 3904*4096 = 15991971, B = 9211375378, arrivals 87/87. -/
theorem cell11_arrivals :
    iter 87 9211375378 = 1 ∧ iter 87 82902378401 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9211375378 ↔ P 82902378401 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 38036. -/
theorem cell11_meet : iter 48 9211375378 = iter 48 82902378401 := by
  decide +kernel
/-- Cell 12 at j = 3904: u = 7331 + 3904*8192 = 31988899, B = 18425605906, arrivals 139/139. -/
theorem cell12_arrivals :
    iter 139 18425605906 = 1 ∧ iter 139 165830453153 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18425605906 ↔ P 165830453153 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 66, value 154244. -/
theorem cell12_meet : iter 66 18425605906 = iter 66 165830453153 := by
  decide +kernel
/-- Cell 13 at j = 3904: u = 3235 + 3904*16384 = 63966371, B = 36844629778, arrivals 262/262. -/
theorem cell13_arrivals :
    iter 262 36844629778 = 1 ∧ iter 262 331601668001 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36844629778 ↔ P 331601668001 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 50646986. -/
theorem cell13_meet : iter 84 36844629778 = iter 84 331601668001 := by
  decide +kernel
/-- Cell 14 at j = 3904: u = 11427 + 3904*32768 = 127937699, B = 73692114706, arrivals 179/160. -/
theorem cell14_arrivals :
    iter 179 73692114706 = 1 ∧ iter 160 663229032353 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73692114706 ↔ P 663229032353 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73692114706 ≠ iter k 663229032353 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3904: u = 27811 + 3904*131072 = 511732899, B = 294758149906, arrivals 200/303. -/
theorem cell16_arrivals :
    iter 200 294758149906 = 1 ∧ iter 303 2652823349153 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294758149906 ↔ P 2652823349153 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 294758149906 ≠ iter k 2652823349153 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3904: u = 224419 + 3904*262144 = 1023634595, B = 589613526802, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 589613526802 = 1 ∧ iter 193 5306521741217 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589613526802 ↔ P 5306521741217 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 45, value 19476974. -/
theorem cell17_meet : iter 45 589613526802 = iter 45 5306521741217 := by
  decide +kernel
/-- Cell 18 at j = 3904: u = 93347 + 3904*524288 = 2046913699, B = 1179022290706, arrivals 183/178. -/
theorem cell18_arrivals :
    iter 183 1179022290706 = 1 ∧ iter 178 10611200616353 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179022290706 ↔ P 10611200616353 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1179022290706 ≠ iter k 10611200616353 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3904: u = 409824419 + 3904*452984832 = 1768862608547, B = 1018864862523154, arrivals 234/291. -/
theorem cell28_arrivals :
    iter 234 1018864862523154 = 1 ∧ iter 291 9169783762708385 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018864862523154 ↔ P 9169783762708385 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1018864862523154 ≠ iter k 9169783762708385 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3904: [3, 10, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35985682 ≠ iter k 323871137 ∧
    iter k 4605439762 ≠ iter k 41448957857 ∧
    iter k 73692114706 ≠ iter k 663229032353 ∧
    iter k 294758149906 ≠ iter k 2652823349153 ∧
    iter k 1179022290706 ≠ iter k 10611200616353 ∧
    iter k 1018864862523154 ≠ iter k 9169783762708385 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3904
