set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1103.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1103, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1103 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1103.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1103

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










/-- Cell 0 at j = 1103: u = 0 + 1103*2 = 2206, B = 1270738, arrivals 122/57. -/
theorem cell0_arrivals :
    iter 122 1270738 = 1 ∧ iter 57 11436641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1270738 ↔ P 11436641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1270738 ≠ iter k 11436641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1103: u = 1 + 1103*4 = 4413, B = 2541970, arrivals 88/104. -/
theorem cell1_arrivals :
    iter 88 2541970 = 1 ∧ iter 104 22877729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2541970 ↔ P 22877729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 2541970 = iter 103 22877729 := by
  decide +kernel
/-- Cell 2 at j = 1103: u = 7 + 1103*8 = 8831, B = 5086738, arrivals 143/89. -/
theorem cell2_arrivals :
    iter 143 5086738 = 1 ∧ iter 89 45780641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5086738 ↔ P 45780641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 5086738 = iter 142 45780641 := by
  decide +kernel
/-- Cell 3 at j = 1103: u = 11 + 1103*16 = 17659, B = 10171666, arrivals 106/90. -/
theorem cell3_arrivals :
    iter 106 10171666 = 1 ∧ iter 90 91544993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10171666 ↔ P 91544993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 10171666 = iter 105 91544993 := by
  decide +kernel
/-- Cell 4 at j = 1103: u = 19 + 1103*32 = 35315, B = 20341522, arrivals 88/164. -/
theorem cell4_arrivals :
    iter 88 20341522 = 1 ∧ iter 164 183073697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20341522 ↔ P 183073697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 20341522 = iter 163 183073697 := by
  decide +kernel
/-- Cell 5 at j = 1103: u = 3 + 1103*64 = 70595, B = 40662802, arrivals 100/108. -/
theorem cell5_arrivals :
    iter 100 40662802 = 1 ∧ iter 108 365965217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40662802 ↔ P 365965217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 40662802 = iter 107 365965217 := by
  decide +kernel
/-- Cell 6 at j = 1103: u = 99 + 1103*128 = 141283, B = 81379090, arrivals 150/93. -/
theorem cell6_arrivals :
    iter 150 81379090 = 1 ∧ iter 93 732411809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81379090 ↔ P 732411809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 81379090 ≠ iter k 732411809 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1103: u = 35 + 1103*256 = 282403, B = 162664210, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 162664210 = 1 ∧ iter 148 1463977889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162664210 ↔ P 1463977889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 36640775. -/
theorem cell7_meet : iter 18 162664210 = iter 18 1463977889 := by
  decide +kernel
/-- Cell 8 at j = 1103: u = 419 + 1103*512 = 565155, B = 325529362, arrivals 206/160. -/
theorem cell8_arrivals :
    iter 206 325529362 = 1 ∧ iter 160 2929764257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325529362 ↔ P 2929764257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 205, value 2. -/
theorem cell8_meet : iter 205 325529362 = iter 205 2929764257 := by
  decide +kernel
/-- Cell 9 at j = 1103: u = 675 + 1103*1024 = 1130147, B = 650964754, arrivals 207/207. -/
theorem cell9_arrivals :
    iter 207 650964754 = 1 ∧ iter 207 5858682785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650964754 ↔ P 5858682785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 13048715. -/
theorem cell9_meet : iter 31 650964754 = iter 31 5858682785 := by
  decide +kernel
/-- Cell 10 at j = 1103: u = 163 + 1103*2048 = 2259107, B = 1301245714, arrivals 132/170. -/
theorem cell10_arrivals :
    iter 132 1301245714 = 1 ∧ iter 170 11711211425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1301245714 ↔ P 11711211425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 1301245714 = iter 169 11711211425 := by
  decide +kernel
/-- Cell 11 at j = 1103: u = 1187 + 1103*4096 = 4519075, B = 2602987282, arrivals 255/255. -/
theorem cell11_arrivals :
    iter 255 2602987282 = 1 ∧ iter 255 23426885537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2602987282 ↔ P 23426885537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 2938295. -/
theorem cell11_meet : iter 51 2602987282 = iter 51 23426885537 := by
  decide +kernel
/-- Cell 12 at j = 1103: u = 7331 + 1103*8192 = 9043107, B = 5208829714, arrivals 191/275. -/
theorem cell12_arrivals :
    iter 191 5208829714 = 1 ∧ iter 275 46879467425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5208829714 ↔ P 46879467425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 274, value 2. -/
theorem cell12_meet : iter 274 5208829714 = iter 274 46879467425 := by
  decide +kernel
/-- Cell 13 at j = 1103: u = 3235 + 1103*16384 = 18074787, B = 10411077394, arrivals 116/116. -/
theorem cell13_arrivals :
    iter 116 10411077394 = 1 ∧ iter 116 93699696545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10411077394 ↔ P 93699696545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 13088. -/
theorem cell13_meet : iter 83 10411077394 = iter 83 93699696545 := by
  decide +kernel
/-- Cell 14 at j = 1103: u = 11427 + 1103*32768 = 36154531, B = 20825009938, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 20825009938 = 1 ∧ iter 185 187425089441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20825009938 ↔ P 187425089441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 6611510. -/
theorem cell14_meet : iter 56 20825009938 = iter 56 187425089441 := by
  decide +kernel
/-- Cell 16 at j = 1103: u = 27811 + 1103*131072 = 144600227, B = 83289730834, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 83289730834 = 1 ∧ iter 157 749607577505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83289730834 ↔ P 749607577505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 135, value 533. -/
theorem cell16_meet : iter 135 83289730834 = iter 135 749607577505 := by
  decide +kernel
/-- Cell 17 at j = 1103: u = 224419 + 1103*262144 = 289369251, B = 166676688658, arrivals 139/234. -/
theorem cell17_arrivals :
    iter 139 166676688658 = 1 ∧ iter 234 1500090197921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166676688658 ↔ P 1500090197921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 166676688658 ≠ iter k 1500090197921 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1103: u = 93347 + 1103*524288 = 578383011, B = 333148614418, arrivals 159/243. -/
theorem cell18_arrivals :
    iter 159 333148614418 = 1 ∧ iter 243 2998337529761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333148614418 ↔ P 2998337529761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 242, value 2. -/
theorem cell18_meet : iter 242 333148614418 = iter 242 2998337529761 := by
  decide +kernel
/-- Cell 28 at j = 1103: u = 409824419 + 1103*452984832 = 500052094115, B = 288030006210322, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 288030006210322 = 1 ∧ iter 240 2592270055892897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288030006210322 ↔ P 2592270055892897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 127, value 215291. -/
theorem cell28_meet : iter 127 288030006210322 = iter 127 2592270055892897 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1103: [0, 6, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1270738 ≠ iter k 11436641 ∧
    iter k 81379090 ≠ iter k 732411809 ∧
    iter k 166676688658 ≠ iter k 1500090197921 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1103
