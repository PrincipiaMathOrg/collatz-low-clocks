set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2351.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2351, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2351 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2351.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2351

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










/-- Cell 0 at j = 2351: u = 0 + 2351*2 = 4702, B = 2708434, arrivals 61/66. -/
theorem cell0_arrivals :
    iter 61 2708434 = 1 ∧ iter 66 24375905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2708434 ↔ P 24375905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2708434 ≠ iter k 24375905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2351: u = 1 + 2351*4 = 9405, B = 5417362, arrivals 48/162. -/
theorem cell1_arrivals :
    iter 48 5417362 = 1 ∧ iter 162 48756257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5417362 ↔ P 48756257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 5417362 = iter 161 48756257 := by
  decide +kernel
/-- Cell 2 at j = 2351: u = 7 + 2351*8 = 18815, B = 10837522, arrivals 152/160. -/
theorem cell2_arrivals :
    iter 152 10837522 = 1 ∧ iter 160 97537697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10837522 ↔ P 97537697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 10837522 = iter 159 97537697 := by
  decide +kernel
/-- Cell 3 at j = 2351: u = 11 + 2351*16 = 37627, B = 21673234, arrivals 134/96. -/
theorem cell3_arrivals :
    iter 134 21673234 = 1 ∧ iter 96 195059105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21673234 ↔ P 195059105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 21673234 = iter 133 195059105 := by
  decide +kernel
/-- Cell 4 at j = 2351: u = 19 + 2351*32 = 75251, B = 43344658, arrivals 154/192. -/
theorem cell4_arrivals :
    iter 154 43344658 = 1 ∧ iter 192 390101921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43344658 ↔ P 390101921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 191, value 2. -/
theorem cell4_meet : iter 191 43344658 = iter 191 390101921 := by
  decide +kernel
/-- Cell 5 at j = 2351: u = 3 + 2351*64 = 150467, B = 86669074, arrivals 163/163. -/
theorem cell5_arrivals :
    iter 163 86669074 = 1 ∧ iter 163 780021665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86669074 ↔ P 780021665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 7817843. -/
theorem cell5_meet : iter 32 86669074 = iter 32 780021665 := by
  decide +kernel
/-- Cell 6 at j = 2351: u = 99 + 2351*128 = 301027, B = 173391634, arrivals 194/99. -/
theorem cell6_arrivals :
    iter 194 173391634 = 1 ∧ iter 99 1560524705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173391634 ↔ P 1560524705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 173391634 ≠ iter k 1560524705 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2351: u = 35 + 2351*256 = 601891, B = 346689298, arrivals 195/195. -/
theorem cell7_arrivals :
    iter 195 346689298 = 1 ∧ iter 195 3120203681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346689298 ↔ P 3120203681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 78093173. -/
theorem cell7_meet : iter 18 346689298 = iter 18 3120203681 := by
  decide +kernel
/-- Cell 8 at j = 2351: u = 419 + 2351*512 = 1204131, B = 693579538, arrivals 158/139. -/
theorem cell8_arrivals :
    iter 158 693579538 = 1 ∧ iter 139 6242215841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693579538 ↔ P 6242215841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 693579538 ≠ iter k 6242215841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2351: u = 675 + 2351*1024 = 2408099, B = 1387065106, arrivals 140/159. -/
theorem cell9_arrivals :
    iter 140 1387065106 = 1 ∧ iter 159 12483585953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1387065106 ↔ P 12483585953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1387065106 ≠ iter k 12483585953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2351: u = 163 + 2351*2048 = 4815011, B = 2773446418, arrivals 76/133. -/
theorem cell10_arrivals :
    iter 76 2773446418 = 1 ∧ iter 133 24961017761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2773446418 ↔ P 24961017761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2773446418 ≠ iter k 24961017761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2351: u = 1187 + 2351*4096 = 9630883, B = 5547388690, arrivals 172/199. -/
theorem cell11_arrivals :
    iter 172 5547388690 = 1 ∧ iter 199 49926498209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5547388690 ↔ P 49926498209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5547388690 ≠ iter k 49926498209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2351: u = 7331 + 2351*8192 = 19266723, B = 11097632530, arrivals 162/189. -/
theorem cell12_arrivals :
    iter 162 11097632530 = 1 ∧ iter 189 99878692769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11097632530 ↔ P 99878692769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11097632530 ≠ iter k 99878692769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2351: u = 3235 + 2351*16384 = 38522019, B = 22188683026, arrivals 190/201. -/
theorem cell13_arrivals :
    iter 190 22188683026 = 1 ∧ iter 201 199698147233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22188683026 ↔ P 199698147233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22188683026 ≠ iter k 199698147233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2351: u = 11427 + 2351*32768 = 77048995, B = 44380221202, arrivals 248/164. -/
theorem cell14_arrivals :
    iter 248 44380221202 = 1 ∧ iter 164 399421990817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44380221202 ↔ P 399421990817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 247, value 2. -/
theorem cell14_meet : iter 247 44380221202 = iter 247 399421990817 := by
  decide +kernel
/-- Cell 16 at j = 2351: u = 27811 + 2351*131072 = 308178083, B = 177510575890, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 177510575890 = 1 ∧ iter 185 1597595183009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177510575890 ↔ P 1597595183009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 440282. -/
theorem cell16_meet : iter 63 177510575890 = iter 63 1597595183009 := by
  decide +kernel
/-- Cell 17 at j = 2351: u = 224419 + 2351*262144 = 616524963, B = 355118378770, arrivals 178/251. -/
theorem cell17_arrivals :
    iter 178 355118378770 = 1 ∧ iter 251 3196065408929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355118378770 ↔ P 3196065408929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 355118378770 ≠ iter k 3196065408929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2351: u = 93347 + 2351*524288 = 1232694435, B = 710031994642, arrivals 187/206. -/
theorem cell18_arrivals :
    iter 187 710031994642 = 1 ∧ iter 206 6390287951777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710031994642 ↔ P 6390287951777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 710031994642 ≠ iter k 6390287951777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2351: u = 409824419 + 2351*452984832 = 1065377164451, B = 613657246723858, arrivals 257/257. -/
theorem cell28_arrivals :
    iter 257 613657246723858 = 1 ∧ iter 257 5522915220514721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613657246723858 ↔ P 5522915220514721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 6088232990. -/
theorem cell28_meet : iter 61 613657246723858 = iter 61 5522915220514721 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2351: [0, 6, 8, 9, 10, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2708434 ≠ iter k 24375905 ∧
    iter k 173391634 ≠ iter k 1560524705 ∧
    iter k 693579538 ≠ iter k 6242215841 ∧
    iter k 1387065106 ≠ iter k 12483585953 ∧
    iter k 2773446418 ≠ iter k 24961017761 ∧
    iter k 5547388690 ≠ iter k 49926498209 ∧
    iter k 11097632530 ≠ iter k 99878692769 ∧
    iter k 22188683026 ≠ iter k 199698147233 ∧
    iter k 355118378770 ≠ iter k 3196065408929 ∧
    iter k 710031994642 ≠ iter k 6390287951777 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2351
