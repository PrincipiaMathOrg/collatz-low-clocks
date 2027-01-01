set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3814.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3814, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3814 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3814.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3814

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










/-- Cell 0 at j = 3814: u = 0 + 3814*2 = 7628, B = 4393810, arrivals 157/111. -/
theorem cell0_arrivals :
    iter 157 4393810 = 1 ∧ iter 111 39544289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4393810 ↔ P 39544289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4393810 = iter 156 39544289 := by
  decide +kernel
/-- Cell 1 at j = 3814: u = 1 + 3814*4 = 15257, B = 8788114, arrivals 158/115. -/
theorem cell1_arrivals :
    iter 158 8788114 = 1 ∧ iter 115 79093025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8788114 ↔ P 79093025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8788114 ≠ iter k 79093025 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3814: u = 7 + 3814*8 = 30519, B = 17579026, arrivals 67/140. -/
theorem cell2_arrivals :
    iter 67 17579026 = 1 ∧ iter 140 158211233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17579026 ↔ P 158211233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17579026 ≠ iter k 158211233 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3814: u = 11 + 3814*16 = 61035, B = 35156242, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 35156242 = 1 ∧ iter 160 316406177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35156242 ↔ P 316406177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 3171212. -/
theorem cell3_meet : iter 32 35156242 = iter 32 316406177 := by
  decide +kernel
/-- Cell 4 at j = 3814: u = 19 + 3814*32 = 122067, B = 70310674, arrivals 104/150. -/
theorem cell4_arrivals :
    iter 104 70310674 = 1 ∧ iter 150 632796065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70310674 ↔ P 632796065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 70310674 = iter 149 632796065 := by
  decide +kernel
/-- Cell 5 at j = 3814: u = 3 + 3814*64 = 244099, B = 140601106, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 140601106 = 1 ∧ iter 143 1265409953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140601106 ↔ P 1265409953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 7917743. -/
theorem cell5_meet : iter 20 140601106 = iter 20 1265409953 := by
  decide +kernel
/-- Cell 6 at j = 3814: u = 99 + 3814*128 = 488291, B = 281255698, arrivals 106/190. -/
theorem cell6_arrivals :
    iter 106 281255698 = 1 ∧ iter 190 2531301281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281255698 ↔ P 2531301281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 281255698 = iter 189 2531301281 := by
  decide +kernel
/-- Cell 7 at j = 3814: u = 35 + 3814*256 = 976419, B = 562417426, arrivals 107/164. -/
theorem cell7_arrivals :
    iter 107 562417426 = 1 ∧ iter 164 5061756833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562417426 ↔ P 5061756833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 562417426 ≠ iter k 5061756833 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3814: u = 419 + 3814*512 = 1953187, B = 1125035794, arrivals 146/165. -/
theorem cell8_arrivals :
    iter 146 1125035794 = 1 ∧ iter 165 10125322145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125035794 ↔ P 10125322145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1125035794 ≠ iter k 10125322145 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3814: u = 675 + 3814*1024 = 3906211, B = 2249977618, arrivals 147/139. -/
theorem cell9_arrivals :
    iter 147 2249977618 = 1 ∧ iter 139 20249798561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2249977618 ↔ P 20249798561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 2249977618 = iter 146 20249798561 := by
  decide +kernel
/-- Cell 10 at j = 3814: u = 163 + 3814*2048 = 7811235, B = 4499271442, arrivals 121/148. -/
theorem cell10_arrivals :
    iter 121 4499271442 = 1 ∧ iter 148 40493442977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4499271442 ↔ P 40493442977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4499271442 ≠ iter k 40493442977 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3814: u = 1187 + 3814*4096 = 15623331, B = 8999038738, arrivals 138/279. -/
theorem cell11_arrivals :
    iter 138 8999038738 = 1 ∧ iter 279 80991348641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8999038738 ↔ P 80991348641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8999038738 ≠ iter k 80991348641 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3814: u = 7331 + 3814*8192 = 31251619, B = 18000932626, arrivals 196/215. -/
theorem cell12_arrivals :
    iter 196 18000932626 = 1 ∧ iter 215 162008393633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18000932626 ↔ P 162008393633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18000932626 ≠ iter k 162008393633 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3814: u = 3235 + 3814*16384 = 62491811, B = 35995283218, arrivals 113/227. -/
theorem cell13_arrivals :
    iter 113 35995283218 = 1 ∧ iter 227 323957548961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35995283218 ↔ P 323957548961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 35995283218 = iter 226 323957548961 := by
  decide +kernel
/-- Cell 14 at j = 3814: u = 11427 + 3814*32768 = 124988579, B = 71993421586, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 71993421586 = 1 ∧ iter 128 647940794273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71993421586 ↔ P 647940794273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 27089093. -/
theorem cell14_meet : iter 51 71993421586 = iter 51 647940794273 := by
  decide +kernel
/-- Cell 16 at j = 3814: u = 27811 + 3814*131072 = 499936419, B = 287963377426, arrivals 360/360. -/
theorem cell16_arrivals :
    iter 360 287963377426 = 1 ∧ iter 360 2591670396833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287963377426 ↔ P 2591670396833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 456596453. -/
theorem cell16_meet : iter 41 287963377426 = iter 41 2591670396833 := by
  decide +kernel
/-- Cell 17 at j = 3814: u = 224419 + 3814*262144 = 1000041635, B = 576023981842, arrivals 163/201. -/
theorem cell17_arrivals :
    iter 163 576023981842 = 1 ∧ iter 201 5184215836577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576023981842 ↔ P 5184215836577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 576023981842 = iter 200 5184215836577 := by
  decide +kernel
/-- Cell 18 at j = 3814: u = 93347 + 3814*524288 = 1999727779, B = 1151843200786, arrivals 156/156. -/
theorem cell18_arrivals :
    iter 156 1151843200786 = 1 ∧ iter 156 10366588807073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1151843200786 ↔ P 10366588807073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 14268512. -/
theorem cell18_meet : iter 48 1151843200786 = iter 48 10366588807073 := by
  decide +kernel
/-- Cell 28 at j = 3814: u = 409824419 + 3814*452984832 = 1728093973667, B = 995382128832274, arrivals 161/237. -/
theorem cell28_arrivals :
    iter 161 995382128832274 = 1 ∧ iter 237 8958439159490465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995382128832274 ↔ P 8958439159490465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 995382128832274 = iter 236 8958439159490465 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3814: [1, 2, 7, 8, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8788114 ≠ iter k 79093025 ∧
    iter k 17579026 ≠ iter k 158211233 ∧
    iter k 562417426 ≠ iter k 5061756833 ∧
    iter k 1125035794 ≠ iter k 10125322145 ∧
    iter k 4499271442 ≠ iter k 40493442977 ∧
    iter k 8999038738 ≠ iter k 80991348641 ∧
    iter k 18000932626 ≠ iter k 162008393633 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3814
