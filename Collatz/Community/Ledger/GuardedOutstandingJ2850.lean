set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2850.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2850, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2850 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2850.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2850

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










/-- Cell 0 at j = 2850: u = 0 + 2850*2 = 5700, B = 3283282, arrivals 136/144. -/
theorem cell0_arrivals :
    iter 136 3283282 = 1 ∧ iter 144 29549537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3283282 ↔ P 29549537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 143, value 2. -/
theorem cell0_meet : iter 143 3283282 = iter 143 29549537 := by
  decide +kernel
/-- Cell 1 at j = 2850: u = 1 + 2850*4 = 11401, B = 6567058, arrivals 156/156. -/
theorem cell1_arrivals :
    iter 156 6567058 = 1 ∧ iter 156 59103521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6567058 ↔ P 59103521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 210863. -/
theorem cell1_meet : iter 43 6567058 = iter 43 59103521 := by
  decide +kernel
/-- Cell 2 at j = 2850: u = 7 + 2850*8 = 22807, B = 13136914, arrivals 111/203. -/
theorem cell2_arrivals :
    iter 111 13136914 = 1 ∧ iter 203 118232225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13136914 ↔ P 118232225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 202, value 2. -/
theorem cell2_meet : iter 202 13136914 = iter 202 118232225 := by
  decide +kernel
/-- Cell 3 at j = 2850: u = 11 + 2850*16 = 45611, B = 26272018, arrivals 139/139. -/
theorem cell3_arrivals :
    iter 139 26272018 = 1 ∧ iter 139 236448161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26272018 ↔ P 236448161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 3159767. -/
theorem cell3_meet : iter 30 26272018 = iter 30 236448161 := by
  decide +kernel
/-- Cell 4 at j = 2850: u = 19 + 2850*32 = 91219, B = 52542226, arrivals 132/205. -/
theorem cell4_arrivals :
    iter 132 52542226 = 1 ∧ iter 205 472880033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52542226 ↔ P 472880033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52542226 ≠ iter k 472880033 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2850: u = 3 + 2850*64 = 182403, B = 105064210, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 105064210 = 1 ∧ iter 149 945577889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105064210 ↔ P 945577889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 8874803. -/
theorem cell5_meet : iter 21 105064210 = iter 21 945577889 := by
  decide +kernel
/-- Cell 6 at j = 2850: u = 99 + 2850*128 = 364899, B = 210181906, arrivals 118/207. -/
theorem cell6_arrivals :
    iter 118 210181906 = 1 ∧ iter 207 1891637153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210181906 ↔ P 1891637153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 210181906 ≠ iter k 1891637153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2850: u = 35 + 2850*256 = 729635, B = 420269842, arrivals 151/189. -/
theorem cell7_arrivals :
    iter 151 420269842 = 1 ∧ iter 189 3782428577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420269842 ↔ P 3782428577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 188, value 2. -/
theorem cell7_meet : iter 188 420269842 = iter 188 3782428577 := by
  decide +kernel
/-- Cell 8 at j = 2850: u = 419 + 2850*512 = 1459619, B = 840740626, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 840740626 = 1 ∧ iter 155 7566665633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840740626 ↔ P 7566665633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 3159902. -/
theorem cell8_meet : iter 35 840740626 = iter 35 7566665633 := by
  decide +kernel
/-- Cell 9 at j = 2850: u = 675 + 2850*1024 = 2919075, B = 1681387282, arrivals 137/121. -/
theorem cell9_arrivals :
    iter 137 1681387282 = 1 ∧ iter 121 15132485537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1681387282 ↔ P 15132485537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 1681387282 = iter 136 15132485537 := by
  decide +kernel
/-- Cell 10 at j = 2850: u = 163 + 2850*2048 = 5836963, B = 3362090770, arrivals 165/154. -/
theorem cell10_arrivals :
    iter 165 3362090770 = 1 ∧ iter 154 30258816929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3362090770 ↔ P 30258816929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3362090770 ≠ iter k 30258816929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2850: u = 1187 + 2850*4096 = 11674787, B = 6724677394, arrivals 166/123. -/
theorem cell11_arrivals :
    iter 166 6724677394 = 1 ∧ iter 123 60522096545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6724677394 ↔ P 60522096545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6724677394 ≠ iter k 60522096545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2850: u = 7331 + 2850*8192 = 23354531, B = 13452209938, arrivals 140/194. -/
theorem cell12_arrivals :
    iter 140 13452209938 = 1 ∧ iter 194 121069889441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13452209938 ↔ P 121069889441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13452209938 = iter 193 121069889441 := by
  decide +kernel
/-- Cell 13 at j = 2850: u = 3235 + 2850*16384 = 46697635, B = 26897837842, arrivals 141/149. -/
theorem cell13_arrivals :
    iter 141 26897837842 = 1 ∧ iter 149 242080540577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26897837842 ↔ P 242080540577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 26897837842 = iter 148 242080540577 := by
  decide +kernel
/-- Cell 14 at j = 2850: u = 11427 + 2850*32768 = 93400227, B = 53798530834, arrivals 126/126. -/
theorem cell14_arrivals :
    iter 126 53798530834 = 1 ∧ iter 126 484186777505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53798530834 ↔ P 484186777505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 25275044. -/
theorem cell14_meet : iter 38 53798530834 = iter 38 484186777505 := by
  decide +kernel
/-- Cell 16 at j = 2850: u = 27811 + 2850*131072 = 373583011, B = 215183814418, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 215183814418 = 1 ∧ iter 160 1936654329761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215183814418 ↔ P 1936654329761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 718900130. -/
theorem cell16_meet : iter 32 215183814418 = iter 32 1936654329761 := by
  decide +kernel
/-- Cell 17 at j = 2850: u = 224419 + 2850*262144 = 747334819, B = 430464855826, arrivals 153/199. -/
theorem cell17_arrivals :
    iter 153 430464855826 = 1 ∧ iter 199 3874183702433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430464855826 ↔ P 3874183702433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 430464855826 = iter 198 3874183702433 := by
  decide +kernel
/-- Cell 18 at j = 2850: u = 93347 + 2850*524288 = 1494314147, B = 860724948754, arrivals 165/146. -/
theorem cell18_arrivals :
    iter 165 860724948754 = 1 ∧ iter 146 7746524538785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860724948754 ↔ P 7746524538785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 860724948754 ≠ iter k 7746524538785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2850: u = 409824419 + 2850*452984832 = 1291416595619, B = 743855959076626, arrivals 224/186. -/
theorem cell28_arrivals :
    iter 224 743855959076626 = 1 ∧ iter 186 6694703631689633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743855959076626 ↔ P 6694703631689633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 743855959076626 = iter 223 6694703631689633 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2850: [4, 6, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 52542226 ≠ iter k 472880033 ∧
    iter k 210181906 ≠ iter k 1891637153 ∧
    iter k 3362090770 ≠ iter k 30258816929 ∧
    iter k 6724677394 ≠ iter k 60522096545 ∧
    iter k 860724948754 ≠ iter k 7746524538785 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2850
