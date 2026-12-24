set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1974.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1974, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1974 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1974.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1974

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










/-- Cell 0 at j = 1974: u = 0 + 1974*2 = 3948, B = 2274130, arrivals 118/80. -/
theorem cell0_arrivals :
    iter 118 2274130 = 1 ∧ iter 80 20467169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2274130 ↔ P 20467169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2274130 = iter 117 20467169 := by
  decide +kernel
/-- Cell 1 at j = 1974: u = 1 + 1974*4 = 7897, B = 4548754, arrivals 81/81. -/
theorem cell1_arrivals :
    iter 81 4548754 = 1 ∧ iter 81 40938785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4548754 ↔ P 40938785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 30, value 60788. -/
theorem cell1_meet : iter 30 4548754 = iter 30 40938785 := by
  decide +kernel
/-- Cell 2 at j = 1974: u = 7 + 1974*8 = 15799, B = 9100306, arrivals 58/139. -/
theorem cell2_arrivals :
    iter 58 9100306 = 1 ∧ iter 139 81902753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9100306 ↔ P 81902753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9100306 ≠ iter k 81902753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1974: u = 11 + 1974*16 = 31595, B = 18198802, arrivals 140/94. -/
theorem cell3_arrivals :
    iter 140 18198802 = 1 ∧ iter 94 163789217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18198802 ↔ P 163789217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 139, value 2. -/
theorem cell3_meet : iter 139 18198802 = iter 139 163789217 := by
  decide +kernel
/-- Cell 4 at j = 1974: u = 19 + 1974*32 = 63187, B = 36395794, arrivals 84/160. -/
theorem cell4_arrivals :
    iter 84 36395794 = 1 ∧ iter 160 327562145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36395794 ↔ P 327562145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 36395794 = iter 159 327562145 := by
  decide +kernel
/-- Cell 5 at j = 1974: u = 3 + 1974*64 = 126339, B = 72771346, arrivals 85/188. -/
theorem cell5_arrivals :
    iter 85 72771346 = 1 ∧ iter 188 654942113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72771346 ↔ P 654942113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72771346 ≠ iter k 654942113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1974: u = 99 + 1974*128 = 252771, B = 145596178, arrivals 162/178. -/
theorem cell6_arrivals :
    iter 162 145596178 = 1 ∧ iter 178 1310365601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145596178 ↔ P 1310365601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 177, value 2. -/
theorem cell6_meet : iter 177 145596178 = iter 177 1310365601 := by
  decide +kernel
/-- Cell 7 at j = 1974: u = 35 + 1974*256 = 505379, B = 291098386, arrivals 190/144. -/
theorem cell7_arrivals :
    iter 190 291098386 = 1 ∧ iter 144 2619885473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291098386 ↔ P 2619885473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 189, value 2. -/
theorem cell7_meet : iter 189 291098386 = iter 189 2619885473 := by
  decide +kernel
/-- Cell 8 at j = 1974: u = 419 + 1974*512 = 1011107, B = 582397714, arrivals 145/172. -/
theorem cell8_arrivals :
    iter 145 582397714 = 1 ∧ iter 172 5241579425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582397714 ↔ P 5241579425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 582397714 ≠ iter k 5241579425 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1974: u = 675 + 1974*1024 = 2022051, B = 1164701458, arrivals 192/192. -/
theorem cell9_arrivals :
    iter 192 1164701458 = 1 ∧ iter 192 10482313121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164701458 ↔ P 10482313121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 107, value 1253. -/
theorem cell9_meet : iter 107 1164701458 = iter 107 10482313121 := by
  decide +kernel
/-- Cell 10 at j = 1974: u = 163 + 1974*2048 = 4042915, B = 2328719122, arrivals 128/150. -/
theorem cell10_arrivals :
    iter 128 2328719122 = 1 ∧ iter 150 20958472097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2328719122 ↔ P 20958472097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 149, value 2. -/
theorem cell10_meet : iter 149 2328719122 = iter 149 20958472097 := by
  decide +kernel
/-- Cell 11 at j = 1974: u = 1187 + 1974*4096 = 8086691, B = 4657934098, arrivals 194/148. -/
theorem cell11_arrivals :
    iter 194 4657934098 = 1 ∧ iter 148 41921406881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4657934098 ↔ P 41921406881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 193, value 2. -/
theorem cell11_meet : iter 193 4657934098 = iter 193 41921406881 := by
  decide +kernel
/-- Cell 12 at j = 1974: u = 7331 + 1974*8192 = 16178339, B = 9318723346, arrivals 100/149. -/
theorem cell12_arrivals :
    iter 100 9318723346 = 1 ∧ iter 149 83868510113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9318723346 ↔ P 83868510113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9318723346 ≠ iter k 83868510113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1974: u = 3235 + 1974*16384 = 32345251, B = 18630864658, arrivals 196/169. -/
theorem cell13_arrivals :
    iter 196 18630864658 = 1 ∧ iter 169 167677781921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18630864658 ↔ P 167677781921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18630864658 ≠ iter k 167677781921 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1974: u = 11427 + 1974*32768 = 64695459, B = 37264584466, arrivals 159/197. -/
theorem cell14_arrivals :
    iter 159 37264584466 = 1 ∧ iter 197 335381260193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37264584466 ↔ P 335381260193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 37264584466 = iter 196 335381260193 := by
  decide +kernel
/-- Cell 16 at j = 1974: u = 27811 + 1974*131072 = 258763939, B = 149048028946, arrivals 199/153. -/
theorem cell16_arrivals :
    iter 199 149048028946 = 1 ∧ iter 153 1341432260513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149048028946 ↔ P 1341432260513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 198, value 2. -/
theorem cell16_meet : iter 198 149048028946 = iter 198 1341432260513 := by
  decide +kernel
/-- Cell 17 at j = 1974: u = 224419 + 1974*262144 = 517696675, B = 298193284882, arrivals 162/189. -/
theorem cell17_arrivals :
    iter 162 298193284882 = 1 ∧ iter 189 2683739563937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298193284882 ↔ P 2683739563937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 298193284882 ≠ iter k 2683739563937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1974: u = 93347 + 1974*524288 = 1035037859, B = 596181806866, arrivals 228/228. -/
theorem cell18_arrivals :
    iter 228 596181806866 = 1 ∧ iter 228 5365636261793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596181806866 ↔ P 5365636261793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 65, value 29943956. -/
theorem cell18_meet : iter 65 596181806866 = iter 65 5365636261793 := by
  decide +kernel
/-- Cell 28 at j = 1974: u = 409824419 + 1974*452984832 = 894601882787, B = 515290684485394, arrivals 279/195. -/
theorem cell28_arrivals :
    iter 279 515290684485394 = 1 ∧ iter 195 4637616160368545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515290684485394 ↔ P 4637616160368545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 278, value 2. -/
theorem cell28_meet : iter 278 515290684485394 = iter 278 4637616160368545 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1974: [2, 5, 8, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9100306 ≠ iter k 81902753 ∧
    iter k 72771346 ≠ iter k 654942113 ∧
    iter k 582397714 ≠ iter k 5241579425 ∧
    iter k 9318723346 ≠ iter k 83868510113 ∧
    iter k 18630864658 ≠ iter k 167677781921 ∧
    iter k 298193284882 ≠ iter k 2683739563937 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1974
