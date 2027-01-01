set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3635.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3635, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3635 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3635.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3635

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










/-- Cell 0 at j = 3635: u = 0 + 3635*2 = 7270, B = 4187602, arrivals 73/57. -/
theorem cell0_arrivals :
    iter 73 4187602 = 1 ∧ iter 57 37688417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4187602 ↔ P 37688417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 72, value 2. -/
theorem cell0_meet : iter 72 4187602 = iter 72 37688417 := by
  decide +kernel
/-- Cell 1 at j = 3635: u = 1 + 3635*4 = 14541, B = 8375698, arrivals 93/169. -/
theorem cell1_arrivals :
    iter 93 8375698 = 1 ∧ iter 169 75381281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8375698 ↔ P 75381281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 168, value 2. -/
theorem cell1_meet : iter 168 8375698 = iter 168 75381281 := by
  decide +kernel
/-- Cell 2 at j = 3635: u = 7 + 3635*8 = 29087, B = 16754194, arrivals 97/94. -/
theorem cell2_arrivals :
    iter 97 16754194 = 1 ∧ iter 94 150787745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16754194 ↔ P 150787745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16754194 ≠ iter k 150787745 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3635: u = 11 + 3635*16 = 58171, B = 33506578, arrivals 171/152. -/
theorem cell3_arrivals :
    iter 171 33506578 = 1 ∧ iter 152 301559201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33506578 ↔ P 301559201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33506578 ≠ iter k 301559201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3635: u = 19 + 3635*32 = 116339, B = 67011346, arrivals 123/172. -/
theorem cell4_arrivals :
    iter 123 67011346 = 1 ∧ iter 172 603102113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67011346 ↔ P 603102113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67011346 ≠ iter k 603102113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3635: u = 3 + 3635*64 = 232643, B = 134002450, arrivals 200/219. -/
theorem cell5_arrivals :
    iter 200 134002450 = 1 ∧ iter 219 1206022049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134002450 ↔ P 1206022049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 134002450 ≠ iter k 1206022049 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3635: u = 99 + 3635*128 = 465379, B = 268058386, arrivals 98/79. -/
theorem cell6_arrivals :
    iter 98 268058386 = 1 ∧ iter 79 2412525473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268058386 ↔ P 2412525473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 268058386 ≠ iter k 2412525473 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3635: u = 35 + 3635*256 = 930595, B = 536022802, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 536022802 = 1 ∧ iter 175 4824205217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536022802 ↔ P 4824205217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 181111970. -/
theorem cell7_meet : iter 19 536022802 = iter 19 4824205217 := by
  decide +kernel
/-- Cell 8 at j = 3635: u = 419 + 3635*512 = 1861539, B = 1072246546, arrivals 100/203. -/
theorem cell8_arrivals :
    iter 100 1072246546 = 1 ∧ iter 203 9650218913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072246546 ↔ P 9650218913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1072246546 ≠ iter k 9650218913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3635: u = 675 + 3635*1024 = 3722915, B = 2144399122, arrivals 82/177. -/
theorem cell9_arrivals :
    iter 82 2144399122 = 1 ∧ iter 177 19299592097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2144399122 ↔ P 19299592097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2144399122 ≠ iter k 19299592097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3635: u = 163 + 3635*2048 = 7444643, B = 4288114450, arrivals 83/205. -/
theorem cell10_arrivals :
    iter 83 4288114450 = 1 ∧ iter 205 38593030049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4288114450 ↔ P 38593030049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4288114450 = iter 204 38593030049 := by
  decide +kernel
/-- Cell 11 at j = 3635: u = 1187 + 3635*4096 = 14890147, B = 8576724754, arrivals 179/187. -/
theorem cell11_arrivals :
    iter 179 8576724754 = 1 ∧ iter 187 77190522785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8576724754 ↔ P 77190522785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8576724754 = iter 186 77190522785 := by
  decide +kernel
/-- Cell 12 at j = 3635: u = 7331 + 3635*8192 = 29785251, B = 17156304658, arrivals 131/161. -/
theorem cell12_arrivals :
    iter 131 17156304658 = 1 ∧ iter 161 154406741921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17156304658 ↔ P 154406741921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 17156304658 = iter 160 154406741921 := by
  decide +kernel
/-- Cell 13 at j = 3635: u = 3235 + 3635*16384 = 59559075, B = 34306027282, arrivals 143/208. -/
theorem cell13_arrivals :
    iter 143 34306027282 = 1 ∧ iter 208 308754245537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34306027282 ↔ P 308754245537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34306027282 ≠ iter k 308754245537 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3635: u = 11427 + 3635*32768 = 119123107, B = 68614909714, arrivals 182/190. -/
theorem cell14_arrivals :
    iter 182 68614909714 = 1 ∧ iter 190 617534187425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68614909714 ↔ P 617534187425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 68614909714 = iter 189 617534187425 := by
  decide +kernel
/-- Cell 16 at j = 3635: u = 27811 + 3635*131072 = 476474531, B = 274449329938, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 274449329938 = 1 ∧ iter 184 2470043969441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274449329938 ↔ P 2470043969441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 435168497. -/
theorem cell16_meet : iter 41 274449329938 = iter 41 2470043969441 := by
  decide +kernel
/-- Cell 17 at j = 3635: u = 224419 + 3635*262144 = 953117859, B = 548995886866, arrivals 158/342. -/
theorem cell17_arrivals :
    iter 158 548995886866 = 1 ∧ iter 342 4940962981793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548995886866 ↔ P 4940962981793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 341, value 2. -/
theorem cell17_meet : iter 341 548995886866 = iter 341 4940962981793 := by
  decide +kernel
/-- Cell 18 at j = 3635: u = 93347 + 3635*524288 = 1905880227, B = 1097787010834, arrivals 91/194. -/
theorem cell18_arrivals :
    iter 91 1097787010834 = 1 ∧ iter 194 9880083097505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097787010834 ↔ P 9880083097505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1097787010834 ≠ iter k 9880083097505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3635: u = 409824419 + 3635*452984832 = 1647009688739, B = 948677580713746, arrivals 164/218. -/
theorem cell28_arrivals :
    iter 164 948677580713746 = 1 ∧ iter 218 8538098226423713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948677580713746 ↔ P 8538098226423713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 948677580713746 = iter 217 8538098226423713 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3635: [2, 3, 4, 5, 6, 8, 9, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16754194 ≠ iter k 150787745 ∧
    iter k 33506578 ≠ iter k 301559201 ∧
    iter k 67011346 ≠ iter k 603102113 ∧
    iter k 134002450 ≠ iter k 1206022049 ∧
    iter k 268058386 ≠ iter k 2412525473 ∧
    iter k 1072246546 ≠ iter k 9650218913 ∧
    iter k 2144399122 ≠ iter k 19299592097 ∧
    iter k 34306027282 ≠ iter k 308754245537 ∧
    iter k 1097787010834 ≠ iter k 9880083097505 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3635
