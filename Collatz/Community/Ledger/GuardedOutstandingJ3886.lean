set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3886.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3886, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3886 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3886.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3886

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










/-- Cell 0 at j = 3886: u = 0 + 3886*2 = 7772, B = 4476754, arrivals 165/81. -/
theorem cell0_arrivals :
    iter 165 4476754 = 1 ∧ iter 81 40290785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4476754 ↔ P 40290785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4476754 = iter 164 40290785 := by
  decide +kernel
/-- Cell 1 at j = 3886: u = 1 + 3886*4 = 15545, B = 8954002, arrivals 185/120. -/
theorem cell1_arrivals :
    iter 185 8954002 = 1 ∧ iter 120 80586017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8954002 ↔ P 80586017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8954002 ≠ iter k 80586017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3886: u = 7 + 3886*8 = 31095, B = 17910802, arrivals 148/102. -/
theorem cell2_arrivals :
    iter 148 17910802 = 1 ∧ iter 102 161197217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17910802 ↔ P 161197217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 17910802 = iter 147 161197217 := by
  decide +kernel
/-- Cell 3 at j = 3886: u = 11 + 3886*16 = 62187, B = 35819794, arrivals 111/187. -/
theorem cell3_arrivals :
    iter 111 35819794 = 1 ∧ iter 187 322378145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35819794 ↔ P 322378145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 35819794 = iter 186 322378145 := by
  decide +kernel
/-- Cell 4 at j = 3886: u = 19 + 3886*32 = 124371, B = 71637778, arrivals 142/85. -/
theorem cell4_arrivals :
    iter 142 71637778 = 1 ∧ iter 85 644740001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71637778 ↔ P 644740001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71637778 ≠ iter k 644740001 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3886: u = 3 + 3886*64 = 248707, B = 143255314, arrivals 105/227. -/
theorem cell5_arrivals :
    iter 105 143255314 = 1 ∧ iter 227 1289297825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143255314 ↔ P 1289297825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 226, value 2. -/
theorem cell5_meet : iter 226 143255314 = iter 226 1289297825 := by
  decide +kernel
/-- Cell 6 at j = 3886: u = 99 + 3886*128 = 497507, B = 286564114, arrivals 106/133. -/
theorem cell6_arrivals :
    iter 106 286564114 = 1 ∧ iter 133 2579077025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286564114 ↔ P 2579077025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 286564114 ≠ iter k 2579077025 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3886: u = 35 + 3886*256 = 994851, B = 573034258, arrivals 115/335. -/
theorem cell7_arrivals :
    iter 115 573034258 = 1 ∧ iter 335 5157308321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573034258 ↔ P 5157308321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 334, value 2. -/
theorem cell7_meet : iter 334 573034258 = iter 334 5157308321 := by
  decide +kernel
/-- Cell 8 at j = 3886: u = 419 + 3886*512 = 1990051, B = 1146269458, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1146269458 = 1 ∧ iter 173 10316425121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1146269458 ↔ P 10316425121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 129100925. -/
theorem cell8_meet : iter 19 1146269458 = iter 19 10316425121 := by
  decide +kernel
/-- Cell 9 at j = 3886: u = 675 + 3886*1024 = 3979939, B = 2292444946, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2292444946 = 1 ∧ iter 136 20632004513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2292444946 ↔ P 20632004513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 20423333. -/
theorem cell9_meet : iter 29 2292444946 = iter 29 20632004513 := by
  decide +kernel
/-- Cell 10 at j = 3886: u = 163 + 3886*2048 = 7958691, B = 4584206098, arrivals 91/148. -/
theorem cell10_arrivals :
    iter 91 4584206098 = 1 ∧ iter 148 41257854881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4584206098 ↔ P 41257854881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4584206098 ≠ iter k 41257854881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3886: u = 1187 + 3886*4096 = 15918243, B = 9168908050, arrivals 176/138. -/
theorem cell11_arrivals :
    iter 176 9168908050 = 1 ∧ iter 138 82520172449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9168908050 ↔ P 82520172449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9168908050 = iter 175 82520172449 := by
  decide +kernel
/-- Cell 12 at j = 3886: u = 7331 + 3886*8192 = 31841443, B = 18340671250, arrivals 177/158. -/
theorem cell12_arrivals :
    iter 177 18340671250 = 1 ∧ iter 158 165066041249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18340671250 ↔ P 165066041249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18340671250 ≠ iter k 165066041249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3886: u = 3235 + 3886*16384 = 63671459, B = 36674760466, arrivals 197/173. -/
theorem cell13_arrivals :
    iter 197 36674760466 = 1 ∧ iter 173 330072844193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36674760466 ↔ P 330072844193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 36674760466 = iter 196 330072844193 := by
  decide +kernel
/-- Cell 14 at j = 3886: u = 11427 + 3886*32768 = 127347875, B = 73352376082, arrivals 122/263. -/
theorem cell14_arrivals :
    iter 122 73352376082 = 1 ∧ iter 263 660171384737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73352376082 ↔ P 660171384737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73352376082 ≠ iter k 660171384737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3886: u = 27811 + 3886*131072 = 509373603, B = 293399195410, arrivals 162/200. -/
theorem cell16_arrivals :
    iter 162 293399195410 = 1 ∧ iter 200 2640592758689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293399195410 ↔ P 2640592758689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 293399195410 = iter 199 2640592758689 := by
  decide +kernel
/-- Cell 17 at j = 3886: u = 224419 + 3886*262144 = 1018916003, B = 586895617810, arrivals 163/182. -/
theorem cell17_arrivals :
    iter 163 586895617810 = 1 ∧ iter 182 5282060560289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586895617810 ↔ P 5282060560289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 586895617810 ≠ iter k 5282060560289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3886: u = 93347 + 3886*524288 = 2037476515, B = 1173586472722, arrivals 202/262. -/
theorem cell18_arrivals :
    iter 202 1173586472722 = 1 ∧ iter 262 10562278254497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173586472722 ↔ P 10562278254497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 1173586472722 = iter 261 10562278254497 := by
  decide +kernel
/-- Cell 28 at j = 3886: u = 409824419 + 3886*452984832 = 1760708881571, B = 1014168315784978, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 1014168315784978 = 1 ∧ iter 188 9127514842064801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014168315784978 ↔ P 9127514842064801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 452270063126. -/
theorem cell28_meet : iter 46 1014168315784978 = iter 46 9127514842064801 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3886: [1, 4, 6, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8954002 ≠ iter k 80586017 ∧
    iter k 71637778 ≠ iter k 644740001 ∧
    iter k 286564114 ≠ iter k 2579077025 ∧
    iter k 4584206098 ≠ iter k 41257854881 ∧
    iter k 18340671250 ≠ iter k 165066041249 ∧
    iter k 73352376082 ≠ iter k 660171384737 ∧
    iter k 586895617810 ≠ iter k 5282060560289 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3886
