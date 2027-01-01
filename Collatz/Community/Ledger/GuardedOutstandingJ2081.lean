set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2081.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2081, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2081 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2081.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2081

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










/-- Cell 0 at j = 2081: u = 0 + 2081*2 = 4162, B = 2397394, arrivals 64/64. -/
theorem cell0_arrivals :
    iter 64 2397394 = 1 ∧ iter 64 21576545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2397394 ↔ P 21576545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 5069. -/
theorem cell0_meet : iter 39 2397394 = iter 39 21576545 := by
  decide +kernel
/-- Cell 1 at j = 2081: u = 1 + 2081*4 = 8325, B = 4795282, arrivals 135/149. -/
theorem cell1_arrivals :
    iter 135 4795282 = 1 ∧ iter 149 43157537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4795282 ↔ P 43157537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 148, value 2. -/
theorem cell1_meet : iter 148 4795282 = iter 148 43157537 := by
  decide +kernel
/-- Cell 2 at j = 2081: u = 7 + 2081*8 = 16655, B = 9593362, arrivals 66/155. -/
theorem cell2_arrivals :
    iter 66 9593362 = 1 ∧ iter 155 86340257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9593362 ↔ P 86340257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9593362 ≠ iter k 86340257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2081: u = 11 + 2081*16 = 33307, B = 19184914, arrivals 83/137. -/
theorem cell3_arrivals :
    iter 83 19184914 = 1 ∧ iter 137 172664225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19184914 ↔ P 172664225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 136, value 2. -/
theorem cell3_meet : iter 136 19184914 = iter 136 172664225 := by
  decide +kernel
/-- Cell 4 at j = 2081: u = 19 + 2081*32 = 66611, B = 38368018, arrivals 168/168. -/
theorem cell4_arrivals :
    iter 168 38368018 = 1 ∧ iter 168 345312161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38368018 ↔ P 345312161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 1620479. -/
theorem cell4_meet : iter 22 38368018 = iter 22 345312161 := by
  decide +kernel
/-- Cell 5 at j = 2081: u = 3 + 2081*64 = 133187, B = 76715794, arrivals 150/85. -/
theorem cell5_arrivals :
    iter 150 76715794 = 1 ∧ iter 85 690442145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76715794 ↔ P 690442145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76715794 ≠ iter k 690442145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2081: u = 99 + 2081*128 = 266467, B = 153485074, arrivals 159/170. -/
theorem cell6_arrivals :
    iter 159 153485074 = 1 ∧ iter 170 1381365665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153485074 ↔ P 1381365665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 153485074 ≠ iter k 1381365665 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2081: u = 35 + 2081*256 = 532771, B = 306876178, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 306876178 = 1 ∧ iter 155 2761885601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306876178 ↔ P 2761885601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 46083404. -/
theorem cell7_meet : iter 17 306876178 = iter 17 2761885601 := by
  decide +kernel
/-- Cell 8 at j = 2081: u = 419 + 2081*512 = 1065891, B = 613953298, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 613953298 = 1 ∧ iter 153 5525579681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613953298 ↔ P 5525579681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 77791205. -/
theorem cell8_meet : iter 22 613953298 = iter 22 5525579681 := by
  decide +kernel
/-- Cell 9 at j = 2081: u = 675 + 2081*1024 = 2131619, B = 1227812626, arrivals 162/89. -/
theorem cell9_arrivals :
    iter 162 1227812626 = 1 ∧ iter 89 11050313633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227812626 ↔ P 11050313633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1227812626 ≠ iter k 11050313633 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2081: u = 163 + 2081*2048 = 4262051, B = 2454941458, arrivals 109/201. -/
theorem cell10_arrivals :
    iter 109 2454941458 = 1 ∧ iter 201 22094473121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2454941458 ↔ P 22094473121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 200, value 2. -/
theorem cell10_meet : iter 200 2454941458 = iter 200 22094473121 := by
  decide +kernel
/-- Cell 11 at j = 2081: u = 1187 + 2081*4096 = 8524963, B = 4910378770, arrivals 248/183. -/
theorem cell11_arrivals :
    iter 248 4910378770 = 1 ∧ iter 183 44193408929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4910378770 ↔ P 44193408929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4910378770 ≠ iter k 44193408929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2081: u = 7331 + 2081*8192 = 17054883, B = 9823612690, arrivals 108/211. -/
theorem cell12_arrivals :
    iter 108 9823612690 = 1 ∧ iter 211 88412514209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9823612690 ↔ P 88412514209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9823612690 ≠ iter k 88412514209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2081: u = 3235 + 2081*16384 = 34098339, B = 19640643346, arrivals 161/161. -/
theorem cell13_arrivals :
    iter 161 19640643346 = 1 ∧ iter 161 176765790113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19640643346 ↔ P 176765790113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 74, value 468191. -/
theorem cell13_meet : iter 74 19640643346 = iter 74 176765790113 := by
  decide +kernel
/-- Cell 14 at j = 2081: u = 11427 + 2081*32768 = 68201635, B = 39284141842, arrivals 121/162. -/
theorem cell14_arrivals :
    iter 121 39284141842 = 1 ∧ iter 162 353557276577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39284141842 ↔ P 353557276577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 39284141842 ≠ iter k 353557276577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2081: u = 27811 + 2081*131072 = 272788643, B = 157126258450, arrivals 112/161. -/
theorem cell16_arrivals :
    iter 112 157126258450 = 1 ∧ iter 161 1414136326049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157126258450 ↔ P 1414136326049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 157126258450 ≠ iter k 1414136326049 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2081: u = 224419 + 2081*262144 = 545746083, B = 314349743890, arrivals 124/124. -/
theorem cell17_arrivals :
    iter 124 314349743890 = 1 ∧ iter 124 2829147695009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314349743890 ↔ P 2829147695009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 80, value 3161288. -/
theorem cell17_meet : iter 80 314349743890 = iter 80 2829147695009 := by
  decide +kernel
/-- Cell 18 at j = 2081: u = 93347 + 2081*524288 = 1091136675, B = 628494724882, arrivals 171/166. -/
theorem cell18_arrivals :
    iter 171 628494724882 = 1 ∧ iter 166 5656452523937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628494724882 ↔ P 5656452523937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 628494724882 ≠ iter k 5656452523937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2081: u = 409824419 + 2081*452984832 = 943071259811, B = 543209045651218, arrivals 171/171. -/
theorem cell28_arrivals :
    iter 171 543209045651218 = 1 ∧ iter 171 4888881410860961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543209045651218 ↔ P 4888881410860961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 91, value 8002190. -/
theorem cell28_meet : iter 91 543209045651218 = iter 91 4888881410860961 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2081: [2, 5, 6, 9, 11, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9593362 ≠ iter k 86340257 ∧
    iter k 76715794 ≠ iter k 690442145 ∧
    iter k 153485074 ≠ iter k 1381365665 ∧
    iter k 1227812626 ≠ iter k 11050313633 ∧
    iter k 4910378770 ≠ iter k 44193408929 ∧
    iter k 9823612690 ≠ iter k 88412514209 ∧
    iter k 39284141842 ≠ iter k 353557276577 ∧
    iter k 157126258450 ≠ iter k 1414136326049 ∧
    iter k 628494724882 ≠ iter k 5656452523937 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2081
