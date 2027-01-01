set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3930.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3930, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3930 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3930.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3930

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










/-- Cell 0 at j = 3930: u = 0 + 3930*2 = 7860, B = 4527442, arrivals 157/184. -/
theorem cell0_arrivals :
    iter 157 4527442 = 1 ∧ iter 184 40746977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4527442 ↔ P 40746977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4527442 ≠ iter k 40746977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3930: u = 1 + 3930*4 = 15721, B = 9055378, arrivals 120/93. -/
theorem cell1_arrivals :
    iter 120 9055378 = 1 ∧ iter 93 81498401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9055378 ↔ P 81498401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9055378 ≠ iter k 81498401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3930: u = 7 + 3930*8 = 31447, B = 18113554, arrivals 167/148. -/
theorem cell2_arrivals :
    iter 167 18113554 = 1 ∧ iter 148 163021985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18113554 ↔ P 163021985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18113554 ≠ iter k 163021985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3930: u = 11 + 3930*16 = 62891, B = 36225298, arrivals 103/168. -/
theorem cell3_arrivals :
    iter 103 36225298 = 1 ∧ iter 168 326027681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36225298 ↔ P 326027681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36225298 ≠ iter k 326027681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3930: u = 19 + 3930*32 = 125779, B = 72448786, arrivals 169/96. -/
theorem cell4_arrivals :
    iter 169 72448786 = 1 ∧ iter 96 652039073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72448786 ↔ P 652039073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72448786 ≠ iter k 652039073 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3930: u = 3 + 3930*64 = 251523, B = 144877330, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 144877330 = 1 ∧ iter 151 1303895969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144877330 ↔ P 1303895969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 136, value 38. -/
theorem cell5_meet : iter 136 144877330 = iter 136 1303895969 := by
  decide +kernel
/-- Cell 6 at j = 3930: u = 99 + 3930*128 = 503139, B = 289808146, arrivals 171/171. -/
theorem cell6_arrivals :
    iter 171 289808146 = 1 ∧ iter 171 2608273313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289808146 ↔ P 2608273313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 3101771. -/
theorem cell6_meet : iter 43 289808146 = iter 43 2608273313 := by
  decide +kernel
/-- Cell 7 at j = 3930: u = 35 + 3930*256 = 1006115, B = 579522322, arrivals 153/96. -/
theorem cell7_arrivals :
    iter 153 579522322 = 1 ∧ iter 96 5215700897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579522322 ↔ P 5215700897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 579522322 ≠ iter k 5215700897 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3930: u = 419 + 3930*512 = 2012579, B = 1159245586, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1159245586 = 1 ∧ iter 154 10433210273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159245586 ↔ P 10433210273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 660972089. -/
theorem cell8_meet : iter 23 1159245586 = iter 23 10433210273 := by
  decide +kernel
/-- Cell 9 at j = 3930: u = 675 + 3930*1024 = 4024995, B = 2318397202, arrivals 220/155. -/
theorem cell9_arrivals :
    iter 220 2318397202 = 1 ∧ iter 155 20865574817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2318397202 ↔ P 20865574817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2318397202 ≠ iter k 20865574817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3930: u = 163 + 3930*2048 = 8048803, B = 4636110610, arrivals 156/110. -/
theorem cell10_arrivals :
    iter 156 4636110610 = 1 ∧ iter 110 41724995489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4636110610 ↔ P 41724995489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4636110610 = iter 155 41724995489 := by
  decide +kernel
/-- Cell 11 at j = 3930: u = 1187 + 3930*4096 = 16098467, B = 9272717074, arrivals 157/122. -/
theorem cell11_arrivals :
    iter 157 9272717074 = 1 ∧ iter 122 83454453665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9272717074 ↔ P 83454453665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9272717074 ≠ iter k 83454453665 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3930: u = 7331 + 3930*8192 = 32201891, B = 18548289298, arrivals 120/158. -/
theorem cell12_arrivals :
    iter 120 18548289298 = 1 ∧ iter 158 166934603681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18548289298 ↔ P 166934603681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 18548289298 = iter 157 166934603681 := by
  decide +kernel
/-- Cell 13 at j = 3930: u = 3235 + 3930*16384 = 64392355, B = 37089996562, arrivals 262/159. -/
theorem cell13_arrivals :
    iter 262 37089996562 = 1 ∧ iter 159 333809969057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37089996562 ↔ P 333809969057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37089996562 ≠ iter k 333809969057 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3930: u = 11427 + 3930*32768 = 128789667, B = 74182848274, arrivals 255/187. -/
theorem cell14_arrivals :
    iter 255 74182848274 = 1 ∧ iter 187 667645634465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74182848274 ↔ P 667645634465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 254, value 2. -/
theorem cell14_meet : iter 254 74182848274 = iter 254 667645634465 := by
  decide +kernel
/-- Cell 16 at j = 3930: u = 27811 + 3930*131072 = 515140771, B = 296721084178, arrivals 181/173. -/
theorem cell16_arrivals :
    iter 181 296721084178 = 1 ∧ iter 173 2670489757601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296721084178 ↔ P 2670489757601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 296721084178 = iter 180 2670489757601 := by
  decide +kernel
/-- Cell 17 at j = 3930: u = 224419 + 3930*262144 = 1030450339, B = 593539395346, arrivals 182/247. -/
theorem cell17_arrivals :
    iter 182 593539395346 = 1 ∧ iter 247 5341854558113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593539395346 ↔ P 5341854558113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 593539395346 ≠ iter k 5341854558113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3930: u = 93347 + 3930*524288 = 2060545187, B = 1186874027794, arrivals 221/305. -/
theorem cell18_arrivals :
    iter 221 1186874027794 = 1 ∧ iter 305 10681866250145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186874027794 ↔ P 10681866250145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 304, value 2. -/
theorem cell18_meet : iter 304 1186874027794 = iter 304 10681866250145 := by
  decide +kernel
/-- Cell 28 at j = 3930: u = 409824419 + 3930*452984832 = 1780640214179, B = 1025648763367186, arrivals 169/318. -/
theorem cell28_arrivals :
    iter 169 1025648763367186 = 1 ∧ iter 318 9230838870304673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025648763367186 ↔ P 9230838870304673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1025648763367186 ≠ iter k 9230838870304673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3930: [0, 1, 2, 3, 4, 7, 9, 11, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4527442 ≠ iter k 40746977 ∧
    iter k 9055378 ≠ iter k 81498401 ∧
    iter k 18113554 ≠ iter k 163021985 ∧
    iter k 36225298 ≠ iter k 326027681 ∧
    iter k 72448786 ≠ iter k 652039073 ∧
    iter k 579522322 ≠ iter k 5215700897 ∧
    iter k 2318397202 ≠ iter k 20865574817 ∧
    iter k 9272717074 ≠ iter k 83454453665 ∧
    iter k 37089996562 ≠ iter k 333809969057 ∧
    iter k 593539395346 ≠ iter k 5341854558113 ∧
    iter k 1025648763367186 ≠ iter k 9230838870304673 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3930
