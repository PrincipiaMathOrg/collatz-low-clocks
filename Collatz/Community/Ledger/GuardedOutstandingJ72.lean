set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 72.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 72, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 72 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 72.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ72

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










/-- Cell 0 at j = 72: u = 0 + 72*2 = 144, B = 83026, arrivals 91/110. -/
theorem cell0_arrivals :
    iter 91 83026 = 1 ∧ iter 110 747233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83026 ↔ P 747233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 83026 ≠ iter k 747233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 72: u = 1 + 72*4 = 289, B = 166546, arrivals 119/119. -/
theorem cell1_arrivals :
    iter 119 166546 = 1 ∧ iter 119 1498913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166546 ↔ P 1498913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 3341. -/
theorem cell1_meet : iter 31 166546 = iter 31 1498913 := by
  decide +kernel
/-- Cell 2 at j = 72: u = 7 + 72*8 = 583, B = 335890, arrivals 63/231. -/
theorem cell2_arrivals :
    iter 63 335890 = 1 ∧ iter 231 3023009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335890 ↔ P 3023009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 230, value 2. -/
theorem cell2_meet : iter 230 335890 = iter 230 3023009 := by
  decide +kernel
/-- Cell 3 at j = 72: u = 11 + 72*16 = 1163, B = 669970, arrivals 94/113. -/
theorem cell3_arrivals :
    iter 94 669970 = 1 ∧ iter 113 6029729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669970 ↔ P 6029729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 669970 ≠ iter k 6029729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 72: u = 19 + 72*32 = 2323, B = 1338130, arrivals 130/130. -/
theorem cell4_arrivals :
    iter 130 1338130 = 1 ∧ iter 130 12043169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1338130 ↔ P 12043169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 67898. -/
theorem cell4_meet : iter 36 1338130 = iter 36 12043169 := by
  decide +kernel
/-- Cell 5 at j = 72: u = 3 + 72*64 = 4611, B = 2656018, arrivals 85/85. -/
theorem cell5_arrivals :
    iter 85 2656018 = 1 ∧ iter 85 23904161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2656018 ↔ P 23904161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 1424. -/
theorem cell5_meet : iter 60 2656018 = iter 60 23904161 := by
  decide +kernel
/-- Cell 6 at j = 72: u = 99 + 72*128 = 9315, B = 5365522, arrivals 94/113. -/
theorem cell6_arrivals :
    iter 94 5365522 = 1 ∧ iter 113 48289697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5365522 ↔ P 48289697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 5365522 ≠ iter k 48289697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 72: u = 35 + 72*256 = 18467, B = 10637074, arrivals 82/82. -/
theorem cell7_arrivals :
    iter 82 10637074 = 1 ∧ iter 82 95733665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10637074 ↔ P 95733665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1064909. -/
theorem cell7_meet : iter 16 10637074 = iter 16 95733665 := by
  decide +kernel
/-- Cell 8 at j = 72: u = 419 + 72*512 = 37283, B = 21475090, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 21475090 = 1 ∧ iter 153 193275809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21475090 ↔ P 193275809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 1612451. -/
theorem cell8_meet : iter 18 21475090 = iter 18 193275809 := by
  decide +kernel
/-- Cell 9 at j = 72: u = 675 + 72*1024 = 74403, B = 42856210, arrivals 173/173. -/
theorem cell9_arrivals :
    iter 173 42856210 = 1 ∧ iter 173 385705889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42856210 ↔ P 385705889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 161075. -/
theorem cell9_meet : iter 35 42856210 = iter 35 385705889 := by
  decide +kernel
/-- Cell 10 at j = 72: u = 163 + 72*2048 = 147619, B = 85028626, arrivals 117/117. -/
theorem cell10_arrivals :
    iter 117 85028626 = 1 ∧ iter 117 765257633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85028626 ↔ P 765257633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 94, value 344. -/
theorem cell10_meet : iter 94 85028626 = iter 94 765257633 := by
  decide +kernel
/-- Cell 11 at j = 72: u = 1187 + 72*4096 = 296099, B = 170553106, arrivals 129/148. -/
theorem cell11_arrivals :
    iter 129 170553106 = 1 ∧ iter 148 1534977953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170553106 ↔ P 1534977953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 170553106 ≠ iter k 1534977953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 72: u = 7331 + 72*8192 = 597155, B = 343961362, arrivals 73/76. -/
theorem cell12_arrivals :
    iter 73 343961362 = 1 ∧ iter 76 3095652257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343961362 ↔ P 3095652257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 343961362 ≠ iter k 3095652257 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 72: u = 3235 + 72*16384 = 1182883, B = 681340690, arrivals 112/188. -/
theorem cell13_arrivals :
    iter 112 681340690 = 1 ∧ iter 188 6132066209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681340690 ↔ P 6132066209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 187, value 2. -/
theorem cell13_meet : iter 187 681340690 = iter 187 6132066209 := by
  decide +kernel
/-- Cell 14 at j = 72: u = 11427 + 72*32768 = 2370723, B = 1365536530, arrivals 159/159. -/
theorem cell14_arrivals :
    iter 159 1365536530 = 1 ∧ iter 159 12289828769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1365536530 ↔ P 12289828769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 4055177. -/
theorem cell14_meet : iter 29 1365536530 = iter 29 12289828769 := by
  decide +kernel
/-- Cell 16 at j = 72: u = 27811 + 72*131072 = 9464995, B = 5451837202, arrivals 153/123. -/
theorem cell16_arrivals :
    iter 153 5451837202 = 1 ∧ iter 123 49066534817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5451837202 ↔ P 49066534817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 152, value 2. -/
theorem cell16_meet : iter 152 5451837202 = iter 152 49066534817 := by
  decide +kernel
/-- Cell 17 at j = 72: u = 224419 + 72*262144 = 19098787, B = 11000901394, arrivals 143/108. -/
theorem cell17_arrivals :
    iter 143 11000901394 = 1 ∧ iter 108 99008112545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11000901394 ↔ P 99008112545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 11000901394 ≠ iter k 99008112545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 72: u = 93347 + 72*524288 = 37842083, B = 21797039890, arrivals 163/128. -/
theorem cell18_arrivals :
    iter 163 21797039890 = 1 ∧ iter 128 196173359009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21797039890 ↔ P 196173359009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 21797039890 ≠ iter k 196173359009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 72: u = 409824419 + 72*452984832 = 33024732323, B = 19022245818130, arrivals 225/225. -/
theorem cell28_arrivals :
    iter 225 19022245818130 = 1 ∧ iter 225 171200212363169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19022245818130 ↔ P 171200212363169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 5957883758. -/
theorem cell28_meet : iter 37 19022245818130 = iter 37 171200212363169 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 72: [0, 3, 6, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 83026 ≠ iter k 747233 ∧
    iter k 669970 ≠ iter k 6029729 ∧
    iter k 5365522 ≠ iter k 48289697 ∧
    iter k 170553106 ≠ iter k 1534977953 ∧
    iter k 343961362 ≠ iter k 3095652257 ∧
    iter k 11000901394 ≠ iter k 99008112545 ∧
    iter k 21797039890 ≠ iter k 196173359009 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ72
