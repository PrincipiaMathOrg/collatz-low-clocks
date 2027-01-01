set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3658.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3658, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3658 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3658.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3658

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










/-- Cell 0 at j = 3658: u = 0 + 3658*2 = 7316, B = 4214098, arrivals 187/103. -/
theorem cell0_arrivals :
    iter 187 4214098 = 1 ∧ iter 103 37926881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4214098 ↔ P 37926881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 186, value 2. -/
theorem cell0_meet : iter 186 4214098 = iter 186 37926881 := by
  decide +kernel
/-- Cell 1 at j = 3658: u = 1 + 3658*4 = 14633, B = 8428690, arrivals 177/88. -/
theorem cell1_arrivals :
    iter 177 8428690 = 1 ∧ iter 88 75858209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8428690 ↔ P 75858209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8428690 ≠ iter k 75858209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3658: u = 7 + 3658*8 = 29271, B = 16860178, arrivals 105/89. -/
theorem cell2_arrivals :
    iter 105 16860178 = 1 ∧ iter 89 151741601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16860178 ↔ P 151741601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 2. -/
theorem cell2_meet : iter 104 16860178 = iter 104 151741601 := by
  decide +kernel
/-- Cell 3 at j = 3658: u = 11 + 3658*16 = 58539, B = 33718546, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 33718546 = 1 ∧ iter 95 303466913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33718546 ↔ P 303466913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 1013843. -/
theorem cell3_meet : iter 32 33718546 = iter 32 303466913 := by
  decide +kernel
/-- Cell 4 at j = 3658: u = 19 + 3658*32 = 117075, B = 67435282, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 67435282 = 1 ∧ iter 96 606917537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67435282 ↔ P 606917537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 72, value 2144. -/
theorem cell4_meet : iter 72 67435282 = iter 72 606917537 := by
  decide +kernel
/-- Cell 5 at j = 3658: u = 3 + 3658*64 = 234115, B = 134850322, arrivals 92/108. -/
theorem cell5_arrivals :
    iter 92 134850322 = 1 ∧ iter 108 1213652897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134850322 ↔ P 1213652897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 2. -/
theorem cell5_meet : iter 107 134850322 = iter 107 1213652897 := by
  decide +kernel
/-- Cell 6 at j = 3658: u = 99 + 3658*128 = 468323, B = 269754130, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 269754130 = 1 ∧ iter 109 2427787169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269754130 ↔ P 2427787169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 5407274. -/
theorem cell6_meet : iter 31 269754130 = iter 31 2427787169 := by
  decide +kernel
/-- Cell 7 at j = 3658: u = 35 + 3658*256 = 936483, B = 539414290, arrivals 183/94. -/
theorem cell7_arrivals :
    iter 183 539414290 = 1 ∧ iter 94 4854728609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539414290 ↔ P 4854728609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 539414290 ≠ iter k 4854728609 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3658: u = 419 + 3658*512 = 1873315, B = 1079029522, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1079029522 = 1 ∧ iter 111 9711265697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079029522 ↔ P 9711265697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 86517416. -/
theorem cell8_meet : iter 29 1079029522 = iter 29 9711265697 := by
  decide +kernel
/-- Cell 9 at j = 3658: u = 675 + 3658*1024 = 3746467, B = 2157965074, arrivals 147/185. -/
theorem cell9_arrivals :
    iter 147 2157965074 = 1 ∧ iter 185 19421685665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2157965074 ↔ P 19421685665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 2157965074 = iter 184 19421685665 := by
  decide +kernel
/-- Cell 10 at j = 3658: u = 163 + 3658*2048 = 7491747, B = 4315246354, arrivals 186/289. -/
theorem cell10_arrivals :
    iter 186 4315246354 = 1 ∧ iter 289 38837217185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4315246354 ↔ P 38837217185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4315246354 ≠ iter k 38837217185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3658: u = 1187 + 3658*4096 = 14984355, B = 8630988562, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 8630988562 = 1 ∧ iter 187 77678897057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8630988562 ↔ P 77678897057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 121, value 47. -/
theorem cell11_meet : iter 121 8630988562 = iter 121 77678897057 := by
  decide +kernel
/-- Cell 12 at j = 3658: u = 7331 + 3658*8192 = 29973667, B = 17264832274, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 17264832274 = 1 ∧ iter 134 155383490465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17264832274 ↔ P 155383490465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 83, value 195329. -/
theorem cell12_meet : iter 83 17264832274 = iter 83 155383490465 := by
  decide +kernel
/-- Cell 13 at j = 3658: u = 3235 + 3658*16384 = 59935907, B = 34523082514, arrivals 100/216. -/
theorem cell13_arrivals :
    iter 100 34523082514 = 1 ∧ iter 216 310707742625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34523082514 ↔ P 310707742625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 34523082514 = iter 215 310707742625 := by
  decide +kernel
/-- Cell 14 at j = 3658: u = 11427 + 3658*32768 = 119876771, B = 69049020178, arrivals 136/190. -/
theorem cell14_arrivals :
    iter 136 69049020178 = 1 ∧ iter 190 621441181601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69049020178 ↔ P 621441181601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 69049020178 = iter 189 621441181601 := by
  decide +kernel
/-- Cell 16 at j = 3658: u = 27811 + 3658*131072 = 479489187, B = 276185771794, arrivals 192/203. -/
theorem cell16_arrivals :
    iter 192 276185771794 = 1 ∧ iter 203 2485671946145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276185771794 ↔ P 2485671946145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 276185771794 ≠ iter k 2485671946145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3658: u = 224419 + 3658*262144 = 959147171, B = 552468770578, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 552468770578 = 1 ∧ iter 193 4972218935201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552468770578 ↔ P 4972218935201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 127, value 47. -/
theorem cell17_meet : iter 127 552468770578 = iter 127 4972218935201 := by
  decide +kernel
/-- Cell 18 at j = 3658: u = 93347 + 3658*524288 = 1917938851, B = 1104732778258, arrivals 278/194. -/
theorem cell18_arrivals :
    iter 278 1104732778258 = 1 ∧ iter 194 9942595004321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104732778258 ↔ P 9942595004321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 277, value 2. -/
theorem cell18_meet : iter 277 1104732778258 = iter 277 9942595004321 := by
  decide +kernel
/-- Cell 28 at j = 3658: u = 409824419 + 3658*452984832 = 1657428339875, B = 954678723768082, arrivals 291/291. -/
theorem cell28_arrivals :
    iter 291 954678723768082 = 1 ∧ iter 291 8592108513912737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954678723768082 ↔ P 8592108513912737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 22451163383. -/
theorem cell28_meet : iter 55 954678723768082 = iter 55 8592108513912737 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3658: [1, 7, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8428690 ≠ iter k 75858209 ∧
    iter k 539414290 ≠ iter k 4854728609 ∧
    iter k 4315246354 ≠ iter k 38837217185 ∧
    iter k 276185771794 ≠ iter k 2485671946145 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3658
