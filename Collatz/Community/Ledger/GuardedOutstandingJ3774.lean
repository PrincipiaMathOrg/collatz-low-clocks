set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3774.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3774, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3774 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3774.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3774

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










/-- Cell 0 at j = 3774: u = 0 + 3774*2 = 7548, B = 4347730, arrivals 138/157. -/
theorem cell0_arrivals :
    iter 138 4347730 = 1 ∧ iter 157 39129569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4347730 ↔ P 39129569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4347730 ≠ iter k 39129569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3774: u = 1 + 3774*4 = 15097, B = 8695954, arrivals 139/82. -/
theorem cell1_arrivals :
    iter 139 8695954 = 1 ∧ iter 82 78263585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8695954 ↔ P 78263585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8695954 ≠ iter k 78263585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3774: u = 7 + 3774*8 = 30199, B = 17394706, arrivals 102/132. -/
theorem cell2_arrivals :
    iter 102 17394706 = 1 ∧ iter 132 156552353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17394706 ↔ P 156552353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 17394706 = iter 131 156552353 := by
  decide +kernel
/-- Cell 3 at j = 3774: u = 11 + 3774*16 = 60395, B = 34787602, arrivals 84/103. -/
theorem cell3_arrivals :
    iter 84 34787602 = 1 ∧ iter 103 313088417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34787602 ↔ P 313088417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34787602 ≠ iter k 313088417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3774: u = 19 + 3774*32 = 120787, B = 69573394, arrivals 142/85. -/
theorem cell4_arrivals :
    iter 142 69573394 = 1 ∧ iter 85 626160545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69573394 ↔ P 626160545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69573394 ≠ iter k 626160545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3774: u = 3 + 3774*64 = 241539, B = 139126546, arrivals 124/124. -/
theorem cell5_arrivals :
    iter 124 139126546 = 1 ∧ iter 124 1252138913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139126546 ↔ P 1252138913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 102, value 533. -/
theorem cell5_meet : iter 102 139126546 = iter 102 1252138913 := by
  decide +kernel
/-- Cell 6 at j = 3774: u = 99 + 3774*128 = 483171, B = 278306578, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 278306578 = 1 ∧ iter 125 2504759201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278306578 ↔ P 2504759201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 95, value 1682. -/
theorem cell6_meet : iter 95 278306578 = iter 95 2504759201 := by
  decide +kernel
/-- Cell 7 at j = 3774: u = 35 + 3774*256 = 966179, B = 556519186, arrivals 126/202. -/
theorem cell7_arrivals :
    iter 126 556519186 = 1 ∧ iter 202 5008672673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556519186 ↔ P 5008672673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 201, value 2. -/
theorem cell7_meet : iter 201 556519186 = iter 201 5008672673 := by
  decide +kernel
/-- Cell 8 at j = 3774: u = 419 + 3774*512 = 1932707, B = 1113239314, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1113239314 = 1 ∧ iter 127 10019153825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113239314 ↔ P 10019153825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 125380838. -/
theorem cell8_meet : iter 19 1113239314 = iter 19 10019153825 := by
  decide +kernel
/-- Cell 9 at j = 3774: u = 675 + 3774*1024 = 3865251, B = 2226384658, arrivals 147/128. -/
theorem cell9_arrivals :
    iter 147 2226384658 = 1 ∧ iter 128 20037461921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2226384658 ↔ P 20037461921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2226384658 ≠ iter k 20037461921 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3774: u = 163 + 3774*2048 = 7729315, B = 4452085522, arrivals 129/232. -/
theorem cell10_arrivals :
    iter 129 4452085522 = 1 ∧ iter 232 40068769697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4452085522 ↔ P 40068769697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4452085522 ≠ iter k 40068769697 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3774: u = 1187 + 3774*4096 = 15459491, B = 8904666898, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8904666898 = 1 ∧ iter 130 80142002081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8904666898 ↔ P 80142002081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 79331447. -/
theorem cell11_meet : iter 29 8904666898 = iter 29 80142002081 := by
  decide +kernel
/-- Cell 12 at j = 3774: u = 7331 + 3774*8192 = 30923939, B = 17812188946, arrivals 150/180. -/
theorem cell12_arrivals :
    iter 150 17812188946 = 1 ∧ iter 180 160309700513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17812188946 ↔ P 160309700513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 17812188946 = iter 179 160309700513 := by
  decide +kernel
/-- Cell 13 at j = 3774: u = 3235 + 3774*16384 = 61836451, B = 35617795858, arrivals 216/208. -/
theorem cell13_arrivals :
    iter 216 35617795858 = 1 ∧ iter 208 320560162721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35617795858 ↔ P 320560162721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 35617795858 = iter 215 320560162721 := by
  decide +kernel
/-- Cell 14 at j = 3774: u = 11427 + 3774*32768 = 123677859, B = 71238446866, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 71238446866 = 1 ∧ iter 133 641146021793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71238446866 ↔ P 641146021793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 104, value 2522. -/
theorem cell14_meet : iter 104 71238446866 = iter 104 641146021793 := by
  decide +kernel
/-- Cell 16 at j = 3774: u = 27811 + 3774*131072 = 494693539, B = 284943478546, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 284943478546 = 1 ∧ iter 135 2564491306913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284943478546 ↔ P 2564491306913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 113, value 533. -/
theorem cell16_meet : iter 113 284943478546 = iter 113 2564491306913 := by
  decide +kernel
/-- Cell 17 at j = 3774: u = 224419 + 3774*262144 = 989555875, B = 569984184082, arrivals 136/304. -/
theorem cell17_arrivals :
    iter 136 569984184082 = 1 ∧ iter 304 5129857656737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569984184082 ↔ P 5129857656737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 303, value 2. -/
theorem cell17_meet : iter 303 569984184082 = iter 303 5129857656737 := by
  decide +kernel
/-- Cell 18 at j = 3774: u = 93347 + 3774*524288 = 1978756259, B = 1139763605266, arrivals 137/221. -/
theorem cell18_arrivals :
    iter 137 1139763605266 = 1 ∧ iter 221 10257872447393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139763605266 ↔ P 10257872447393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1139763605266 = iter 220 10257872447393 := by
  decide +kernel
/-- Cell 28 at j = 3774: u = 409824419 + 3774*452984832 = 1709974580387, B = 984945358302994, arrivals 253/191. -/
theorem cell28_arrivals :
    iter 253 984945358302994 = 1 ∧ iter 191 8864508224726945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984945358302994 ↔ P 8864508224726945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 984945358302994 = iter 252 8864508224726945 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3774: [0, 1, 3, 4, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4347730 ≠ iter k 39129569 ∧
    iter k 8695954 ≠ iter k 78263585 ∧
    iter k 34787602 ≠ iter k 313088417 ∧
    iter k 69573394 ≠ iter k 626160545 ∧
    iter k 2226384658 ≠ iter k 20037461921 ∧
    iter k 4452085522 ≠ iter k 40068769697 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3774
