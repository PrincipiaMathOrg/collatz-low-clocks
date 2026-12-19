set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 409.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 409, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 409 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 409.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ409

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










/-- Cell 0 at j = 409: u = 0 + 409*2 = 818, B = 471250, arrivals 84/122. -/
theorem cell0_arrivals :
    iter 84 471250 = 1 ∧ iter 122 4241249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471250 ↔ P 4241249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 471250 = iter 121 4241249 := by
  decide +kernel
/-- Cell 1 at j = 409: u = 1 + 409*4 = 1637, B = 942994, arrivals 55/150. -/
theorem cell1_arrivals :
    iter 55 942994 = 1 ∧ iter 150 8486945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942994 ↔ P 8486945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 942994 ≠ iter k 8486945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 409: u = 7 + 409*8 = 3279, B = 1888786, arrivals 75/159. -/
theorem cell2_arrivals :
    iter 75 1888786 = 1 ∧ iter 159 16999073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1888786 ↔ P 16999073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 1888786 = iter 158 16999073 := by
  decide +kernel
/-- Cell 3 at j = 409: u = 11 + 409*16 = 6555, B = 3775762, arrivals 103/179. -/
theorem cell3_arrivals :
    iter 103 3775762 = 1 ∧ iter 179 33981857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3775762 ↔ P 33981857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 3775762 = iter 178 33981857 := by
  decide +kernel
/-- Cell 4 at j = 409: u = 19 + 409*32 = 13107, B = 7549714, arrivals 142/218. -/
theorem cell4_arrivals :
    iter 142 7549714 = 1 ∧ iter 218 67947425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7549714 ↔ P 67947425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 217, value 2. -/
theorem cell4_meet : iter 217 7549714 = iter 217 67947425 := by
  decide +kernel
/-- Cell 5 at j = 409: u = 3 + 409*64 = 26179, B = 15079186, arrivals 127/78. -/
theorem cell5_arrivals :
    iter 127 15079186 = 1 ∧ iter 78 135712673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15079186 ↔ P 135712673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 15079186 ≠ iter k 135712673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 409: u = 99 + 409*128 = 52451, B = 30211858, arrivals 79/79. -/
theorem cell6_arrivals :
    iter 79 30211858 = 1 ∧ iter 79 271906721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30211858 ↔ P 271906721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 64, value 38. -/
theorem cell6_meet : iter 64 30211858 = iter 64 271906721 := by
  decide +kernel
/-- Cell 7 at j = 409: u = 35 + 409*256 = 104739, B = 60329746, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 60329746 = 1 ∧ iter 137 542967713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60329746 ↔ P 542967713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 9059681. -/
theorem cell7_meet : iter 17 60329746 = iter 17 542967713 := by
  decide +kernel
/-- Cell 8 at j = 409: u = 419 + 409*512 = 209827, B = 120860434, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 120860434 = 1 ∧ iter 165 1087743905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120860434 ↔ P 1087743905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 74, value 2882. -/
theorem cell8_meet : iter 74 120860434 = iter 74 1087743905 := by
  decide +kernel
/-- Cell 9 at j = 409: u = 675 + 409*1024 = 419491, B = 241626898, arrivals 109/139. -/
theorem cell9_arrivals :
    iter 109 241626898 = 1 ∧ iter 139 2174642081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241626898 ↔ P 2174642081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 241626898 = iter 138 2174642081 := by
  decide +kernel
/-- Cell 10 at j = 409: u = 163 + 409*2048 = 837795, B = 482570002, arrivals 186/159. -/
theorem cell10_arrivals :
    iter 186 482570002 = 1 ∧ iter 159 4343130017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482570002 ↔ P 4343130017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 482570002 ≠ iter k 4343130017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 409: u = 1187 + 409*4096 = 1676451, B = 965635858, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 965635858 = 1 ∧ iter 160 8690722721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965635858 ↔ P 8690722721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 22940867. -/
theorem cell11_meet : iter 26 965635858 = iter 26 8690722721 := by
  decide +kernel
/-- Cell 12 at j = 409: u = 7331 + 409*8192 = 3357859, B = 1934126866, arrivals 142/169. -/
theorem cell12_arrivals :
    iter 142 1934126866 = 1 ∧ iter 169 17407141793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1934126866 ↔ P 17407141793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1934126866 ≠ iter k 17407141793 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 409: u = 3235 + 409*16384 = 6704291, B = 3861671698, arrivals 162/254. -/
theorem cell13_arrivals :
    iter 162 3861671698 = 1 ∧ iter 254 34755045281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3861671698 ↔ P 34755045281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 253, value 2. -/
theorem cell13_meet : iter 253 3861671698 = iter 253 34755045281 := by
  decide +kernel
/-- Cell 14 at j = 409: u = 11427 + 409*32768 = 13413539, B = 7726198546, arrivals 117/152. -/
theorem cell14_arrivals :
    iter 117 7726198546 = 1 ∧ iter 152 69535786913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7726198546 ↔ P 69535786913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7726198546 ≠ iter k 69535786913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 409: u = 27811 + 409*131072 = 53636259, B = 30894485266, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 30894485266 = 1 ∧ iter 146 278050367393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30894485266 ↔ P 278050367393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 17202386. -/
theorem cell16_meet : iter 33 30894485266 = iter 33 278050367393 := by
  decide +kernel
/-- Cell 17 at j = 409: u = 224419 + 409*262144 = 107441315, B = 61886197522, arrivals 174/193. -/
theorem cell17_arrivals :
    iter 174 61886197522 = 1 ∧ iter 193 556975777697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61886197522 ↔ P 556975777697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 61886197522 ≠ iter k 556975777697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 409: u = 93347 + 409*524288 = 214527139, B = 123567632146, arrivals 167/205. -/
theorem cell18_arrivals :
    iter 167 123567632146 = 1 ∧ iter 205 1112108689313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123567632146 ↔ P 1112108689313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 123567632146 = iter 204 1112108689313 := by
  decide +kernel
/-- Cell 28 at j = 409: u = 409824419 + 409*452984832 = 185680620707, B = 106952037527314, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 106952037527314 = 1 ∧ iter 199 962568337745825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106952037527314 ↔ P 962568337745825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 22332021617. -/
theorem cell28_meet : iter 36 106952037527314 = iter 36 962568337745825 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 409: [1, 5, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 942994 ≠ iter k 8486945 ∧
    iter k 15079186 ≠ iter k 135712673 ∧
    iter k 482570002 ≠ iter k 4343130017 ∧
    iter k 1934126866 ≠ iter k 17407141793 ∧
    iter k 7726198546 ≠ iter k 69535786913 ∧
    iter k 61886197522 ≠ iter k 556975777697 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ409
