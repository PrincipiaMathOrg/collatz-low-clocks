set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3947.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3947, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3947 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3947.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3947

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










/-- Cell 0 at j = 3947: u = 0 + 3947*2 = 7894, B = 4547026, arrivals 81/92. -/
theorem cell0_arrivals :
    iter 81 4547026 = 1 ∧ iter 92 40923233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4547026 ↔ P 40923233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4547026 ≠ iter k 40923233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3947: u = 1 + 3947*4 = 15789, B = 9094546, arrivals 82/142. -/
theorem cell1_arrivals :
    iter 82 9094546 = 1 ∧ iter 142 81850913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9094546 ↔ P 81850913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 9094546 = iter 141 81850913 := by
  decide +kernel
/-- Cell 2 at j = 3947: u = 7 + 3947*8 = 31583, B = 18191890, arrivals 186/186. -/
theorem cell2_arrivals :
    iter 186 18191890 = 1 ∧ iter 186 163727009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18191890 ↔ P 163727009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 1152506. -/
theorem cell2_meet : iter 23 18191890 = iter 23 163727009 := by
  decide +kernel
/-- Cell 3 at j = 3947: u = 11 + 3947*16 = 63163, B = 36381970, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 36381970 = 1 ∧ iter 149 327437729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36381970 ↔ P 327437729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 36, value 205112. -/
theorem cell3_meet : iter 36 36381970 = iter 36 327437729 := by
  decide +kernel
/-- Cell 4 at j = 3947: u = 19 + 3947*32 = 126323, B = 72762130, arrivals 145/96. -/
theorem cell4_arrivals :
    iter 145 72762130 = 1 ∧ iter 96 654859169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72762130 ↔ P 654859169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72762130 ≠ iter k 654859169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3947: u = 3 + 3947*64 = 252611, B = 145504018, arrivals 208/97. -/
theorem cell5_arrivals :
    iter 208 145504018 = 1 ∧ iter 97 1309536161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145504018 ↔ P 1309536161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 145504018 ≠ iter k 1309536161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3947: u = 99 + 3947*128 = 505315, B = 291061522, arrivals 144/152. -/
theorem cell6_arrivals :
    iter 144 291061522 = 1 ∧ iter 152 2619553697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291061522 ↔ P 2619553697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 291061522 = iter 151 2619553697 := by
  decide +kernel
/-- Cell 7 at j = 3947: u = 35 + 3947*256 = 1010467, B = 582029074, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 582029074 = 1 ∧ iter 172 5238261665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582029074 ↔ P 5238261665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 294984929. -/
theorem cell7_meet : iter 20 582029074 = iter 20 5238261665 := by
  decide +kernel
/-- Cell 8 at j = 3947: u = 419 + 3947*512 = 2021283, B = 1164259090, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1164259090 = 1 ∧ iter 192 10478331809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1164259090 ↔ P 10478331809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 110, value 470. -/
theorem cell8_meet : iter 110 1164259090 = iter 110 10478331809 := by
  decide +kernel
/-- Cell 9 at j = 3947: u = 675 + 3947*1024 = 4042403, B = 2328424210, arrivals 155/193. -/
theorem cell9_arrivals :
    iter 155 2328424210 = 1 ∧ iter 193 20955817889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2328424210 ↔ P 20955817889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2328424210 = iter 192 20955817889 := by
  decide +kernel
/-- Cell 10 at j = 3947: u = 163 + 3947*2048 = 8083619, B = 4656164626, arrivals 102/102. -/
theorem cell10_arrivals :
    iter 102 4656164626 = 1 ∧ iter 102 41905481633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4656164626 ↔ P 41905481633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 5204. -/
theorem cell10_meet : iter 80 4656164626 = iter 80 41905481633 := by
  decide +kernel
/-- Cell 11 at j = 3947: u = 1187 + 3947*4096 = 16168099, B = 9312825106, arrivals 187/241. -/
theorem cell11_arrivals :
    iter 187 9312825106 = 1 ∧ iter 241 83815425953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9312825106 ↔ P 83815425953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 240, value 2. -/
theorem cell11_meet : iter 240 9312825106 = iter 240 83815425953 := by
  decide +kernel
/-- Cell 12 at j = 3947: u = 7331 + 3947*8192 = 32341155, B = 18628505362, arrivals 131/153. -/
theorem cell12_arrivals :
    iter 131 18628505362 = 1 ∧ iter 153 167656548257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18628505362 ↔ P 167656548257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 18628505362 = iter 152 167656548257 := by
  decide +kernel
/-- Cell 13 at j = 3947: u = 3235 + 3947*16384 = 64670883, B = 37250428690, arrivals 154/178. -/
theorem cell13_arrivals :
    iter 154 37250428690 = 1 ∧ iter 178 335253858209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37250428690 ↔ P 335253858209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 37250428690 = iter 177 335253858209 := by
  decide +kernel
/-- Cell 14 at j = 3947: u = 11427 + 3947*32768 = 129346723, B = 74503712530, arrivals 179/155. -/
theorem cell14_arrivals :
    iter 179 74503712530 = 1 ∧ iter 155 670533412769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74503712530 ↔ P 670533412769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 74503712530 = iter 178 670533412769 := by
  decide +kernel
/-- Cell 16 at j = 3947: u = 27811 + 3947*131072 = 517368995, B = 298004541202, arrivals 157/330. -/
theorem cell16_arrivals :
    iter 157 298004541202 = 1 ∧ iter 330 2682040870817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298004541202 ↔ P 2682040870817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 298004541202 ≠ iter k 2682040870817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3947: u = 224419 + 3947*262144 = 1034906787, B = 596106309394, arrivals 158/296. -/
theorem cell17_arrivals :
    iter 158 596106309394 = 1 ∧ iter 296 5364956784545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596106309394 ↔ P 5364956784545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 295, value 2. -/
theorem cell17_meet : iter 295 596106309394 = iter 295 5364956784545 := by
  decide +kernel
/-- Cell 18 at j = 3947: u = 93347 + 3947*524288 = 2069458083, B = 1192007855890, arrivals 221/221. -/
theorem cell18_arrivals :
    iter 221 1192007855890 = 1 ∧ iter 221 10728070703009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192007855890 ↔ P 10728070703009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 4152953. -/
theorem cell18_meet : iter 53 1192007855890 = iter 53 10728070703009 := by
  decide +kernel
/-- Cell 28 at j = 3947: u = 409824419 + 3947*452984832 = 1788340956323, B = 1030084390842130, arrivals 375/337. -/
theorem cell28_arrivals :
    iter 375 1030084390842130 = 1 ∧ iter 337 9270759517579169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030084390842130 ↔ P 9270759517579169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 374, value 2. -/
theorem cell28_meet : iter 374 1030084390842130 = iter 374 9270759517579169 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3947: [0, 4, 5, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4547026 ≠ iter k 40923233 ∧
    iter k 72762130 ≠ iter k 654859169 ∧
    iter k 145504018 ≠ iter k 1309536161 ∧
    iter k 298004541202 ≠ iter k 2682040870817 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3947
