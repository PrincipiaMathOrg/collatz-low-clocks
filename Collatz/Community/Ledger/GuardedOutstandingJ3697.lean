set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3697.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3697, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3697 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3697.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3697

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










/-- Cell 0 at j = 3697: u = 0 + 3697*2 = 7394, B = 4259026, arrivals 152/176. -/
theorem cell0_arrivals :
    iter 152 4259026 = 1 ∧ iter 176 38331233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4259026 ↔ P 38331233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 4259026 = iter 175 38331233 := by
  decide +kernel
/-- Cell 1 at j = 3697: u = 1 + 3697*4 = 14789, B = 8518546, arrivals 139/131. -/
theorem cell1_arrivals :
    iter 139 8518546 = 1 ∧ iter 131 76666913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8518546 ↔ P 76666913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8518546 = iter 138 76666913 := by
  decide +kernel
/-- Cell 2 at j = 3697: u = 7 + 3697*8 = 29583, B = 17039890, arrivals 151/86. -/
theorem cell2_arrivals :
    iter 151 17039890 = 1 ∧ iter 86 153359009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17039890 ↔ P 153359009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17039890 ≠ iter k 153359009 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3697: u = 11 + 3697*16 = 59163, B = 34077970, arrivals 87/152. -/
theorem cell3_arrivals :
    iter 87 34077970 = 1 ∧ iter 152 306701729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34077970 ↔ P 306701729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34077970 ≠ iter k 306701729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3697: u = 19 + 3697*32 = 118323, B = 68154130, arrivals 161/134. -/
theorem cell4_arrivals :
    iter 161 68154130 = 1 ∧ iter 134 613387169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68154130 ↔ P 613387169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 68154130 ≠ iter k 613387169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3697: u = 3 + 3697*64 = 236611, B = 136288018, arrivals 157/97. -/
theorem cell5_arrivals :
    iter 157 136288018 = 1 ∧ iter 97 1226592161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136288018 ↔ P 1226592161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 136288018 = iter 156 1226592161 := by
  decide +kernel
/-- Cell 6 at j = 3697: u = 99 + 3697*128 = 473315, B = 272629522, arrivals 79/201. -/
theorem cell6_arrivals :
    iter 79 272629522 = 1 ∧ iter 201 2453665697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272629522 ↔ P 2453665697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 200, value 2. -/
theorem cell6_meet : iter 200 272629522 = iter 200 2453665697 := by
  decide +kernel
/-- Cell 7 at j = 3697: u = 35 + 3697*256 = 946467, B = 545165074, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 545165074 = 1 ∧ iter 99 4906485665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545165074 ↔ P 4906485665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 81867098. -/
theorem cell7_meet : iter 17 545165074 = iter 17 4906485665 := by
  decide +kernel
/-- Cell 8 at j = 3697: u = 419 + 3697*512 = 1893283, B = 1090531090, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1090531090 = 1 ∧ iter 184 9814779809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090531090 ↔ P 9814779809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 92117459. -/
theorem cell8_meet : iter 21 1090531090 = iter 21 9814779809 := by
  decide +kernel
/-- Cell 9 at j = 3697: u = 675 + 3697*1024 = 3786403, B = 2180968210, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 2180968210 = 1 ∧ iter 166 19628713889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2180968210 ↔ P 19628713889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 92113490. -/
theorem cell9_meet : iter 22 2180968210 = iter 22 19628713889 := by
  decide +kernel
/-- Cell 10 at j = 3697: u = 163 + 3697*2048 = 7571619, B = 4361252626, arrivals 213/162. -/
theorem cell10_arrivals :
    iter 213 4361252626 = 1 ∧ iter 162 39251273633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4361252626 ↔ P 39251273633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4361252626 ≠ iter k 39251273633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3697: u = 1187 + 3697*4096 = 15144099, B = 8723001106, arrivals 247/149. -/
theorem cell11_arrivals :
    iter 247 8723001106 = 1 ∧ iter 149 78507009953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8723001106 ↔ P 78507009953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 246, value 2. -/
theorem cell11_meet : iter 246 8723001106 = iter 246 78507009953 := by
  decide +kernel
/-- Cell 12 at j = 3697: u = 7331 + 3697*8192 = 30293155, B = 17448857362, arrivals 96/272. -/
theorem cell12_arrivals :
    iter 96 17448857362 = 1 ∧ iter 272 157039716257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17448857362 ↔ P 157039716257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 271, value 2. -/
theorem cell12_meet : iter 271 17448857362 = iter 271 157039716257 := by
  decide +kernel
/-- Cell 13 at j = 3697: u = 3235 + 3697*16384 = 60574883, B = 34891132690, arrivals 189/200. -/
theorem cell13_arrivals :
    iter 189 34891132690 = 1 ∧ iter 200 314020194209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34891132690 ↔ P 314020194209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34891132690 ≠ iter k 314020194209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3697: u = 11427 + 3697*32768 = 121154723, B = 69785120530, arrivals 163/442. -/
theorem cell14_arrivals :
    iter 163 69785120530 = 1 ∧ iter 442 628066084769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69785120530 ↔ P 628066084769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69785120530 ≠ iter k 628066084769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3697: u = 27811 + 3697*131072 = 484600995, B = 279130173202, arrivals 203/168. -/
theorem cell16_arrivals :
    iter 203 279130173202 = 1 ∧ iter 168 2512171558817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279130173202 ↔ P 2512171558817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 279130173202 ≠ iter k 2512171558817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3697: u = 224419 + 3697*262144 = 969370787, B = 558357573394, arrivals 147/147. -/
theorem cell17_arrivals :
    iter 147 558357573394 = 1 ∧ iter 147 5025218160545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558357573394 ↔ P 5025218160545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 42, value 16395095. -/
theorem cell17_meet : iter 42 558357573394 = iter 42 5025218160545 := by
  decide +kernel
/-- Cell 18 at j = 3697: u = 93347 + 3697*524288 = 1938386083, B = 1116510383890, arrivals 175/170. -/
theorem cell18_arrivals :
    iter 175 1116510383890 = 1 ∧ iter 170 10048593455009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1116510383890 ↔ P 10048593455009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1116510383890 ≠ iter k 10048593455009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3697: u = 409824419 + 3697*452984832 = 1675094748323, B = 964854575034130, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 964854575034130 = 1 ∧ iter 175 8683691175307169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964854575034130 ↔ P 8683691175307169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 151099177664. -/
theorem cell28_meet : iter 38 964854575034130 = iter 38 8683691175307169 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3697: [2, 3, 4, 10, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17039890 ≠ iter k 153359009 ∧
    iter k 34077970 ≠ iter k 306701729 ∧
    iter k 68154130 ≠ iter k 613387169 ∧
    iter k 4361252626 ≠ iter k 39251273633 ∧
    iter k 34891132690 ≠ iter k 314020194209 ∧
    iter k 69785120530 ≠ iter k 628066084769 ∧
    iter k 279130173202 ≠ iter k 2512171558817 ∧
    iter k 1116510383890 ≠ iter k 10048593455009 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3697
