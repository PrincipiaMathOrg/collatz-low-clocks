set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3600.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3600, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3600 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3600.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3600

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










/-- Cell 0 at j = 3600: u = 0 + 3600*2 = 7200, B = 4147282, arrivals 168/168. -/
theorem cell0_arrivals :
    iter 168 4147282 = 1 ∧ iter 168 37325537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4147282 ↔ P 37325537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 47, value 2022428. -/
theorem cell0_meet : iter 47 4147282 = iter 47 37325537 := by
  decide +kernel
/-- Cell 1 at j = 3600: u = 1 + 3600*4 = 14401, B = 8295058, arrivals 107/131. -/
theorem cell1_arrivals :
    iter 107 8295058 = 1 ∧ iter 131 74655521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8295058 ↔ P 74655521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8295058 = iter 130 74655521 := by
  decide +kernel
/-- Cell 2 at j = 3600: u = 7 + 3600*8 = 28807, B = 16592914, arrivals 94/170. -/
theorem cell2_arrivals :
    iter 94 16592914 = 1 ∧ iter 170 149336225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16592914 ↔ P 149336225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 16592914 = iter 169 149336225 := by
  decide +kernel
/-- Cell 3 at j = 3600: u = 11 + 3600*16 = 57611, B = 33184018, arrivals 190/179. -/
theorem cell3_arrivals :
    iter 190 33184018 = 1 ∧ iter 179 298656161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33184018 ↔ P 298656161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33184018 ≠ iter k 298656161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3600: u = 19 + 3600*32 = 115219, B = 66366226, arrivals 180/134. -/
theorem cell4_arrivals :
    iter 180 66366226 = 1 ∧ iter 134 597296033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66366226 ↔ P 597296033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 179, value 2. -/
theorem cell4_meet : iter 179 66366226 = iter 179 597296033 := by
  decide +kernel
/-- Cell 5 at j = 3600: u = 3 + 3600*64 = 230403, B = 132712210, arrivals 89/111. -/
theorem cell5_arrivals :
    iter 89 132712210 = 1 ∧ iter 111 1194409889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132712210 ↔ P 1194409889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 2. -/
theorem cell5_meet : iter 110 132712210 = iter 110 1194409889 := by
  decide +kernel
/-- Cell 6 at j = 3600: u = 99 + 3600*128 = 460899, B = 265477906, arrivals 147/144. -/
theorem cell6_arrivals :
    iter 147 265477906 = 1 ∧ iter 144 2389301153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265477906 ↔ P 2389301153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 265477906 ≠ iter k 2389301153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3600: u = 35 + 3600*256 = 921635, B = 530861842, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 530861842 = 1 ∧ iter 99 4777756577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530861842 ↔ P 4777756577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53146127. -/
theorem cell7_meet : iter 16 530861842 = iter 16 4777756577 := by
  decide +kernel
/-- Cell 8 at j = 3600: u = 419 + 3600*512 = 1843619, B = 1061924626, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 1061924626 = 1 ∧ iter 114 9557321633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061924626 ↔ P 9557321633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 79734278. -/
theorem cell8_meet : iter 18 1061924626 = iter 18 9557321633 := by
  decide +kernel
/-- Cell 9 at j = 3600: u = 675 + 3600*1024 = 3687075, B = 2123755282, arrivals 115/196. -/
theorem cell9_arrivals :
    iter 115 2123755282 = 1 ∧ iter 196 19113797537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2123755282 ↔ P 19113797537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2123755282 ≠ iter k 19113797537 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3600: u = 163 + 3600*2048 = 7372963, B = 4246826770, arrivals 102/116. -/
theorem cell10_arrivals :
    iter 102 4246826770 = 1 ∧ iter 116 38221440929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4246826770 ↔ P 38221440929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 115, value 2. -/
theorem cell10_meet : iter 115 4246826770 = iter 115 38221440929 := by
  decide +kernel
/-- Cell 11 at j = 3600: u = 1187 + 3600*4096 = 14746787, B = 8494149394, arrivals 141/133. -/
theorem cell11_arrivals :
    iter 141 8494149394 = 1 ∧ iter 133 76447344545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8494149394 ↔ P 76447344545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8494149394 = iter 140 76447344545 := by
  decide +kernel
/-- Cell 12 at j = 3600: u = 7331 + 3600*8192 = 29498531, B = 16991153938, arrivals 291/134. -/
theorem cell12_arrivals :
    iter 291 16991153938 = 1 ∧ iter 134 152920385441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16991153938 ↔ P 152920385441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16991153938 ≠ iter k 152920385441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3600: u = 3235 + 3600*16384 = 58985635, B = 33975725842, arrivals 119/227. -/
theorem cell13_arrivals :
    iter 119 33975725842 = 1 ∧ iter 227 305781532577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33975725842 ↔ P 305781532577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 33975725842 = iter 226 305781532577 := by
  decide +kernel
/-- Cell 14 at j = 3600: u = 11427 + 3600*32768 = 117976227, B = 67954306834, arrivals 201/120. -/
theorem cell14_arrivals :
    iter 201 67954306834 = 1 ∧ iter 120 611588761505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67954306834 ↔ P 611588761505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67954306834 ≠ iter k 611588761505 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3600: u = 27811 + 3600*131072 = 471887011, B = 271806918418, arrivals 222/222. -/
theorem cell16_arrivals :
    iter 222 271806918418 = 1 ∧ iter 222 2446262265761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271806918418 ↔ P 2446262265761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 666488. -/
theorem cell16_meet : iter 128 271806918418 = iter 128 2446262265761 := by
  decide +kernel
/-- Cell 17 at j = 3600: u = 224419 + 3600*262144 = 943942819, B = 543711063826, arrivals 139/296. -/
theorem cell17_arrivals :
    iter 139 543711063826 = 1 ∧ iter 296 4893399574433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543711063826 ↔ P 4893399574433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 543711063826 ≠ iter k 4893399574433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3600: u = 93347 + 3600*524288 = 1887530147, B = 1087217364754, arrivals 213/124. -/
theorem cell18_arrivals :
    iter 213 1087217364754 = 1 ∧ iter 124 9784956282785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087217364754 ↔ P 9784956282785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1087217364754 ≠ iter k 9784956282785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3600: u = 409824419 + 3600*452984832 = 1631155219619, B = 939545406500626, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 939545406500626 = 1 ∧ iter 210 8455908658505633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939545406500626 ↔ P 8455908658505633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 44190546833. -/
theorem cell28_meet : iter 54 939545406500626 = iter 54 8455908658505633 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3600: [3, 6, 9, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 33184018 ≠ iter k 298656161 ∧
    iter k 265477906 ≠ iter k 2389301153 ∧
    iter k 2123755282 ≠ iter k 19113797537 ∧
    iter k 16991153938 ≠ iter k 152920385441 ∧
    iter k 67954306834 ≠ iter k 611588761505 ∧
    iter k 543711063826 ≠ iter k 4893399574433 ∧
    iter k 1087217364754 ≠ iter k 9784956282785 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3600
