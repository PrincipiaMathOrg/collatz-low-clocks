set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 800.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 800, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 800 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 800.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ800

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










/-- Cell 0 at j = 800: u = 0 + 800*2 = 1600, B = 921682, arrivals 107/123. -/
theorem cell0_arrivals :
    iter 107 921682 = 1 ∧ iter 123 8295137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921682 ↔ P 8295137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 921682 = iter 122 8295137 := by
  decide +kernel
/-- Cell 1 at j = 800: u = 1 + 800*4 = 3201, B = 1843858, arrivals 113/132. -/
theorem cell1_arrivals :
    iter 113 1843858 = 1 ∧ iter 132 16594721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1843858 ↔ P 16594721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1843858 ≠ iter k 16594721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 800: u = 7 + 800*8 = 6407, B = 3690514, arrivals 109/133. -/
theorem cell2_arrivals :
    iter 109 3690514 = 1 ∧ iter 133 33214625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3690514 ↔ P 33214625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 3690514 = iter 132 33214625 := by
  decide +kernel
/-- Cell 3 at j = 800: u = 11 + 800*16 = 12811, B = 7379218, arrivals 134/142. -/
theorem cell3_arrivals :
    iter 134 7379218 = 1 ∧ iter 142 66412961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7379218 ↔ P 66412961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 7379218 = iter 141 66412961 := by
  decide +kernel
/-- Cell 4 at j = 800: u = 19 + 800*32 = 25619, B = 14756626, arrivals 116/181. -/
theorem cell4_arrivals :
    iter 116 14756626 = 1 ∧ iter 181 132809633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14756626 ↔ P 132809633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14756626 ≠ iter k 132809633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 800: u = 3 + 800*64 = 51203, B = 29493010, arrivals 98/112. -/
theorem cell5_arrivals :
    iter 98 29493010 = 1 ∧ iter 112 265437089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29493010 ↔ P 265437089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 111, value 2. -/
theorem cell5_meet : iter 111 29493010 = iter 111 265437089 := by
  decide +kernel
/-- Cell 6 at j = 800: u = 99 + 800*128 = 102499, B = 59039506, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 59039506 = 1 ∧ iter 137 531355553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59039506 ↔ P 531355553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 3125. -/
theorem cell6_meet : iter 57 59039506 = iter 57 531355553 := by
  decide +kernel
/-- Cell 7 at j = 800: u = 35 + 800*256 = 204835, B = 117985042, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 117985042 = 1 ∧ iter 92 1061865377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117985042 ↔ P 1061865377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11811827. -/
theorem cell7_meet : iter 16 117985042 = iter 16 1061865377 := by
  decide +kernel
/-- Cell 8 at j = 800: u = 419 + 800*512 = 410019, B = 236171026, arrivals 199/199. -/
theorem cell8_arrivals :
    iter 199 236171026 = 1 ∧ iter 199 2125539233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236171026 ↔ P 2125539233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 17732828. -/
theorem cell8_meet : iter 18 236171026 = iter 18 2125539233 := by
  decide +kernel
/-- Cell 9 at j = 800: u = 675 + 800*1024 = 819875, B = 472248082, arrivals 67/167. -/
theorem cell9_arrivals :
    iter 67 472248082 = 1 ∧ iter 167 4250232737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472248082 ↔ P 4250232737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 472248082 = iter 166 4250232737 := by
  decide +kernel
/-- Cell 10 at j = 800: u = 163 + 800*2048 = 1638563, B = 943812370, arrivals 122/198. -/
theorem cell10_arrivals :
    iter 122 943812370 = 1 ∧ iter 198 8494311329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943812370 ↔ P 8494311329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 943812370 = iter 197 8494311329 := by
  decide +kernel
/-- Cell 11 at j = 800: u = 1187 + 800*4096 = 3277987, B = 1888120594, arrivals 118/142. -/
theorem cell11_arrivals :
    iter 118 1888120594 = 1 ∧ iter 142 16993085345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1888120594 ↔ P 16993085345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 1888120594 = iter 141 16993085345 := by
  decide +kernel
/-- Cell 12 at j = 800: u = 7331 + 800*8192 = 6560931, B = 3779096338, arrivals 162/143. -/
theorem cell12_arrivals :
    iter 162 3779096338 = 1 ∧ iter 143 34011867041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3779096338 ↔ P 34011867041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3779096338 ≠ iter k 34011867041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 800: u = 3235 + 800*16384 = 13110435, B = 7551610642, arrivals 182/293. -/
theorem cell13_arrivals :
    iter 182 7551610642 = 1 ∧ iter 293 67964495777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7551610642 ↔ P 67964495777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7551610642 ≠ iter k 67964495777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 800: u = 11427 + 800*32768 = 26225827, B = 15106076434, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 15106076434 = 1 ∧ iter 137 135954687905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15106076434 ↔ P 135954687905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 270074. -/
theorem cell14_meet : iter 76 15106076434 = iter 76 135954687905 := by
  decide +kernel
/-- Cell 16 at j = 800: u = 27811 + 800*131072 = 104885411, B = 60413996818, arrivals 250/250. -/
theorem cell16_arrivals :
    iter 250 60413996818 = 1 ∧ iter 250 543725971361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60413996818 ↔ P 543725971361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 983134685. -/
theorem cell16_meet : iter 63 60413996818 = iter 63 543725971361 := by
  decide +kernel
/-- Cell 17 at j = 800: u = 224419 + 800*262144 = 209939619, B = 120925220626, arrivals 102/262. -/
theorem cell17_arrivals :
    iter 102 120925220626 = 1 ∧ iter 262 1088326985633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120925220626 ↔ P 1088326985633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 261, value 2. -/
theorem cell17_meet : iter 261 120925220626 = iter 261 1088326985633 := by
  decide +kernel
/-- Cell 18 at j = 800: u = 93347 + 800*524288 = 419523747, B = 241645678354, arrivals 195/160. -/
theorem cell18_arrivals :
    iter 195 241645678354 = 1 ∧ iter 160 2174811105185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241645678354 ↔ P 2174811105185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 241645678354 ≠ iter k 2174811105185 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 800: u = 409824419 + 800*452984832 = 362797690019, B = 208971469451026, arrivals 173/230. -/
theorem cell28_arrivals :
    iter 173 208971469451026 = 1 ∧ iter 230 1880743225059233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208971469451026 ↔ P 1880743225059233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 208971469451026 ≠ iter k 1880743225059233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 800: [1, 4, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1843858 ≠ iter k 16594721 ∧
    iter k 14756626 ≠ iter k 132809633 ∧
    iter k 3779096338 ≠ iter k 34011867041 ∧
    iter k 7551610642 ≠ iter k 67964495777 ∧
    iter k 241645678354 ≠ iter k 2174811105185 ∧
    iter k 208971469451026 ≠ iter k 1880743225059233 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ800
