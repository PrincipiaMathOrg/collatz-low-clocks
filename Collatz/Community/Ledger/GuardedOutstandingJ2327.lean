set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2327.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2327, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2327 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2327.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2327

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










/-- Cell 0 at j = 2327: u = 0 + 2327*2 = 4654, B = 2680786, arrivals 123/123. -/
theorem cell0_arrivals :
    iter 123 2680786 = 1 ∧ iter 123 24127073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2680786 ↔ P 24127073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 80606. -/
theorem cell0_meet : iter 32 2680786 = iter 32 24127073 := by
  decide +kernel
/-- Cell 1 at j = 2327: u = 1 + 2327*4 = 9309, B = 5362066, arrivals 78/170. -/
theorem cell1_arrivals :
    iter 78 5362066 = 1 ∧ iter 170 48258593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5362066 ↔ P 48258593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 5362066 = iter 169 48258593 := by
  decide +kernel
/-- Cell 2 at j = 2327: u = 7 + 2327*8 = 18623, B = 10726930, arrivals 82/152. -/
theorem cell2_arrivals :
    iter 82 10726930 = 1 ∧ iter 152 96542369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10726930 ↔ P 96542369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 10726930 = iter 151 96542369 := by
  decide +kernel
/-- Cell 3 at j = 2327: u = 11 + 2327*16 = 37243, B = 21452050, arrivals 118/118. -/
theorem cell3_arrivals :
    iter 118 21452050 = 1 ∧ iter 118 193068449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21452050 ↔ P 193068449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 106, value 416. -/
theorem cell3_meet : iter 106 21452050 = iter 106 193068449 := by
  decide +kernel
/-- Cell 4 at j = 2327: u = 19 + 2327*32 = 74483, B = 42902290, arrivals 173/127. -/
theorem cell4_arrivals :
    iter 173 42902290 = 1 ∧ iter 127 386120609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42902290 ↔ P 386120609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 172, value 2. -/
theorem cell4_meet : iter 172 42902290 = iter 172 386120609 := by
  decide +kernel
/-- Cell 5 at j = 2327: u = 3 + 2327*64 = 148931, B = 85784338, arrivals 174/101. -/
theorem cell5_arrivals :
    iter 174 85784338 = 1 ∧ iter 101 772059041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85784338 ↔ P 772059041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85784338 ≠ iter k 772059041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2327: u = 99 + 2327*128 = 297955, B = 171622162, arrivals 110/86. -/
theorem cell6_arrivals :
    iter 110 171622162 = 1 ∧ iter 86 1544599457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171622162 ↔ P 1544599457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 2. -/
theorem cell6_meet : iter 109 171622162 = iter 109 1544599457 := by
  decide +kernel
/-- Cell 7 at j = 2327: u = 35 + 2327*256 = 595747, B = 343150354, arrivals 130/157. -/
theorem cell7_arrivals :
    iter 130 343150354 = 1 ∧ iter 157 3088353185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343150354 ↔ P 3088353185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 343150354 ≠ iter k 3088353185 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2327: u = 419 + 2327*512 = 1191843, B = 686501650, arrivals 196/123. -/
theorem cell8_arrivals :
    iter 196 686501650 = 1 ∧ iter 123 6178514849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686501650 ↔ P 6178514849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 686501650 ≠ iter k 6178514849 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2327: u = 675 + 2327*1024 = 2383523, B = 1372909330, arrivals 159/159. -/
theorem cell9_arrivals :
    iter 159 1372909330 = 1 ∧ iter 159 12356183969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1372909330 ↔ P 12356183969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 46440398. -/
theorem cell9_meet : iter 35 1372909330 = iter 35 12356183969 := by
  decide +kernel
/-- Cell 10 at j = 2327: u = 163 + 2327*2048 = 4765859, B = 2745134866, arrivals 122/179. -/
theorem cell10_arrivals :
    iter 122 2745134866 = 1 ∧ iter 179 24706213793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2745134866 ↔ P 24706213793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2745134866 ≠ iter k 24706213793 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2327: u = 1187 + 2327*4096 = 9532579, B = 5490765586, arrivals 153/188. -/
theorem cell11_arrivals :
    iter 153 5490765586 = 1 ∧ iter 188 49416890273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5490765586 ↔ P 49416890273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5490765586 ≠ iter k 49416890273 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2327: u = 7331 + 2327*8192 = 19070115, B = 10984386322, arrivals 189/330. -/
theorem cell12_arrivals :
    iter 189 10984386322 = 1 ∧ iter 330 98859476897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10984386322 ↔ P 98859476897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10984386322 ≠ iter k 98859476897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2327: u = 3235 + 2327*16384 = 38128803, B = 21962190610, arrivals 182/228. -/
theorem cell13_arrivals :
    iter 182 21962190610 = 1 ∧ iter 228 197659715489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21962190610 ↔ P 197659715489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 227, value 2. -/
theorem cell13_meet : iter 227 21962190610 = iter 227 197659715489 := by
  decide +kernel
/-- Cell 14 at j = 2327: u = 11427 + 2327*32768 = 76262563, B = 43927236370, arrivals 129/129. -/
theorem cell14_arrivals :
    iter 129 43927236370 = 1 ∧ iter 129 395345127329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43927236370 ↔ P 395345127329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 4132145. -/
theorem cell14_meet : iter 53 43927236370 = iter 53 395345127329 := by
  decide +kernel
/-- Cell 16 at j = 2327: u = 27811 + 2327*131072 = 305032355, B = 175698636562, arrivals 139/147. -/
theorem cell16_arrivals :
    iter 139 175698636562 = 1 ∧ iter 147 1581287729057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175698636562 ↔ P 1581287729057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 2. -/
theorem cell16_meet : iter 146 175698636562 = iter 146 1581287729057 := by
  decide +kernel
/-- Cell 17 at j = 2327: u = 224419 + 2327*262144 = 610233507, B = 351494500114, arrivals 194/232. -/
theorem cell17_arrivals :
    iter 194 351494500114 = 1 ∧ iter 232 3163450501025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351494500114 ↔ P 3163450501025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 231, value 2. -/
theorem cell17_meet : iter 231 351494500114 = iter 231 3163450501025 := by
  decide +kernel
/-- Cell 18 at j = 2327: u = 93347 + 2327*524288 = 1220111523, B = 702784237330, arrivals 103/195. -/
theorem cell18_arrivals :
    iter 103 702784237330 = 1 ∧ iter 195 6325058135969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702784237330 ↔ P 6325058135969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 702784237330 = iter 194 6325058135969 := by
  decide +kernel
/-- Cell 28 at j = 2327: u = 409824419 + 2327*452984832 = 1054505528483, B = 607395184406290, arrivals 276/276. -/
theorem cell28_arrivals :
    iter 276 607395184406290 = 1 ∧ iter 276 5466556659656609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607395184406290 ↔ P 5466556659656609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 95119943726. -/
theorem cell28_meet : iter 38 607395184406290 = iter 38 5466556659656609 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2327: [5, 7, 8, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 85784338 ≠ iter k 772059041 ∧
    iter k 343150354 ≠ iter k 3088353185 ∧
    iter k 686501650 ≠ iter k 6178514849 ∧
    iter k 2745134866 ≠ iter k 24706213793 ∧
    iter k 5490765586 ≠ iter k 49416890273 ∧
    iter k 10984386322 ≠ iter k 98859476897 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2327
