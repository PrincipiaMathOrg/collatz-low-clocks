set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2750.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2750, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2750 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2750.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2750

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










/-- Cell 0 at j = 2750: u = 0 + 2750*2 = 5500, B = 3168082, arrivals 101/117. -/
theorem cell0_arrivals :
    iter 101 3168082 = 1 ∧ iter 117 28512737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3168082 ↔ P 28512737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 3168082 = iter 116 28512737 := by
  decide +kernel
/-- Cell 1 at j = 2750: u = 1 + 2750*4 = 11001, B = 6336658, arrivals 102/72. -/
theorem cell1_arrivals :
    iter 102 6336658 = 1 ∧ iter 72 57029921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6336658 ↔ P 57029921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 2. -/
theorem cell1_meet : iter 101 6336658 = iter 101 57029921 := by
  decide +kernel
/-- Cell 2 at j = 2750: u = 7 + 2750*8 = 22007, B = 12676114, arrivals 119/157. -/
theorem cell2_arrivals :
    iter 119 12676114 = 1 ∧ iter 157 114085025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12676114 ↔ P 114085025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 12676114 = iter 156 114085025 := by
  decide +kernel
/-- Cell 3 at j = 2750: u = 11 + 2750*16 = 44011, B = 25350418, arrivals 185/88. -/
theorem cell3_arrivals :
    iter 185 25350418 = 1 ∧ iter 88 228153761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25350418 ↔ P 228153761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25350418 ≠ iter k 228153761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2750: u = 19 + 2750*32 = 88019, B = 50699026, arrivals 75/105. -/
theorem cell4_arrivals :
    iter 75 50699026 = 1 ∧ iter 105 456291233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50699026 ↔ P 456291233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 104, value 2. -/
theorem cell4_meet : iter 104 50699026 = iter 104 456291233 := by
  decide +kernel
/-- Cell 5 at j = 2750: u = 3 + 2750*64 = 176003, B = 101377810, arrivals 76/179. -/
theorem cell5_arrivals :
    iter 76 101377810 = 1 ∧ iter 179 912400289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101377810 ↔ P 912400289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 101377810 ≠ iter k 912400289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2750: u = 99 + 2750*128 = 352099, B = 202809106, arrivals 188/188. -/
theorem cell6_arrivals :
    iter 188 202809106 = 1 ∧ iter 188 1825281953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202809106 ↔ P 1825281953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 49, value 305246. -/
theorem cell6_meet : iter 49 202809106 = iter 49 1825281953 := by
  decide +kernel
/-- Cell 7 at j = 2750: u = 35 + 2750*256 = 704035, B = 405524242, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 405524242 = 1 ∧ iter 108 3649718177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405524242 ↔ P 3649718177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 2140922. -/
theorem cell7_meet : iter 25 405524242 = iter 25 3649718177 := by
  decide +kernel
/-- Cell 8 at j = 2750: u = 419 + 2750*512 = 1408419, B = 811249426, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 811249426 = 1 ∧ iter 93 7301244833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811249426 ↔ P 7301244833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 91368614. -/
theorem cell8_meet : iter 19 811249426 = iter 19 7301244833 := by
  decide +kernel
/-- Cell 9 at j = 2750: u = 675 + 2750*1024 = 2816675, B = 1622404882, arrivals 126/110. -/
theorem cell9_arrivals :
    iter 126 1622404882 = 1 ∧ iter 110 14601643937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1622404882 ↔ P 14601643937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 1622404882 = iter 125 14601643937 := by
  decide +kernel
/-- Cell 10 at j = 2750: u = 163 + 2750*2048 = 5632163, B = 3244125970, arrivals 111/184. -/
theorem cell10_arrivals :
    iter 111 3244125970 = 1 ∧ iter 184 29197133729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3244125970 ↔ P 29197133729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3244125970 ≠ iter k 29197133729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2750: u = 1187 + 2750*4096 = 11265187, B = 6488747794, arrivals 131/131. -/
theorem cell11_arrivals :
    iter 131 6488747794 = 1 ∧ iter 131 58398730145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6488747794 ↔ P 58398730145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 3662300. -/
theorem cell11_meet : iter 52 6488747794 = iter 52 58398730145 := by
  decide +kernel
/-- Cell 12 at j = 2750: u = 7331 + 2750*8192 = 22535331, B = 12980350738, arrivals 186/167. -/
theorem cell12_arrivals :
    iter 186 12980350738 = 1 ∧ iter 167 116823156641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12980350738 ↔ P 116823156641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12980350738 ≠ iter k 116823156641 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2750: u = 3235 + 2750*16384 = 45059235, B = 25954119442, arrivals 141/133. -/
theorem cell13_arrivals :
    iter 141 25954119442 = 1 ∧ iter 133 233587074977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25954119442 ↔ P 233587074977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 140, value 2. -/
theorem cell13_meet : iter 140 25954119442 = iter 140 233587074977 := by
  decide +kernel
/-- Cell 14 at j = 2750: u = 11427 + 2750*32768 = 90123427, B = 51911094034, arrivals 99/161. -/
theorem cell14_arrivals :
    iter 99 51911094034 = 1 ∧ iter 161 467199846305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51911094034 ↔ P 467199846305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 160, value 2. -/
theorem cell14_meet : iter 160 51911094034 = iter 160 467199846305 := by
  decide +kernel
/-- Cell 16 at j = 2750: u = 27811 + 2750*131072 = 360475811, B = 207634067218, arrivals 201/171. -/
theorem cell16_arrivals :
    iter 201 207634067218 = 1 ∧ iter 171 1868706604961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207634067218 ↔ P 1868706604961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 207634067218 = iter 200 1868706604961 := by
  decide +kernel
/-- Cell 17 at j = 2750: u = 224419 + 2750*262144 = 721120419, B = 415365361426, arrivals 102/191. -/
theorem cell17_arrivals :
    iter 102 415365361426 = 1 ∧ iter 191 3738288252833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415365361426 ↔ P 3738288252833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 415365361426 ≠ iter k 3738288252833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2750: u = 93347 + 2750*524288 = 1441885347, B = 830525959954, arrivals 103/173. -/
theorem cell18_arrivals :
    iter 103 830525959954 = 1 ∧ iter 173 7474733639585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830525959954 ↔ P 7474733639585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 172, value 2. -/
theorem cell18_meet : iter 172 830525959954 = iter 172 7474733639585 := by
  decide +kernel
/-- Cell 28 at j = 2750: u = 409824419 + 2750*452984832 = 1246118112419, B = 717764032753426, arrivals 208/224. -/
theorem cell28_arrivals :
    iter 208 717764032753426 = 1 ∧ iter 224 6459876294780833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717764032753426 ↔ P 6459876294780833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 717764032753426 = iter 223 6459876294780833 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2750: [3, 5, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 25350418 ≠ iter k 228153761 ∧
    iter k 101377810 ≠ iter k 912400289 ∧
    iter k 3244125970 ≠ iter k 29197133729 ∧
    iter k 12980350738 ≠ iter k 116823156641 ∧
    iter k 415365361426 ≠ iter k 3738288252833 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2750
