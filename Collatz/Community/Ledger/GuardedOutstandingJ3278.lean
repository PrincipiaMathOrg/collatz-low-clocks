set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3278.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3278, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3278 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3278.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3278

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










/-- Cell 0 at j = 3278: u = 0 + 3278*2 = 6556, B = 3776338, arrivals 76/76. -/
theorem cell0_arrivals :
    iter 76 3776338 = 1 ∧ iter 76 33987041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3776338 ↔ P 33987041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 269147. -/
theorem cell0_meet : iter 26 3776338 = iter 26 33987041 := by
  decide +kernel
/-- Cell 1 at j = 3278: u = 1 + 3278*4 = 13113, B = 7553170, arrivals 161/77. -/
theorem cell1_arrivals :
    iter 161 7553170 = 1 ∧ iter 77 67978529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7553170 ↔ P 67978529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 160, value 2. -/
theorem cell1_meet : iter 160 7553170 = iter 160 67978529 := by
  decide +kernel
/-- Cell 2 at j = 3278: u = 7 + 3278*8 = 26231, B = 15109138, arrivals 78/124. -/
theorem cell2_arrivals :
    iter 78 15109138 = 1 ∧ iter 124 135982241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15109138 ↔ P 135982241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15109138 = iter 123 135982241 := by
  decide +kernel
/-- Cell 3 at j = 3278: u = 11 + 3278*16 = 52459, B = 30216466, arrivals 144/182. -/
theorem cell3_arrivals :
    iter 144 30216466 = 1 ∧ iter 182 271948193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30216466 ↔ P 271948193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 181, value 2. -/
theorem cell3_meet : iter 181 30216466 = iter 181 271948193 := by
  decide +kernel
/-- Cell 4 at j = 3278: u = 19 + 3278*32 = 104915, B = 60431122, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 60431122 = 1 ∧ iter 137 543880097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60431122 ↔ P 543880097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 12791. -/
theorem cell4_meet : iter 55 60431122 = iter 55 543880097 := by
  decide +kernel
/-- Cell 5 at j = 3278: u = 3 + 3278*64 = 209795, B = 120842002, arrivals 222/222. -/
theorem cell5_arrivals :
    iter 222 120842002 = 1 ∧ iter 222 1087578017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120842002 ↔ P 1087578017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 182. -/
theorem cell5_meet : iter 162 120842002 = iter 162 1087578017 := by
  decide +kernel
/-- Cell 6 at j = 3278: u = 99 + 3278*128 = 419683, B = 241737490, arrivals 109/161. -/
theorem cell6_arrivals :
    iter 109 241737490 = 1 ∧ iter 161 2175637409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241737490 ↔ P 2175637409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 241737490 = iter 160 2175637409 := by
  decide +kernel
/-- Cell 7 at j = 3278: u = 35 + 3278*256 = 839203, B = 483381010, arrivals 83/148. -/
theorem cell7_arrivals :
    iter 83 483381010 = 1 ∧ iter 148 4350429089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483381010 ↔ P 4350429089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 483381010 ≠ iter k 4350429089 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3278: u = 419 + 3278*512 = 1678755, B = 966962962, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 966962962 = 1 ∧ iter 141 8702666657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966962962 ↔ P 8702666657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 108906167. -/
theorem cell8_meet : iter 19 966962962 = iter 19 8702666657 := by
  decide +kernel
/-- Cell 9 at j = 3278: u = 675 + 3278*1024 = 3357347, B = 1933831954, arrivals 169/234. -/
theorem cell9_arrivals :
    iter 169 1933831954 = 1 ∧ iter 234 17404487585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1933831954 ↔ P 17404487585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1933831954 ≠ iter k 17404487585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3278: u = 163 + 3278*2048 = 6713507, B = 3866980114, arrivals 86/235. -/
theorem cell10_arrivals :
    iter 86 3866980114 = 1 ∧ iter 235 34802821025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3866980114 ↔ P 34802821025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3866980114 ≠ iter k 34802821025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3278: u = 1187 + 3278*4096 = 13427875, B = 7734456082, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 7734456082 = 1 ∧ iter 171 69610104737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7734456082 ↔ P 69610104737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 1211240. -/
theorem cell11_meet : iter 38 7734456082 = iter 38 69610104737 := by
  decide +kernel
/-- Cell 12 at j = 3278: u = 7331 + 3278*8192 = 26860707, B = 15471767314, arrivals 88/153. -/
theorem cell12_arrivals :
    iter 88 15471767314 = 1 ∧ iter 153 139245905825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15471767314 ↔ P 139245905825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15471767314 ≠ iter k 139245905825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3278: u = 3235 + 3278*16384 = 53709987, B = 30936952594, arrivals 276/230. -/
theorem cell13_arrivals :
    iter 276 30936952594 = 1 ∧ iter 230 278432573345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30936952594 ↔ P 278432573345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 275, value 2. -/
theorem cell13_meet : iter 275 30936952594 = iter 275 278432573345 := by
  decide +kernel
/-- Cell 14 at j = 3278: u = 11427 + 3278*32768 = 107424931, B = 61876760338, arrivals 155/296. -/
theorem cell14_arrivals :
    iter 155 61876760338 = 1 ∧ iter 296 556890843041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61876760338 ↔ P 556890843041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61876760338 ≠ iter k 556890843041 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3278: u = 27811 + 3278*131072 = 429681827, B = 247496732434, arrivals 195/317. -/
theorem cell16_arrivals :
    iter 195 247496732434 = 1 ∧ iter 317 2227470591905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247496732434 ↔ P 2227470591905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 316, value 2. -/
theorem cell16_meet : iter 316 247496732434 = iter 316 2227470591905 := by
  decide +kernel
/-- Cell 17 at j = 3278: u = 224419 + 3278*262144 = 859532451, B = 495090691858, arrivals 242/234. -/
theorem cell17_arrivals :
    iter 242 495090691858 = 1 ∧ iter 234 4455816226721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495090691858 ↔ P 4455816226721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 495090691858 = iter 241 4455816226721 := by
  decide +kernel
/-- Cell 18 at j = 3278: u = 93347 + 3278*524288 = 1718709411, B = 989976620818, arrivals 189/189. -/
theorem cell18_arrivals :
    iter 189 989976620818 = 1 ∧ iter 189 8909789587361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989976620818 ↔ P 8909789587361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 220740869. -/
theorem cell18_meet : iter 47 989976620818 = iter 47 8909789587361 := by
  decide +kernel
/-- Cell 28 at j = 3278: u = 409824419 + 3278*452984832 = 1485294103715, B = 855529403739922, arrivals 240/240. -/
theorem cell28_arrivals :
    iter 240 855529403739922 = 1 ∧ iter 240 7699764633659297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855529403739922 ↔ P 7699764633659297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 130, value 719408. -/
theorem cell28_meet : iter 130 855529403739922 = iter 130 7699764633659297 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3278: [7, 9, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 483381010 ≠ iter k 4350429089 ∧
    iter k 1933831954 ≠ iter k 17404487585 ∧
    iter k 3866980114 ≠ iter k 34802821025 ∧
    iter k 15471767314 ≠ iter k 139245905825 ∧
    iter k 61876760338 ≠ iter k 556890843041 :=
  ⟨cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3278
