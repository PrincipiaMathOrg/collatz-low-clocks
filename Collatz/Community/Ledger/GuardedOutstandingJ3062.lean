set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3062.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3062, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3062 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3062.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3062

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










/-- Cell 0 at j = 3062: u = 0 + 3062*2 = 6124, B = 3527506, arrivals 114/87. -/
theorem cell0_arrivals :
    iter 114 3527506 = 1 ∧ iter 87 31747553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3527506 ↔ P 31747553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3527506 ≠ iter k 31747553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3062: u = 1 + 3062*4 = 12249, B = 7055506, arrivals 99/99. -/
theorem cell1_arrivals :
    iter 99 7055506 = 1 ∧ iter 99 63499553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7055506 ↔ P 63499553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 8840. -/
theorem cell1_meet : iter 35 7055506 = iter 35 63499553 := by
  decide +kernel
/-- Cell 2 at j = 3062: u = 7 + 3062*8 = 24503, B = 14113810, arrivals 116/276. -/
theorem cell2_arrivals :
    iter 116 14113810 = 1 ∧ iter 276 127024289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14113810 ↔ P 127024289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 275, value 2. -/
theorem cell2_meet : iter 275 14113810 = iter 275 127024289 := by
  decide +kernel
/-- Cell 3 at j = 3062: u = 11 + 3062*16 = 49003, B = 28225810, arrivals 90/139. -/
theorem cell3_arrivals :
    iter 90 28225810 = 1 ∧ iter 139 254032289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28225810 ↔ P 254032289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28225810 ≠ iter k 254032289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3062: u = 19 + 3062*32 = 98003, B = 56449810, arrivals 91/118. -/
theorem cell4_arrivals :
    iter 91 56449810 = 1 ∧ iter 118 508048289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56449810 ↔ P 508048289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56449810 ≠ iter k 508048289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3062: u = 3 + 3062*64 = 195971, B = 112879378, arrivals 195/195. -/
theorem cell5_arrivals :
    iter 195 112879378 = 1 ∧ iter 195 1015914401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112879378 ↔ P 1015914401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 1208135. -/
theorem cell5_meet : iter 43 112879378 = iter 43 1015914401 := by
  decide +kernel
/-- Cell 6 at j = 3062: u = 99 + 3062*128 = 392035, B = 225812242, arrivals 120/150. -/
theorem cell6_arrivals :
    iter 120 225812242 = 1 ∧ iter 150 2032310177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225812242 ↔ P 2032310177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 225812242 = iter 149 2032310177 := by
  decide +kernel
/-- Cell 7 at j = 3062: u = 35 + 3062*256 = 783907, B = 451530514, arrivals 197/108. -/
theorem cell7_arrivals :
    iter 197 451530514 = 1 ∧ iter 108 4063774625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451530514 ↔ P 4063774625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 451530514 ≠ iter k 4063774625 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3062: u = 419 + 3062*512 = 1568163, B = 903261970, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 903261970 = 1 ∧ iter 122 8129357729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903261970 ↔ P 8129357729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 48, value 906329. -/
theorem cell8_meet : iter 48 903261970 = iter 48 8129357729 := by
  decide +kernel
/-- Cell 9 at j = 3062: u = 675 + 3062*1024 = 3136163, B = 1806429970, arrivals 145/180. -/
theorem cell9_arrivals :
    iter 145 1806429970 = 1 ∧ iter 180 16257869729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1806429970 ↔ P 16257869729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1806429970 ≠ iter k 16257869729 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3062: u = 163 + 3062*2048 = 6271139, B = 3612176146, arrivals 181/146. -/
theorem cell10_arrivals :
    iter 181 3612176146 = 1 ∧ iter 146 32509585313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3612176146 ↔ P 32509585313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3612176146 ≠ iter k 32509585313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3062: u = 1187 + 3062*4096 = 12543139, B = 7224848146, arrivals 220/220. -/
theorem cell11_arrivals :
    iter 220 7224848146 = 1 ∧ iter 220 65023633313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7224848146 ↔ P 65023633313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 84, value 40871. -/
theorem cell11_meet : iter 84 7224848146 = iter 84 65023633313 := by
  decide +kernel
/-- Cell 12 at j = 3062: u = 7331 + 3062*8192 = 25091235, B = 14452551442, arrivals 126/210. -/
theorem cell12_arrivals :
    iter 126 14452551442 = 1 ∧ iter 210 130072962977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14452551442 ↔ P 130072962977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 14452551442 = iter 209 130072962977 := by
  decide +kernel
/-- Cell 13 at j = 3062: u = 3235 + 3062*16384 = 50171043, B = 28898520850, arrivals 114/138. -/
theorem cell13_arrivals :
    iter 114 28898520850 = 1 ∧ iter 138 260086687649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28898520850 ↔ P 260086687649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 137, value 2. -/
theorem cell13_meet : iter 137 28898520850 = iter 137 260086687649 := by
  decide +kernel
/-- Cell 14 at j = 3062: u = 11427 + 3062*32768 = 100347043, B = 57799896850, arrivals 131/139. -/
theorem cell14_arrivals :
    iter 131 57799896850 = 1 ∧ iter 139 520199071649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57799896850 ↔ P 520199071649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 2. -/
theorem cell14_meet : iter 138 57799896850 = iter 138 520199071649 := by
  decide +kernel
/-- Cell 16 at j = 3062: u = 27811 + 3062*131072 = 401370275, B = 231189278482, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 231189278482 = 1 ∧ iter 149 2080703506337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231189278482 ↔ P 2080703506337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 103099250. -/
theorem cell16_meet : iter 46 231189278482 = iter 46 2080703506337 := by
  decide +kernel
/-- Cell 17 at j = 3062: u = 224419 + 3062*262144 = 802909347, B = 462475783954, arrivals 104/131. -/
theorem cell17_arrivals :
    iter 104 462475783954 = 1 ∧ iter 131 4162282055585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462475783954 ↔ P 4162282055585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 462475783954 ≠ iter k 4162282055585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3062: u = 93347 + 3062*524288 = 1605463203, B = 924746805010, arrivals 135/284. -/
theorem cell18_arrivals :
    iter 135 924746805010 = 1 ∧ iter 284 8322721245089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924746805010 ↔ P 8322721245089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 924746805010 ≠ iter k 8322721245089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3062: u = 409824419 + 3062*452984832 = 1387449380003, B = 799170842881810, arrivals 297/221. -/
theorem cell28_arrivals :
    iter 297 799170842881810 = 1 ∧ iter 221 7192537585936289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 799170842881810 ↔ P 7192537585936289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 296, value 2. -/
theorem cell28_meet : iter 296 799170842881810 = iter 296 7192537585936289 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3062: [0, 3, 4, 7, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3527506 ≠ iter k 31747553 ∧
    iter k 28225810 ≠ iter k 254032289 ∧
    iter k 56449810 ≠ iter k 508048289 ∧
    iter k 451530514 ≠ iter k 4063774625 ∧
    iter k 1806429970 ≠ iter k 16257869729 ∧
    iter k 3612176146 ≠ iter k 32509585313 ∧
    iter k 462475783954 ≠ iter k 4162282055585 ∧
    iter k 924746805010 ≠ iter k 8322721245089 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3062
