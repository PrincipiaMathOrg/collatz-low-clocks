set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4142.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4142, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4142 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4142.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4142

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










/-- Cell 0 at j = 4142: u = 0 + 4142*2 = 8284, B = 4771666, arrivals 192/127. -/
theorem cell0_arrivals :
    iter 192 4771666 = 1 ∧ iter 127 42944993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4771666 ↔ P 42944993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4771666 ≠ iter k 42944993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4142: u = 1 + 4142*4 = 16569, B = 9543826, arrivals 147/128. -/
theorem cell1_arrivals :
    iter 147 9543826 = 1 ∧ iter 128 85894433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9543826 ↔ P 85894433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9543826 ≠ iter k 85894433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4142: u = 7 + 4142*8 = 33143, B = 19090450, arrivals 148/175. -/
theorem cell2_arrivals :
    iter 148 19090450 = 1 ∧ iter 175 171814049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19090450 ↔ P 171814049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19090450 ≠ iter k 171814049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4142: u = 11 + 4142*16 = 66283, B = 38179090, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 38179090 = 1 ∧ iter 149 343611809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38179090 ↔ P 343611809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 50, value 86195. -/
theorem cell3_meet : iter 50 38179090 = iter 50 343611809 := by
  decide +kernel
/-- Cell 4 at j = 4142: u = 19 + 4142*32 = 132563, B = 76356370, arrivals 150/104. -/
theorem cell4_arrivals :
    iter 150 76356370 = 1 ∧ iter 104 687207329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76356370 ↔ P 687207329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 76356370 = iter 149 687207329 := by
  decide +kernel
/-- Cell 5 at j = 4142: u = 3 + 4142*64 = 265091, B = 152692498, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 152692498 = 1 ∧ iter 178 1374232481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152692498 ↔ P 1374232481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 14510225. -/
theorem cell5_meet : iter 24 152692498 = iter 24 1374232481 := by
  decide +kernel
/-- Cell 6 at j = 4142: u = 99 + 4142*128 = 530275, B = 305438482, arrivals 152/106. -/
theorem cell6_arrivals :
    iter 152 305438482 = 1 ∧ iter 106 2748946337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305438482 ↔ P 2748946337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 305438482 = iter 151 2748946337 := by
  decide +kernel
/-- Cell 7 at j = 4142: u = 35 + 4142*256 = 1060387, B = 610782994, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 610782994 = 1 ∧ iter 161 5497046945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610782994 ↔ P 5497046945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 4836845. -/
theorem cell7_meet : iter 26 610782994 = iter 26 5497046945 := by
  decide +kernel
/-- Cell 8 at j = 4142: u = 419 + 4142*512 = 2121123, B = 1221766930, arrivals 78/78. -/
theorem cell8_arrivals :
    iter 78 1221766930 = 1 ∧ iter 78 10995902369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221766930 ↔ P 10995902369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 137603981. -/
theorem cell8_meet : iter 19 1221766930 = iter 19 10995902369 := by
  decide +kernel
/-- Cell 9 at j = 4142: u = 675 + 4142*1024 = 4242083, B = 2443439890, arrivals 155/247. -/
theorem cell9_arrivals :
    iter 155 2443439890 = 1 ∧ iter 247 21990959009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2443439890 ↔ P 21990959009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 246, value 2. -/
theorem cell9_meet : iter 246 2443439890 = iter 246 21990959009 := by
  decide +kernel
/-- Cell 10 at j = 4142: u = 163 + 4142*2048 = 8482979, B = 4886195986, arrivals 202/202. -/
theorem cell10_arrivals :
    iter 202 4886195986 = 1 ∧ iter 202 43975763873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4886195986 ↔ P 43975763873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 107, value 15761. -/
theorem cell10_meet : iter 107 4886195986 = iter 107 43975763873 := by
  decide +kernel
/-- Cell 11 at j = 4142: u = 1187 + 4142*4096 = 16966819, B = 9772887826, arrivals 157/192. -/
theorem cell11_arrivals :
    iter 157 9772887826 = 1 ∧ iter 192 87955990433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9772887826 ↔ P 87955990433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9772887826 ≠ iter k 87955990433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4142: u = 7331 + 4142*8192 = 33938595, B = 19548630802, arrivals 196/185. -/
theorem cell12_arrivals :
    iter 196 19548630802 = 1 ∧ iter 185 175937677217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19548630802 ↔ P 175937677217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19548630802 ≠ iter k 175937677217 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4142: u = 3235 + 4142*16384 = 67865763, B = 39090679570, arrivals 83/194. -/
theorem cell13_arrivals :
    iter 83 39090679570 = 1 ∧ iter 194 351816116129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39090679570 ↔ P 351816116129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39090679570 ≠ iter k 351816116129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4142: u = 11427 + 4142*32768 = 135736483, B = 78184214290, arrivals 141/195. -/
theorem cell14_arrivals :
    iter 141 78184214290 = 1 ∧ iter 195 703657928609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78184214290 ↔ P 703657928609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 78184214290 = iter 194 703657928609 := by
  decide +kernel
/-- Cell 16 at j = 4142: u = 27811 + 4142*131072 = 542928035, B = 312726548242, arrivals 227/227. -/
theorem cell16_arrivals :
    iter 227 312726548242 = 1 ∧ iter 227 2814538934177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312726548242 ↔ P 2814538934177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 94, value 1259408. -/
theorem cell16_meet : iter 94 312726548242 = iter 94 2814538934177 := by
  decide +kernel
/-- Cell 17 at j = 4142: u = 224419 + 4142*262144 = 1086024867, B = 625550323474, arrivals 101/171. -/
theorem cell17_arrivals :
    iter 101 625550323474 = 1 ∧ iter 171 5629952911265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625550323474 ↔ P 5629952911265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 625550323474 = iter 170 5629952911265 := by
  decide +kernel
/-- Cell 18 at j = 4142: u = 93347 + 4142*524288 = 2171694243, B = 1250895884050, arrivals 256/199. -/
theorem cell18_arrivals :
    iter 256 1250895884050 = 1 ∧ iter 199 11258062956449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1250895884050 ↔ P 11258062956449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1250895884050 ≠ iter k 11258062956449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4142: u = 409824419 + 4142*452984832 = 1876672998563, B = 1080963647172370, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 1080963647172370 = 1 ∧ iter 207 9728672824551329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080963647172370 ↔ P 9728672824551329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 28988807933. -/
theorem cell28_meet : iter 77 1080963647172370 = iter 77 9728672824551329 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4142: [0, 1, 2, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4771666 ≠ iter k 42944993 ∧
    iter k 9543826 ≠ iter k 85894433 ∧
    iter k 19090450 ≠ iter k 171814049 ∧
    iter k 9772887826 ≠ iter k 87955990433 ∧
    iter k 19548630802 ≠ iter k 175937677217 ∧
    iter k 39090679570 ≠ iter k 351816116129 ∧
    iter k 1250895884050 ≠ iter k 11258062956449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4142
