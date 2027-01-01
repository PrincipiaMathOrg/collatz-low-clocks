set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3000.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3000, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3000 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3000.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3000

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










/-- Cell 0 at j = 3000: u = 0 + 3000*2 = 6000, B = 3456082, arrivals 71/163. -/
theorem cell0_arrivals :
    iter 71 3456082 = 1 ∧ iter 163 31104737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3456082 ↔ P 31104737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3456082 = iter 162 31104737 := by
  decide +kernel
/-- Cell 1 at j = 3000: u = 1 + 3000*4 = 12001, B = 6912658, arrivals 145/145. -/
theorem cell1_arrivals :
    iter 145 6912658 = 1 ∧ iter 145 62213921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6912658 ↔ P 62213921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 875873. -/
theorem cell1_meet : iter 22 6912658 = iter 22 62213921 := by
  decide +kernel
/-- Cell 2 at j = 3000: u = 7 + 3000*8 = 24007, B = 13828114, arrivals 127/122. -/
theorem cell2_arrivals :
    iter 127 13828114 = 1 ∧ iter 122 124453025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13828114 ↔ P 124453025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13828114 ≠ iter k 124453025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3000: u = 11 + 3000*16 = 48011, B = 27654418, arrivals 296/296. -/
theorem cell3_arrivals :
    iter 296 27654418 = 1 ∧ iter 296 248889761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27654418 ↔ P 248889761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 1081289. -/
theorem cell3_meet : iter 76 27654418 = iter 76 248889761 := by
  decide +kernel
/-- Cell 4 at j = 3000: u = 19 + 3000*32 = 96019, B = 55307026, arrivals 72/102. -/
theorem cell4_arrivals :
    iter 72 55307026 = 1 ∧ iter 102 497763233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55307026 ↔ P 497763233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 101, value 2. -/
theorem cell4_meet : iter 101 55307026 = iter 101 497763233 := by
  decide +kernel
/-- Cell 5 at j = 3000: u = 3 + 3000*64 = 192003, B = 110593810, arrivals 125/168. -/
theorem cell5_arrivals :
    iter 125 110593810 = 1 ∧ iter 168 995344289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110593810 ↔ P 995344289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 110593810 ≠ iter k 995344289 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3000: u = 99 + 3000*128 = 384099, B = 221241106, arrivals 261/261. -/
theorem cell6_arrivals :
    iter 261 221241106 = 1 ∧ iter 261 1991169953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221241106 ↔ P 1991169953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 26608925. -/
theorem cell6_meet : iter 30 221241106 = iter 30 1991169953 := by
  decide +kernel
/-- Cell 7 at j = 3000: u = 35 + 3000*256 = 768035, B = 442388242, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 442388242 = 1 ∧ iter 151 3981494177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442388242 ↔ P 3981494177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44288777. -/
theorem cell7_meet : iter 16 442388242 = iter 16 3981494177 := by
  decide +kernel
/-- Cell 8 at j = 3000: u = 419 + 3000*512 = 1536419, B = 884977426, arrivals 79/79. -/
theorem cell8_arrivals :
    iter 79 884977426 = 1 ∧ iter 79 7964796833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884977426 ↔ P 7964796833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 66448253. -/
theorem cell8_meet : iter 18 884977426 = iter 18 7964796833 := by
  decide +kernel
/-- Cell 9 at j = 3000: u = 675 + 3000*1024 = 3072675, B = 1769860882, arrivals 172/107. -/
theorem cell9_arrivals :
    iter 172 1769860882 = 1 ∧ iter 107 15928747937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1769860882 ↔ P 15928747937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1769860882 ≠ iter k 15928747937 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3000: u = 163 + 3000*2048 = 6144163, B = 3539037970, arrivals 81/181. -/
theorem cell10_arrivals :
    iter 81 3539037970 = 1 ∧ iter 181 31851341729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3539037970 ↔ P 31851341729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3539037970 = iter 180 31851341729 := by
  decide +kernel
/-- Cell 11 at j = 3000: u = 1187 + 3000*4096 = 12289187, B = 7078571794, arrivals 239/174. -/
theorem cell11_arrivals :
    iter 239 7078571794 = 1 ∧ iter 174 63707146145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7078571794 ↔ P 63707146145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7078571794 ≠ iter k 63707146145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3000: u = 7331 + 3000*8192 = 24583331, B = 14159998738, arrivals 83/267. -/
theorem cell12_arrivals :
    iter 83 14159998738 = 1 ∧ iter 267 127439988641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14159998738 ↔ P 127439988641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 266, value 2. -/
theorem cell12_meet : iter 266 14159998738 = iter 266 127439988641 := by
  decide +kernel
/-- Cell 13 at j = 3000: u = 3235 + 3000*16384 = 49155235, B = 28313415442, arrivals 176/157. -/
theorem cell13_arrivals :
    iter 176 28313415442 = 1 ∧ iter 157 254820738977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28313415442 ↔ P 254820738977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28313415442 ≠ iter k 254820738977 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3000: u = 11427 + 3000*32768 = 98315427, B = 56629686034, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 56629686034 = 1 ∧ iter 204 509667174305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56629686034 ↔ P 509667174305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 53, value 5327039. -/
theorem cell14_meet : iter 53 56629686034 = iter 53 509667174305 := by
  decide +kernel
/-- Cell 16 at j = 3000: u = 27811 + 3000*131072 = 393243811, B = 226508435218, arrivals 87/136. -/
theorem cell16_arrivals :
    iter 87 226508435218 = 1 ∧ iter 136 2038575916961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226508435218 ↔ P 2038575916961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 226508435218 ≠ iter k 2038575916961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3000: u = 224419 + 3000*262144 = 786656419, B = 453114097426, arrivals 137/172. -/
theorem cell17_arrivals :
    iter 137 453114097426 = 1 ∧ iter 172 4078026876833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453114097426 ↔ P 4078026876833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 453114097426 ≠ iter k 4078026876833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3000: u = 93347 + 3000*524288 = 1572957347, B = 906023431954, arrivals 181/222. -/
theorem cell18_arrivals :
    iter 181 906023431954 = 1 ∧ iter 222 8154210887585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906023431954 ↔ P 8154210887585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 906023431954 ≠ iter k 8154210887585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3000: u = 409824419 + 3000*452984832 = 1359364320419, B = 782993848561426, arrivals 243/278. -/
theorem cell28_arrivals :
    iter 243 782993848561426 = 1 ∧ iter 278 7046944637052833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782993848561426 ↔ P 7046944637052833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 782993848561426 ≠ iter k 7046944637052833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3000: [2, 5, 9, 11, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13828114 ≠ iter k 124453025 ∧
    iter k 110593810 ≠ iter k 995344289 ∧
    iter k 1769860882 ≠ iter k 15928747937 ∧
    iter k 7078571794 ≠ iter k 63707146145 ∧
    iter k 28313415442 ≠ iter k 254820738977 ∧
    iter k 226508435218 ≠ iter k 2038575916961 ∧
    iter k 453114097426 ≠ iter k 4078026876833 ∧
    iter k 906023431954 ≠ iter k 8154210887585 ∧
    iter k 782993848561426 ≠ iter k 7046944637052833 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3000
