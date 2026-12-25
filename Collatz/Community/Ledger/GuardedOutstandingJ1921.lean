set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1921.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1921, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1921 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1921.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1921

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










/-- Cell 0 at j = 1921: u = 0 + 1921*2 = 3842, B = 2213074, arrivals 72/183. -/
theorem cell0_arrivals :
    iter 72 2213074 = 1 ∧ iter 183 19917665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2213074 ↔ P 19917665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2213074 ≠ iter k 19917665 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1921: u = 1 + 1921*4 = 7685, B = 4426642, arrivals 81/100. -/
theorem cell1_arrivals :
    iter 81 4426642 = 1 ∧ iter 100 39839777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4426642 ↔ P 39839777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4426642 ≠ iter k 39839777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1921: u = 7 + 1921*8 = 15375, B = 8856082, arrivals 74/166. -/
theorem cell2_arrivals :
    iter 74 8856082 = 1 ∧ iter 166 79704737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8856082 ↔ P 79704737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 8856082 = iter 165 79704737 := by
  decide +kernel
/-- Cell 3 at j = 1921: u = 11 + 1921*16 = 30747, B = 17710354, arrivals 97/102. -/
theorem cell3_arrivals :
    iter 97 17710354 = 1 ∧ iter 102 159393185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17710354 ↔ P 159393185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17710354 ≠ iter k 159393185 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1921: u = 19 + 1921*32 = 61491, B = 35418898, arrivals 76/206. -/
theorem cell4_arrivals :
    iter 76 35418898 = 1 ∧ iter 206 318770081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35418898 ↔ P 318770081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 205, value 2. -/
theorem cell4_meet : iter 205 35418898 = iter 205 318770081 := by
  decide +kernel
/-- Cell 5 at j = 1921: u = 3 + 1921*64 = 122947, B = 70817554, arrivals 85/188. -/
theorem cell5_arrivals :
    iter 85 70817554 = 1 ∧ iter 188 637357985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70817554 ↔ P 637357985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 70817554 ≠ iter k 637357985 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1921: u = 99 + 1921*128 = 245987, B = 141688594, arrivals 100/208. -/
theorem cell6_arrivals :
    iter 100 141688594 = 1 ∧ iter 208 1275197345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141688594 ↔ P 1275197345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 207, value 2. -/
theorem cell6_meet : iter 207 141688594 = iter 207 1275197345 := by
  decide +kernel
/-- Cell 7 at j = 1921: u = 35 + 1921*256 = 491811, B = 283283218, arrivals 190/190. -/
theorem cell7_arrivals :
    iter 190 283283218 = 1 ∧ iter 190 2549548961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283283218 ↔ P 2549548961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 42540464. -/
theorem cell7_meet : iter 17 283283218 = iter 17 2549548961 := by
  decide +kernel
/-- Cell 8 at j = 1921: u = 419 + 1921*512 = 983971, B = 566767378, arrivals 229/229. -/
theorem cell8_arrivals :
    iter 229 566767378 = 1 ∧ iter 229 5100906401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566767378 ↔ P 5100906401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 242367167. -/
theorem cell8_meet : iter 25 566767378 = iter 25 5100906401 := by
  decide +kernel
/-- Cell 9 at j = 1921: u = 675 + 1921*1024 = 1967779, B = 1133440786, arrivals 103/81. -/
theorem cell9_arrivals :
    iter 103 1133440786 = 1 ∧ iter 81 10200967073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1133440786 ↔ P 10200967073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 102, value 2. -/
theorem cell9_meet : iter 102 1133440786 = iter 102 10200967073 := by
  decide +kernel
/-- Cell 10 at j = 1921: u = 163 + 1921*2048 = 3934371, B = 2266197778, arrivals 128/139. -/
theorem cell10_arrivals :
    iter 128 2266197778 = 1 ∧ iter 139 20395780001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2266197778 ↔ P 20395780001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2266197778 ≠ iter k 20395780001 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1921: u = 1187 + 1921*4096 = 7869603, B = 4532891410, arrivals 129/129. -/
theorem cell11_arrivals :
    iter 129 4532891410 = 1 ∧ iter 129 40796022689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4532891410 ↔ P 40796022689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 92, value 902. -/
theorem cell11_meet : iter 92 4532891410 = iter 92 40796022689 := by
  decide +kernel
/-- Cell 12 at j = 1921: u = 7331 + 1921*8192 = 15744163, B = 9068637970, arrivals 176/190. -/
theorem cell12_arrivals :
    iter 176 9068637970 = 1 ∧ iter 190 81617741729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9068637970 ↔ P 81617741729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 9068637970 = iter 189 81617741729 := by
  decide +kernel
/-- Cell 13 at j = 1921: u = 3235 + 1921*16384 = 31476899, B = 18130693906, arrivals 131/131. -/
theorem cell13_arrivals :
    iter 131 18130693906 = 1 ∧ iter 131 163176245153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18130693906 ↔ P 163176245153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 25553900. -/
theorem cell13_meet : iter 38 18130693906 = iter 38 163176245153 := by
  decide +kernel
/-- Cell 14 at j = 1921: u = 11427 + 1921*32768 = 62958755, B = 36264242962, arrivals 170/178. -/
theorem cell14_arrivals :
    iter 170 36264242962 = 1 ∧ iter 178 326378186657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36264242962 ↔ P 326378186657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 36264242962 = iter 177 326378186657 := by
  decide +kernel
/-- Cell 16 at j = 1921: u = 27811 + 1921*131072 = 251817123, B = 145046662930, arrivals 194/194. -/
theorem cell16_arrivals :
    iter 194 145046662930 = 1 ∧ iter 194 1305419966369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145046662930 ↔ P 1305419966369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 166, value 1505. -/
theorem cell16_meet : iter 166 145046662930 = iter 166 1305419966369 := by
  decide +kernel
/-- Cell 17 at j = 1921: u = 224419 + 1921*262144 = 503803043, B = 290190552850, arrivals 116/219. -/
theorem cell17_arrivals :
    iter 116 290190552850 = 1 ∧ iter 219 2611714975649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290190552850 ↔ P 2611714975649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 290190552850 ≠ iter k 2611714975649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1921: u = 93347 + 1921*524288 = 1007250595, B = 580176342802, arrivals 201/136. -/
theorem cell18_arrivals :
    iter 201 580176342802 = 1 ∧ iter 136 5221587085217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580176342802 ↔ P 5221587085217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 580176342802 ≠ iter k 5221587085217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1921: u = 409824419 + 1921*452984832 = 870593686691, B = 501461963534098, arrivals 225/271. -/
theorem cell28_arrivals :
    iter 225 501461963534098 = 1 ∧ iter 271 4513157671806881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501461963534098 ↔ P 4513157671806881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 501461963534098 = iter 270 4513157671806881 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1921: [0, 1, 3, 5, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2213074 ≠ iter k 19917665 ∧
    iter k 4426642 ≠ iter k 39839777 ∧
    iter k 17710354 ≠ iter k 159393185 ∧
    iter k 70817554 ≠ iter k 637357985 ∧
    iter k 2266197778 ≠ iter k 20395780001 ∧
    iter k 290190552850 ≠ iter k 2611714975649 ∧
    iter k 580176342802 ≠ iter k 5221587085217 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1921
