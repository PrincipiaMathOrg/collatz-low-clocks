set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1956.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1956, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1956 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1956.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1956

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










/-- Cell 0 at j = 1956: u = 0 + 1956*2 = 3912, B = 2253394, arrivals 91/259. -/
theorem cell0_arrivals :
    iter 91 2253394 = 1 ∧ iter 259 20280545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2253394 ↔ P 20280545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 258, value 2. -/
theorem cell0_meet : iter 258 2253394 = iter 258 20280545 := by
  decide +kernel
/-- Cell 1 at j = 1956: u = 1 + 1956*4 = 7825, B = 4507282, arrivals 62/65. -/
theorem cell1_arrivals :
    iter 62 4507282 = 1 ∧ iter 65 40565537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4507282 ↔ P 40565537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4507282 ≠ iter k 40565537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1956: u = 7 + 1956*8 = 15655, B = 9017362, arrivals 82/139. -/
theorem cell2_arrivals :
    iter 82 9017362 = 1 ∧ iter 139 81156257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9017362 ↔ P 81156257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9017362 ≠ iter k 81156257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1956: u = 11 + 1956*16 = 31307, B = 18032914, arrivals 186/94. -/
theorem cell3_arrivals :
    iter 186 18032914 = 1 ∧ iter 94 162296225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18032914 ↔ P 162296225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 18032914 = iter 185 162296225 := by
  decide +kernel
/-- Cell 4 at j = 1956: u = 19 + 1956*32 = 62611, B = 36064018, arrivals 187/111. -/
theorem cell4_arrivals :
    iter 187 36064018 = 1 ∧ iter 111 324576161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36064018 ↔ P 324576161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 186, value 2. -/
theorem cell4_meet : iter 186 36064018 = iter 186 324576161 := by
  decide +kernel
/-- Cell 5 at j = 1956: u = 3 + 1956*64 = 125187, B = 72107794, arrivals 112/131. -/
theorem cell5_arrivals :
    iter 112 72107794 = 1 ∧ iter 131 648970145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72107794 ↔ P 648970145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72107794 ≠ iter k 648970145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1956: u = 99 + 1956*128 = 250467, B = 144269074, arrivals 216/178. -/
theorem cell6_arrivals :
    iter 216 144269074 = 1 ∧ iter 178 1298421665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144269074 ↔ P 1298421665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 215, value 2. -/
theorem cell6_meet : iter 215 144269074 = iter 215 1298421665 := by
  decide +kernel
/-- Cell 7 at j = 1956: u = 35 + 1956*256 = 500771, B = 288444178, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 288444178 = 1 ∧ iter 98 2595997601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288444178 ↔ P 2595997601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28876988. -/
theorem cell7_meet : iter 16 288444178 = iter 16 2595997601 := by
  decide +kernel
/-- Cell 8 at j = 1956: u = 419 + 1956*512 = 1001891, B = 577089298, arrivals 218/180. -/
theorem cell8_arrivals :
    iter 218 577089298 = 1 ∧ iter 180 5193803681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577089298 ↔ P 5193803681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 217, value 2. -/
theorem cell8_meet : iter 217 577089298 = iter 217 5193803681 := by
  decide +kernel
/-- Cell 9 at j = 1956: u = 675 + 1956*1024 = 2003619, B = 1154084626, arrivals 146/192. -/
theorem cell9_arrivals :
    iter 146 1154084626 = 1 ∧ iter 192 10386761633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154084626 ↔ P 10386761633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 191, value 2. -/
theorem cell9_meet : iter 191 1154084626 = iter 191 10386761633 := by
  decide +kernel
/-- Cell 10 at j = 1956: u = 163 + 1956*2048 = 4006051, B = 2307485458, arrivals 101/174. -/
theorem cell10_arrivals :
    iter 101 2307485458 = 1 ∧ iter 174 20767369121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2307485458 ↔ P 20767369121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2307485458 ≠ iter k 20767369121 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1956: u = 1187 + 1956*4096 = 8012963, B = 4615466770, arrivals 148/148. -/
theorem cell11_arrivals :
    iter 148 4615466770 = 1 ∧ iter 148 41539200929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4615466770 ↔ P 41539200929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 73100576. -/
theorem cell11_meet : iter 25 4615466770 = iter 25 41539200929 := by
  decide +kernel
/-- Cell 12 at j = 1956: u = 7331 + 1956*8192 = 16030883, B = 9233788690, arrivals 176/157. -/
theorem cell12_arrivals :
    iter 176 9233788690 = 1 ∧ iter 157 83104098209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9233788690 ↔ P 83104098209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9233788690 ≠ iter k 83104098209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1956: u = 3235 + 1956*16384 = 32050339, B = 18460995346, arrivals 142/139. -/
theorem cell13_arrivals :
    iter 142 18460995346 = 1 ∧ iter 139 166148958113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18460995346 ↔ P 166148958113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18460995346 ≠ iter k 166148958113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1956: u = 11427 + 1956*32768 = 64105635, B = 36924845842, arrivals 159/159. -/
theorem cell14_arrivals :
    iter 159 36924845842 = 1 ∧ iter 159 332323612577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36924845842 ↔ P 332323612577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 98, value 250958. -/
theorem cell14_meet : iter 98 36924845842 = iter 98 332323612577 := by
  decide +kernel
/-- Cell 16 at j = 1956: u = 27811 + 1956*131072 = 256404643, B = 147689074450, arrivals 226/188. -/
theorem cell16_arrivals :
    iter 226 147689074450 = 1 ∧ iter 188 1329201670049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147689074450 ↔ P 1329201670049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 225, value 2. -/
theorem cell16_meet : iter 225 147689074450 = iter 225 1329201670049 := by
  decide +kernel
/-- Cell 17 at j = 1956: u = 224419 + 1956*262144 = 512978083, B = 295475375890, arrivals 154/200. -/
theorem cell17_arrivals :
    iter 154 295475375890 = 1 ∧ iter 200 2659278383009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295475375890 ↔ P 2659278383009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 295475375890 = iter 199 2659278383009 := by
  decide +kernel
/-- Cell 18 at j = 1956: u = 93347 + 1956*524288 = 1025600675, B = 590745988882, arrivals 109/220. -/
theorem cell18_arrivals :
    iter 109 590745988882 = 1 ∧ iter 220 5316713899937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590745988882 ↔ P 5316713899937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 590745988882 ≠ iter k 5316713899937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1956: u = 409824419 + 1956*452984832 = 886448155811, B = 510594137747218, arrivals 187/214. -/
theorem cell28_arrivals :
    iter 187 510594137747218 = 1 ∧ iter 214 4595347239724961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510594137747218 ↔ P 4595347239724961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 510594137747218 ≠ iter k 4595347239724961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1956: [1, 2, 5, 10, 12, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4507282 ≠ iter k 40565537 ∧
    iter k 9017362 ≠ iter k 81156257 ∧
    iter k 72107794 ≠ iter k 648970145 ∧
    iter k 2307485458 ≠ iter k 20767369121 ∧
    iter k 9233788690 ≠ iter k 83104098209 ∧
    iter k 18460995346 ≠ iter k 166148958113 ∧
    iter k 590745988882 ≠ iter k 5316713899937 ∧
    iter k 510594137747218 ≠ iter k 4595347239724961 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1956
