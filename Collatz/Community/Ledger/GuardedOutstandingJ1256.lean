set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1256.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1256, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1256 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1256.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1256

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










/-- Cell 0 at j = 1256: u = 0 + 1256*2 = 2512, B = 1446994, arrivals 138/49. -/
theorem cell0_arrivals :
    iter 138 1446994 = 1 ∧ iter 49 13022945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1446994 ↔ P 13022945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1446994 ≠ iter k 13022945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1256: u = 1 + 1256*4 = 5025, B = 2894482, arrivals 120/104. -/
theorem cell1_arrivals :
    iter 120 2894482 = 1 ∧ iter 104 26050337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2894482 ↔ P 26050337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 2894482 = iter 119 26050337 := by
  decide +kernel
/-- Cell 2 at j = 1256: u = 7 + 1256*8 = 10055, B = 5791762, arrivals 159/140. -/
theorem cell2_arrivals :
    iter 159 5791762 = 1 ∧ iter 140 52125857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5791762 ↔ P 52125857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5791762 ≠ iter k 52125857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1256: u = 11 + 1256*16 = 20107, B = 11581714, arrivals 76/122. -/
theorem cell3_arrivals :
    iter 76 11581714 = 1 ∧ iter 122 104235425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11581714 ↔ P 104235425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 11581714 = iter 121 104235425 := by
  decide +kernel
/-- Cell 4 at j = 1256: u = 19 + 1256*32 = 40211, B = 23161618, arrivals 123/161. -/
theorem cell4_arrivals :
    iter 123 23161618 = 1 ∧ iter 161 208454561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23161618 ↔ P 208454561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 23161618 = iter 160 208454561 := by
  decide +kernel
/-- Cell 5 at j = 1256: u = 3 + 1256*64 = 80387, B = 46302994, arrivals 116/108. -/
theorem cell5_arrivals :
    iter 116 46302994 = 1 ∧ iter 108 416726945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46302994 ↔ P 416726945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 115, value 2. -/
theorem cell5_meet : iter 115 46302994 = iter 115 416726945 := by
  decide +kernel
/-- Cell 6 at j = 1256: u = 99 + 1256*128 = 160867, B = 92659474, arrivals 125/228. -/
theorem cell6_arrivals :
    iter 125 92659474 = 1 ∧ iter 228 833935265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92659474 ↔ P 833935265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 92659474 ≠ iter k 833935265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1256: u = 35 + 1256*256 = 321571, B = 185224978, arrivals 56/56. -/
theorem cell7_arrivals :
    iter 56 185224978 = 1 ∧ iter 56 1667024801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185224978 ↔ P 1667024801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18543413. -/
theorem cell7_meet : iter 16 185224978 = iter 16 1667024801 := by
  decide +kernel
/-- Cell 8 at j = 1256: u = 419 + 1256*512 = 643491, B = 370650898, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 370650898 = 1 ∧ iter 127 3335858081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370650898 ↔ P 3335858081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 27830207. -/
theorem cell8_meet : iter 18 370650898 = iter 18 3335858081 := by
  decide +kernel
/-- Cell 9 at j = 1256: u = 675 + 1256*1024 = 1286819, B = 741207826, arrivals 231/231. -/
theorem cell9_arrivals :
    iter 231 741207826 = 1 ∧ iter 231 6670870433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741207826 ↔ P 6670870433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 23478761. -/
theorem cell9_meet : iter 24 741207826 = iter 24 6670870433 := by
  decide +kernel
/-- Cell 10 at j = 1256: u = 163 + 1256*2048 = 2572451, B = 1481731858, arrivals 110/159. -/
theorem cell10_arrivals :
    iter 110 1481731858 = 1 ∧ iter 159 13335586721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1481731858 ↔ P 13335586721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1481731858 ≠ iter k 13335586721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1256: u = 1187 + 1256*4096 = 5145763, B = 2963959570, arrivals 130/92. -/
theorem cell11_arrivals :
    iter 130 2963959570 = 1 ∧ iter 92 26675636129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2963959570 ↔ P 26675636129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 2963959570 = iter 129 26675636129 := by
  decide +kernel
/-- Cell 12 at j = 1256: u = 7331 + 1256*8192 = 10296483, B = 5930774290, arrivals 131/131. -/
theorem cell12_arrivals :
    iter 131 5930774290 = 1 ∧ iter 131 53376968609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5930774290 ↔ P 53376968609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 116, value 38. -/
theorem cell12_meet : iter 116 5930774290 = iter 116 53376968609 := by
  decide +kernel
/-- Cell 13 at j = 1256: u = 3235 + 1256*16384 = 20581539, B = 11854966546, arrivals 162/197. -/
theorem cell13_arrivals :
    iter 162 11854966546 = 1 ∧ iter 197 106694698913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11854966546 ↔ P 106694698913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11854966546 ≠ iter k 106694698913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1256: u = 11427 + 1256*32768 = 41168035, B = 23712788242, arrivals 160/117. -/
theorem cell14_arrivals :
    iter 160 23712788242 = 1 ∧ iter 117 213415094177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23712788242 ↔ P 213415094177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23712788242 ≠ iter k 213415094177 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1256: u = 27811 + 1256*131072 = 164654243, B = 94840844050, arrivals 97/219. -/
theorem cell16_arrivals :
    iter 97 94840844050 = 1 ∧ iter 219 853567596449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94840844050 ↔ P 853567596449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 94840844050 = iter 218 853567596449 := by
  decide +kernel
/-- Cell 17 at j = 1256: u = 224419 + 1256*262144 = 329477283, B = 189778915090, arrivals 193/239. -/
theorem cell17_arrivals :
    iter 193 189778915090 = 1 ∧ iter 239 1708010235809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189778915090 ↔ P 1708010235809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 189778915090 = iter 238 1708010235809 := by
  decide +kernel
/-- Cell 18 at j = 1256: u = 93347 + 1256*524288 = 658599075, B = 379353067282, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 379353067282 = 1 ∧ iter 137 3414177605537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379353067282 ↔ P 3414177605537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 39, value 29703926. -/
theorem cell18_meet : iter 39 379353067282 = iter 39 3414177605537 := by
  decide +kernel
/-- Cell 28 at j = 1256: u = 409824419 + 1256*452984832 = 569358773411, B = 327950653484818, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 327950653484818 = 1 ∧ iter 245 2951555881363361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327950653484818 ↔ P 2951555881363361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 346667009240. -/
theorem cell28_meet : iter 40 327950653484818 = iter 40 2951555881363361 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1256: [0, 2, 6, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1446994 ≠ iter k 13022945 ∧
    iter k 5791762 ≠ iter k 52125857 ∧
    iter k 92659474 ≠ iter k 833935265 ∧
    iter k 1481731858 ≠ iter k 13335586721 ∧
    iter k 11854966546 ≠ iter k 106694698913 ∧
    iter k 23712788242 ≠ iter k 213415094177 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1256
