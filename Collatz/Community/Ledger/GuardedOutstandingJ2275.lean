set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2275.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2275, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2275 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2275.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2275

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










/-- Cell 0 at j = 2275: u = 0 + 2275*2 = 4550, B = 2620882, arrivals 96/188. -/
theorem cell0_arrivals :
    iter 96 2620882 = 1 ∧ iter 188 23587937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2620882 ↔ P 23587937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 187, value 2. -/
theorem cell0_meet : iter 187 2620882 = iter 187 23587937 := by
  decide +kernel
/-- Cell 1 at j = 2275: u = 1 + 2275*4 = 9101, B = 5242258, arrivals 116/116. -/
theorem cell1_arrivals :
    iter 116 5242258 = 1 ∧ iter 116 47180321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5242258 ↔ P 47180321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 295211. -/
theorem cell1_meet : iter 20 5242258 = iter 20 47180321 := by
  decide +kernel
/-- Cell 2 at j = 2275: u = 7 + 2275*8 = 18207, B = 10487314, arrivals 52/144. -/
theorem cell2_arrivals :
    iter 52 10487314 = 1 ∧ iter 144 94385825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10487314 ↔ P 94385825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 143, value 2. -/
theorem cell2_meet : iter 143 10487314 = iter 143 94385825 := by
  decide +kernel
/-- Cell 3 at j = 2275: u = 11 + 2275*16 = 36411, B = 20972818, arrivals 126/164. -/
theorem cell3_arrivals :
    iter 126 20972818 = 1 ∧ iter 164 188755361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20972818 ↔ P 188755361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 20972818 = iter 163 188755361 := by
  decide +kernel
/-- Cell 4 at j = 2275: u = 19 + 2275*32 = 72819, B = 41943826, arrivals 165/165. -/
theorem cell4_arrivals :
    iter 165 41943826 = 1 ∧ iter 165 377494433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41943826 ↔ P 377494433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 66, value 3161. -/
theorem cell4_meet : iter 66 41943826 = iter 66 377494433 := by
  decide +kernel
/-- Cell 5 at j = 2275: u = 3 + 2275*64 = 145603, B = 83867410, arrivals 63/120. -/
theorem cell5_arrivals :
    iter 63 83867410 = 1 ∧ iter 120 754806689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83867410 ↔ P 754806689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 83867410 ≠ iter k 754806689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2275: u = 99 + 2275*128 = 291299, B = 167788306, arrivals 91/121. -/
theorem cell6_arrivals :
    iter 91 167788306 = 1 ∧ iter 121 1510094753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167788306 ↔ P 1510094753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 120, value 2. -/
theorem cell6_meet : iter 120 167788306 = iter 120 1510094753 := by
  decide +kernel
/-- Cell 7 at j = 2275: u = 35 + 2275*256 = 582435, B = 335482642, arrivals 195/195. -/
theorem cell7_arrivals :
    iter 195 335482642 = 1 ∧ iter 195 3019343777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335482642 ↔ P 3019343777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 69, value 9479. -/
theorem cell7_meet : iter 69 335482642 = iter 69 3019343777 := by
  decide +kernel
/-- Cell 8 at j = 2275: u = 419 + 2275*512 = 1165219, B = 671166226, arrivals 196/169. -/
theorem cell8_arrivals :
    iter 196 671166226 = 1 ∧ iter 169 6040496033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671166226 ↔ P 6040496033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 671166226 ≠ iter k 6040496033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2275: u = 675 + 2275*1024 = 2330275, B = 1342238482, arrivals 143/197. -/
theorem cell9_arrivals :
    iter 143 1342238482 = 1 ∧ iter 197 12080146337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1342238482 ↔ P 12080146337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 196, value 2. -/
theorem cell9_meet : iter 196 1342238482 = iter 196 12080146337 := by
  decide +kernel
/-- Cell 10 at j = 2275: u = 163 + 2275*2048 = 4659363, B = 2683793170, arrivals 198/152. -/
theorem cell10_arrivals :
    iter 198 2683793170 = 1 ∧ iter 152 24154138529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2683793170 ↔ P 24154138529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 2683793170 = iter 197 24154138529 := by
  decide +kernel
/-- Cell 11 at j = 2275: u = 1187 + 2275*4096 = 9319587, B = 5368082194, arrivals 218/218. -/
theorem cell11_arrivals :
    iter 218 5368082194 = 1 ∧ iter 218 48312739745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5368082194 ↔ P 48312739745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 152, value 47. -/
theorem cell11_meet : iter 152 5368082194 = iter 152 48312739745 := by
  decide +kernel
/-- Cell 12 at j = 2275: u = 7331 + 2275*8192 = 18644131, B = 10739019538, arrivals 143/219. -/
theorem cell12_arrivals :
    iter 143 10739019538 = 1 ∧ iter 219 96651175841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10739019538 ↔ P 96651175841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 10739019538 = iter 218 96651175841 := by
  decide +kernel
/-- Cell 13 at j = 2275: u = 3235 + 2275*16384 = 37276835, B = 21471457042, arrivals 136/220. -/
theorem cell13_arrivals :
    iter 136 21471457042 = 1 ∧ iter 220 193243113377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21471457042 ↔ P 193243113377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 21471457042 = iter 219 193243113377 := by
  decide +kernel
/-- Cell 14 at j = 2275: u = 11427 + 2275*32768 = 74558627, B = 42945769234, arrivals 259/221. -/
theorem cell14_arrivals :
    iter 259 42945769234 = 1 ∧ iter 221 386511923105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42945769234 ↔ P 386511923105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 258, value 2. -/
theorem cell14_meet : iter 258 42945769234 = iter 258 386511923105 := by
  decide +kernel
/-- Cell 16 at j = 2275: u = 27811 + 2275*131072 = 298216611, B = 171772768018, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 171772768018 = 1 ∧ iter 139 1545954912161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171772768018 ↔ P 1545954912161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 510106376. -/
theorem cell16_meet : iter 29 171772768018 = iter 29 1545954912161 := by
  decide +kernel
/-- Cell 17 at j = 2275: u = 224419 + 2275*262144 = 596602019, B = 343642763026, arrivals 224/224. -/
theorem cell17_arrivals :
    iter 224 343642763026 = 1 ∧ iter 224 3092784867233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343642763026 ↔ P 3092784867233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 47. -/
theorem cell17_meet : iter 158 343642763026 = iter 158 3092784867233 := by
  decide +kernel
/-- Cell 18 at j = 2275: u = 93347 + 2275*524288 = 1192848547, B = 687080763154, arrivals 206/225. -/
theorem cell18_arrivals :
    iter 206 687080763154 = 1 ∧ iter 225 6183726868385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687080763154 ↔ P 6183726868385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 687080763154 ≠ iter k 6183726868385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2275: u = 409824419 + 2275*452984832 = 1030950317219, B = 593827382718226, arrivals 154/238. -/
theorem cell28_arrivals :
    iter 154 593827382718226 = 1 ∧ iter 238 5344446444464033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593827382718226 ↔ P 5344446444464033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 593827382718226 = iter 237 5344446444464033 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2275: [5, 8, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 83867410 ≠ iter k 754806689 ∧
    iter k 671166226 ≠ iter k 6040496033 ∧
    iter k 687080763154 ≠ iter k 6183726868385 :=
  ⟨cell5_never_meet k, cell8_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2275
