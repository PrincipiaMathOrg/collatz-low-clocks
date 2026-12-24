set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2267.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2267, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2267 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2267.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2267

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










/-- Cell 0 at j = 2267: u = 0 + 2267*2 = 4534, B = 2611666, arrivals 123/104. -/
theorem cell0_arrivals :
    iter 123 2611666 = 1 ∧ iter 104 23504993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2611666 ↔ P 23504993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2611666 ≠ iter k 23504993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2267: u = 1 + 2267*4 = 9069, B = 5223826, arrivals 86/67. -/
theorem cell1_arrivals :
    iter 86 5223826 = 1 ∧ iter 67 47014433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5223826 ↔ P 47014433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5223826 ≠ iter k 47014433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2267: u = 7 + 2267*8 = 18143, B = 10450450, arrivals 87/163. -/
theorem cell2_arrivals :
    iter 87 10450450 = 1 ∧ iter 163 94054049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10450450 ↔ P 94054049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 10450450 = iter 162 94054049 := by
  decide +kernel
/-- Cell 3 at j = 2267: u = 11 + 2267*16 = 36283, B = 20899090, arrivals 145/183. -/
theorem cell3_arrivals :
    iter 145 20899090 = 1 ∧ iter 183 188091809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20899090 ↔ P 188091809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 182, value 2. -/
theorem cell3_meet : iter 182 20899090 = iter 182 188091809 := by
  decide +kernel
/-- Cell 4 at j = 2267: u = 19 + 2267*32 = 72563, B = 41796370, arrivals 127/154. -/
theorem cell4_arrivals :
    iter 127 41796370 = 1 ∧ iter 154 376167329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41796370 ↔ P 376167329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41796370 ≠ iter k 376167329 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2267: u = 3 + 2267*64 = 145091, B = 83572498, arrivals 109/185. -/
theorem cell5_arrivals :
    iter 109 83572498 = 1 ∧ iter 185 752152481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83572498 ↔ P 752152481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 184, value 2. -/
theorem cell5_meet : iter 184 83572498 = iter 184 752152481 := by
  decide +kernel
/-- Cell 6 at j = 2267: u = 99 + 2267*128 = 290275, B = 167198482, arrivals 186/110. -/
theorem cell6_arrivals :
    iter 186 167198482 = 1 ∧ iter 110 1504786337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167198482 ↔ P 1504786337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 185, value 2. -/
theorem cell6_meet : iter 185 167198482 = iter 185 1504786337 := by
  decide +kernel
/-- Cell 7 at j = 2267: u = 35 + 2267*256 = 580387, B = 334302994, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 334302994 = 1 ∧ iter 111 3008726945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334302994 ↔ P 3008726945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 381221984. -/
theorem cell7_meet : iter 22 334302994 = iter 22 3008726945 := by
  decide +kernel
/-- Cell 8 at j = 2267: u = 419 + 2267*512 = 1161123, B = 668806930, arrivals 169/112. -/
theorem cell8_arrivals :
    iter 169 668806930 = 1 ∧ iter 112 6019262369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668806930 ↔ P 6019262369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 668806930 ≠ iter k 6019262369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2267: u = 675 + 2267*1024 = 2322083, B = 1337519890, arrivals 151/113. -/
theorem cell9_arrivals :
    iter 151 1337519890 = 1 ∧ iter 113 12037679009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1337519890 ↔ P 12037679009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 1337519890 = iter 150 12037679009 := by
  decide +kernel
/-- Cell 10 at j = 2267: u = 163 + 2267*2048 = 4642979, B = 2674355986, arrivals 114/198. -/
theorem cell10_arrivals :
    iter 114 2674355986 = 1 ∧ iter 198 24069203873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2674355986 ↔ P 24069203873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 2674355986 = iter 197 24069203873 := by
  decide +kernel
/-- Cell 11 at j = 2267: u = 1187 + 2267*4096 = 9286819, B = 5349207826, arrivals 164/164. -/
theorem cell11_arrivals :
    iter 164 5349207826 = 1 ∧ iter 164 48142870433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5349207826 ↔ P 48142870433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 7004. -/
theorem cell11_meet : iter 140 5349207826 = iter 140 48142870433 := by
  decide +kernel
/-- Cell 12 at j = 2267: u = 7331 + 2267*8192 = 18578595, B = 10701270802, arrivals 200/284. -/
theorem cell12_arrivals :
    iter 200 10701270802 = 1 ∧ iter 284 96311437217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10701270802 ↔ P 96311437217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 283, value 2. -/
theorem cell12_meet : iter 283 10701270802 = iter 283 96311437217 := by
  decide +kernel
/-- Cell 13 at j = 2267: u = 3235 + 2267*16384 = 37145763, B = 21395959570, arrivals 304/220. -/
theorem cell13_arrivals :
    iter 304 21395959570 = 1 ∧ iter 220 192563636129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21395959570 ↔ P 192563636129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 303, value 2. -/
theorem cell13_meet : iter 303 21395959570 = iter 303 192563636129 := by
  decide +kernel
/-- Cell 14 at j = 2267: u = 11427 + 2267*32768 = 74296483, B = 42794774290, arrivals 118/148. -/
theorem cell14_arrivals :
    iter 118 42794774290 = 1 ∧ iter 148 385152968609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42794774290 ↔ P 385152968609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 147, value 2. -/
theorem cell14_meet : iter 147 42794774290 = iter 147 385152968609 := by
  decide +kernel
/-- Cell 16 at j = 2267: u = 27811 + 2267*131072 = 297168035, B = 171168788242, arrivals 120/120. -/
theorem cell16_arrivals :
    iter 120 171168788242 = 1 ∧ iter 120 1540519094177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171168788242 ↔ P 1540519094177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 338875175. -/
theorem cell16_meet : iter 28 171168788242 = iter 28 1540519094177 := by
  decide +kernel
/-- Cell 17 at j = 2267: u = 224419 + 2267*262144 = 594504867, B = 342434803474, arrivals 178/197. -/
theorem cell17_arrivals :
    iter 178 342434803474 = 1 ∧ iter 197 3081913231265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342434803474 ↔ P 3081913231265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 342434803474 ≠ iter k 3081913231265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2267: u = 93347 + 2267*524288 = 1188654243, B = 684664844050, arrivals 122/122. -/
theorem cell18_arrivals :
    iter 122 684664844050 = 1 ∧ iter 122 6161983596449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684664844050 ↔ P 6161983596449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 85, value 2657. -/
theorem cell18_meet : iter 85 684664844050 = iter 85 6161983596449 := by
  decide +kernel
/-- Cell 28 at j = 2267: u = 409824419 + 2267*452984832 = 1027326438563, B = 591740028612370, arrivals 176/238. -/
theorem cell28_arrivals :
    iter 176 591740028612370 = 1 ∧ iter 238 5325660257511329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591740028612370 ↔ P 5325660257511329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 591740028612370 = iter 237 5325660257511329 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2267: [0, 1, 4, 8, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2611666 ≠ iter k 23504993 ∧
    iter k 5223826 ≠ iter k 47014433 ∧
    iter k 41796370 ≠ iter k 376167329 ∧
    iter k 668806930 ≠ iter k 6019262369 ∧
    iter k 342434803474 ≠ iter k 3081913231265 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2267
