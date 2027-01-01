set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4039.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4039, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4039 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4039.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4039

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










/-- Cell 0 at j = 4039: u = 0 + 4039*2 = 8078, B = 4653010, arrivals 108/108. -/
theorem cell0_arrivals :
    iter 108 4653010 = 1 ∧ iter 108 41877089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4653010 ↔ P 41877089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 36, value 78698. -/
theorem cell0_meet : iter 36 4653010 = iter 36 41877089 := by
  decide +kernel
/-- Cell 1 at j = 4039: u = 1 + 4039*4 = 16157, B = 9306514, arrivals 55/74. -/
theorem cell1_arrivals :
    iter 55 9306514 = 1 ∧ iter 74 83758625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9306514 ↔ P 83758625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9306514 ≠ iter k 83758625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4039: u = 7 + 4039*8 = 32319, B = 18615826, arrivals 137/137. -/
theorem cell2_arrivals :
    iter 137 18615826 = 1 ∧ iter 137 167542433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18615826 ↔ P 167542433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 7076180. -/
theorem cell2_meet : iter 22 18615826 = iter 22 167542433 := by
  decide +kernel
/-- Cell 3 at j = 4039: u = 11 + 4039*16 = 64635, B = 37229842, arrivals 130/138. -/
theorem cell3_arrivals :
    iter 130 37229842 = 1 ∧ iter 138 335068577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37229842 ↔ P 335068577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 37229842 = iter 137 335068577 := by
  decide +kernel
/-- Cell 4 at j = 4039: u = 19 + 4039*32 = 129267, B = 74457874, arrivals 139/139. -/
theorem cell4_arrivals :
    iter 139 74457874 = 1 ∧ iter 139 670120865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74457874 ↔ P 670120865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 766766. -/
theorem cell4_meet : iter 70 74457874 = iter 70 670120865 := by
  decide +kernel
/-- Cell 5 at j = 4039: u = 3 + 4039*64 = 258499, B = 148895506, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 148895506 = 1 ∧ iter 113 1340059553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148895506 ↔ P 1340059553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 2653013. -/
theorem cell5_meet : iter 28 148895506 = iter 28 1340059553 := by
  decide +kernel
/-- Cell 6 at j = 4039: u = 99 + 4039*128 = 517091, B = 297844498, arrivals 141/133. -/
theorem cell6_arrivals :
    iter 141 297844498 = 1 ∧ iter 133 2680600481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297844498 ↔ P 2680600481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 140, value 2. -/
theorem cell6_meet : iter 140 297844498 = iter 140 2680600481 := by
  decide +kernel
/-- Cell 7 at j = 4039: u = 35 + 4039*256 = 1034019, B = 595595026, arrivals 153/115. -/
theorem cell7_arrivals :
    iter 153 595595026 = 1 ∧ iter 115 5360355233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595595026 ↔ P 5360355233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 152, value 2. -/
theorem cell7_meet : iter 152 595595026 = iter 152 5360355233 := by
  decide +kernel
/-- Cell 8 at j = 4039: u = 419 + 4039*512 = 2068387, B = 1191390994, arrivals 195/154. -/
theorem cell8_arrivals :
    iter 195 1191390994 = 1 ∧ iter 154 10722518945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191390994 ↔ P 10722518945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1191390994 ≠ iter k 10722518945 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4039: u = 675 + 4039*1024 = 4136611, B = 2382688018, arrivals 182/182. -/
theorem cell9_arrivals :
    iter 182 2382688018 = 1 ∧ iter 182 21444192161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2382688018 ↔ P 21444192161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 236126. -/
theorem cell9_meet : iter 45 2382688018 = iter 45 21444192161 := by
  decide +kernel
/-- Cell 10 at j = 4039: u = 163 + 4039*2048 = 8272035, B = 4764692242, arrivals 156/202. -/
theorem cell10_arrivals :
    iter 156 4764692242 = 1 ∧ iter 202 42882230177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4764692242 ↔ P 42882230177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 4764692242 = iter 201 42882230177 := by
  decide +kernel
/-- Cell 11 at j = 4039: u = 1187 + 4039*4096 = 16544931, B = 9529880338, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 9529880338 = 1 ∧ iter 119 85768923041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9529880338 ↔ P 85768923041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 6374801. -/
theorem cell11_meet : iter 47 9529880338 = iter 47 85768923041 := by
  decide +kernel
/-- Cell 12 at j = 4039: u = 7331 + 4039*8192 = 33094819, B = 19062615826, arrivals 147/269. -/
theorem cell12_arrivals :
    iter 147 19062615826 = 1 ∧ iter 269 171563542433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19062615826 ↔ P 171563542433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 268, value 2. -/
theorem cell12_meet : iter 268 19062615826 = iter 268 171563542433 := by
  decide +kernel
/-- Cell 13 at j = 4039: u = 3235 + 4039*16384 = 66178211, B = 38118649618, arrivals 205/186. -/
theorem cell13_arrivals :
    iter 205 38118649618 = 1 ∧ iter 186 343067846561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38118649618 ↔ P 343067846561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38118649618 ≠ iter k 343067846561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4039: u = 11427 + 4039*32768 = 132361379, B = 76240154386, arrivals 179/179. -/
theorem cell14_arrivals :
    iter 179 76240154386 = 1 ∧ iter 179 686161389473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76240154386 ↔ P 686161389473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 143273297. -/
theorem cell14_meet : iter 36 76240154386 = iter 36 686161389473 := by
  decide +kernel
/-- Cell 16 at j = 4039: u = 27811 + 4039*131072 = 529427619, B = 304950308626, arrivals 181/124. -/
theorem cell16_arrivals :
    iter 181 304950308626 = 1 ∧ iter 124 2744552777633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304950308626 ↔ P 2744552777633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 304950308626 ≠ iter k 2744552777633 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4039: u = 224419 + 4039*262144 = 1059024035, B = 609997844242, arrivals 182/152. -/
theorem cell17_arrivals :
    iter 182 609997844242 = 1 ∧ iter 152 5489980598177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609997844242 ↔ P 5489980598177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 609997844242 = iter 181 5489980598177 := by
  decide +kernel
/-- Cell 18 at j = 4039: u = 93347 + 4039*524288 = 2117692579, B = 1219790925586, arrivals 126/229. -/
theorem cell18_arrivals :
    iter 126 1219790925586 = 1 ∧ iter 229 10978118330273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1219790925586 ↔ P 10978118330273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1219790925586 ≠ iter k 10978118330273 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4039: u = 409824419 + 4039*452984832 = 1830015560867, B = 1054088963059474, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 1054088963059474 = 1 ∧ iter 158 9486800667535265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054088963059474 ↔ P 9486800667535265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 52230304757. -/
theorem cell28_meet : iter 46 1054088963059474 = iter 46 9486800667535265 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 4039: [1, 8, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9306514 ≠ iter k 83758625 ∧
    iter k 1191390994 ≠ iter k 10722518945 ∧
    iter k 38118649618 ≠ iter k 343067846561 ∧
    iter k 304950308626 ≠ iter k 2744552777633 ∧
    iter k 1219790925586 ≠ iter k 10978118330273 :=
  ⟨cell1_never_meet k, cell8_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4039
