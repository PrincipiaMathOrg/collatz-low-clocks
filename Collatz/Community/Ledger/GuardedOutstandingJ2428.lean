set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2428.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2428, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2428 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2428.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2428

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










/-- Cell 0 at j = 2428: u = 0 + 2428*2 = 4856, B = 2797138, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 2797138 = 1 ∧ iter 93 25174241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2797138 ↔ P 25174241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 39917. -/
theorem cell0_meet : iter 41 2797138 = iter 41 25174241 := by
  decide +kernel
/-- Cell 1 at j = 2428: u = 1 + 2428*4 = 9713, B = 5594770, arrivals 94/159. -/
theorem cell1_arrivals :
    iter 94 5594770 = 1 ∧ iter 159 50352929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5594770 ↔ P 50352929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5594770 ≠ iter k 50352929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2428: u = 7 + 2428*8 = 19431, B = 11192338, arrivals 95/122. -/
theorem cell2_arrivals :
    iter 95 11192338 = 1 ∧ iter 122 100731041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11192338 ↔ P 100731041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11192338 ≠ iter k 100731041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2428: u = 11 + 2428*16 = 38859, B = 22382866, arrivals 96/191. -/
theorem cell3_arrivals :
    iter 96 22382866 = 1 ∧ iter 191 201445793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22382866 ↔ P 201445793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22382866 ≠ iter k 201445793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2428: u = 19 + 2428*32 = 77715, B = 44763922, arrivals 116/192. -/
theorem cell4_arrivals :
    iter 116 44763922 = 1 ∧ iter 192 402875297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44763922 ↔ P 402875297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 191, value 2. -/
theorem cell4_meet : iter 191 44763922 = iter 191 402875297 := by
  decide +kernel
/-- Cell 5 at j = 2428: u = 3 + 2428*64 = 155395, B = 89507602, arrivals 247/79. -/
theorem cell5_arrivals :
    iter 247 89507602 = 1 ∧ iter 79 805568417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89507602 ↔ P 805568417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 246, value 2. -/
theorem cell5_meet : iter 246 89507602 = iter 246 805568417 := by
  decide +kernel
/-- Cell 6 at j = 2428: u = 99 + 2428*128 = 310883, B = 179068690, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 179068690 = 1 ∧ iter 118 1611618209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179068690 ↔ P 1611618209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 179678. -/
theorem cell6_meet : iter 48 179068690 = iter 48 1611618209 := by
  decide +kernel
/-- Cell 7 at j = 2428: u = 35 + 2428*256 = 621603, B = 358043410, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 358043410 = 1 ∧ iter 119 3222390689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358043410 ↔ P 3222390689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35844770. -/
theorem cell7_meet : iter 16 358043410 = iter 16 3222390689 := by
  decide +kernel
/-- Cell 8 at j = 2428: u = 419 + 2428*512 = 1243555, B = 716287762, arrivals 120/158. -/
theorem cell8_arrivals :
    iter 120 716287762 = 1 ∧ iter 158 6446589857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716287762 ↔ P 6446589857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 157, value 2. -/
theorem cell8_meet : iter 157 716287762 = iter 157 6446589857 := by
  decide +kernel
/-- Cell 9 at j = 2428: u = 675 + 2428*1024 = 2486947, B = 1432481554, arrivals 102/251. -/
theorem cell9_arrivals :
    iter 102 1432481554 = 1 ∧ iter 251 12892333985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1432481554 ↔ P 12892333985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1432481554 ≠ iter k 12892333985 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2428: u = 163 + 2428*2048 = 4972707, B = 2864279314, arrivals 168/187. -/
theorem cell10_arrivals :
    iter 168 2864279314 = 1 ∧ iter 187 25778513825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2864279314 ↔ P 25778513825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2864279314 ≠ iter k 25778513825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2428: u = 1187 + 2428*4096 = 9946275, B = 5729054482, arrivals 161/161. -/
theorem cell11_arrivals :
    iter 161 5729054482 = 1 ∧ iter 161 51561490337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5729054482 ↔ P 51561490337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 68053331. -/
theorem cell11_meet : iter 27 5729054482 = iter 27 51561490337 := by
  decide +kernel
/-- Cell 12 at j = 2428: u = 7331 + 2428*8192 = 19897507, B = 11460964114, arrivals 105/189. -/
theorem cell12_arrivals :
    iter 105 11460964114 = 1 ∧ iter 189 103148677025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11460964114 ↔ P 103148677025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11460964114 = iter 188 103148677025 := by
  decide +kernel
/-- Cell 13 at j = 2428: u = 3235 + 2428*16384 = 39783587, B = 22915346194, arrivals 171/247. -/
theorem cell13_arrivals :
    iter 171 22915346194 = 1 ∧ iter 247 206238115745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22915346194 ↔ P 206238115745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 246, value 2. -/
theorem cell13_meet : iter 246 22915346194 = iter 246 206238115745 := by
  decide +kernel
/-- Cell 14 at j = 2428: u = 11427 + 2428*32768 = 79572131, B = 45833547538, arrivals 191/191. -/
theorem cell14_arrivals :
    iter 191 45833547538 = 1 ∧ iter 191 412501927841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45833547538 ↔ P 412501927841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 153123707. -/
theorem cell14_meet : iter 32 45833547538 = iter 32 412501927841 := by
  decide +kernel
/-- Cell 16 at j = 2428: u = 27811 + 2428*131072 = 318270627, B = 183323881234, arrivals 212/212. -/
theorem cell16_arrivals :
    iter 212 183323881234 = 1 ∧ iter 212 1649914931105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183323881234 ↔ P 1649914931105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 91972793. -/
theorem cell16_meet : iter 49 183323881234 = iter 49 1649914931105 := by
  decide +kernel
/-- Cell 17 at j = 2428: u = 224419 + 2428*262144 = 636710051, B = 366744989458, arrivals 110/175. -/
theorem cell17_arrivals :
    iter 110 366744989458 = 1 ∧ iter 175 3300704905121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366744989458 ↔ P 3300704905121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 366744989458 ≠ iter k 3300704905121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2428: u = 93347 + 2428*524288 = 1273064611, B = 733285216018, arrivals 214/214. -/
theorem cell18_arrivals :
    iter 214 733285216018 = 1 ∧ iter 214 6599566944161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733285216018 ↔ P 6599566944161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 129, value 1235. -/
theorem cell18_meet : iter 129 733285216018 = iter 129 6599566944161 := by
  decide +kernel
/-- Cell 28 at j = 2428: u = 409824419 + 2428*452984832 = 1100256996515, B = 633748029992722, arrivals 173/219. -/
theorem cell28_arrivals :
    iter 173 633748029992722 = 1 ∧ iter 219 5703732269934497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633748029992722 ↔ P 5703732269934497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 218, value 2. -/
theorem cell28_meet : iter 218 633748029992722 = iter 218 5703732269934497 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2428: [1, 2, 3, 9, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5594770 ≠ iter k 50352929 ∧
    iter k 11192338 ≠ iter k 100731041 ∧
    iter k 22382866 ≠ iter k 201445793 ∧
    iter k 1432481554 ≠ iter k 12892333985 ∧
    iter k 2864279314 ≠ iter k 25778513825 ∧
    iter k 366744989458 ≠ iter k 3300704905121 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2428
