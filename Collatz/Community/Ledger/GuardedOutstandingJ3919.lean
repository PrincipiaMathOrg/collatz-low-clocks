set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3919.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3919, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3919 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3919.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3919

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










/-- Cell 0 at j = 3919: u = 0 + 3919*2 = 7838, B = 4514770, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 4514770 = 1 ∧ iter 92 40632929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4514770 ↔ P 40632929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 143012. -/
theorem cell0_meet : iter 24 4514770 = iter 24 40632929 := by
  decide +kernel
/-- Cell 1 at j = 3919: u = 1 + 3919*4 = 15677, B = 9030034, arrivals 109/93. -/
theorem cell1_arrivals :
    iter 109 9030034 = 1 ∧ iter 93 81270305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9030034 ↔ P 81270305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 9030034 = iter 108 81270305 := by
  decide +kernel
/-- Cell 2 at j = 3919: u = 7 + 3919*8 = 31359, B = 18062866, arrivals 64/148. -/
theorem cell2_arrivals :
    iter 64 18062866 = 1 ∧ iter 148 162565793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18062866 ↔ P 162565793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 18062866 = iter 147 162565793 := by
  decide +kernel
/-- Cell 3 at j = 3919: u = 11 + 3919*16 = 62715, B = 36123922, arrivals 111/168. -/
theorem cell3_arrivals :
    iter 111 36123922 = 1 ∧ iter 168 325115297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36123922 ↔ P 325115297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36123922 ≠ iter k 325115297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3919: u = 19 + 3919*32 = 125427, B = 72246034, arrivals 104/104. -/
theorem cell4_arrivals :
    iter 104 72246034 = 1 ∧ iter 104 650214305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72246034 ↔ P 650214305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 47, value 144983. -/
theorem cell4_meet : iter 47 72246034 = iter 47 650214305 := by
  decide +kernel
/-- Cell 5 at j = 3919: u = 3 + 3919*64 = 250819, B = 144471826, arrivals 151/189. -/
theorem cell5_arrivals :
    iter 151 144471826 = 1 ∧ iter 189 1300246433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144471826 ↔ P 1300246433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 144471826 = iter 188 1300246433 := by
  decide +kernel
/-- Cell 6 at j = 3919: u = 99 + 3919*128 = 501731, B = 288997138, arrivals 190/190. -/
theorem cell6_arrivals :
    iter 190 288997138 = 1 ∧ iter 190 2600974241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288997138 ↔ P 2600974241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 61, value 232247. -/
theorem cell6_meet : iter 61 288997138 = iter 61 2600974241 := by
  decide +kernel
/-- Cell 7 at j = 3919: u = 35 + 3919*256 = 1003299, B = 577900306, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 577900306 = 1 ∧ iter 83 5201102753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577900306 ↔ P 5201102753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 130174391. -/
theorem cell7_meet : iter 18 577900306 = iter 18 5201102753 := by
  decide +kernel
/-- Cell 8 at j = 3919: u = 419 + 3919*512 = 2006947, B = 1156001554, arrivals 192/116. -/
theorem cell8_arrivals :
    iter 192 1156001554 = 1 ∧ iter 116 10404013985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156001554 ↔ P 10404013985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 191, value 2. -/
theorem cell8_meet : iter 191 1156001554 = iter 191 10404013985 := by
  decide +kernel
/-- Cell 9 at j = 3919: u = 675 + 3919*1024 = 4013731, B = 2311909138, arrivals 109/174. -/
theorem cell9_arrivals :
    iter 109 2311909138 = 1 ∧ iter 174 20807182241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2311909138 ↔ P 20807182241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2311909138 ≠ iter k 20807182241 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3919: u = 163 + 3919*2048 = 8026275, B = 4623134482, arrivals 86/156. -/
theorem cell10_arrivals :
    iter 86 4623134482 = 1 ∧ iter 156 41608210337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4623134482 ↔ P 41608210337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4623134482 = iter 155 41608210337 := by
  decide +kernel
/-- Cell 11 at j = 3919: u = 1187 + 3919*4096 = 16053411, B = 9246764818, arrivals 119/141. -/
theorem cell11_arrivals :
    iter 119 9246764818 = 1 ∧ iter 141 83220883361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9246764818 ↔ P 83220883361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 9246764818 = iter 140 83220883361 := by
  decide +kernel
/-- Cell 12 at j = 3919: u = 7331 + 3919*8192 = 32111779, B = 18496384786, arrivals 120/188. -/
theorem cell12_arrivals :
    iter 120 18496384786 = 1 ∧ iter 188 166467463073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18496384786 ↔ P 166467463073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 18496384786 = iter 187 166467463073 := by
  decide +kernel
/-- Cell 13 at j = 3919: u = 3235 + 3919*16384 = 64212131, B = 36986187538, arrivals 121/189. -/
theorem cell13_arrivals :
    iter 121 36986187538 = 1 ∧ iter 189 332875687841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36986187538 ↔ P 332875687841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 36986187538 = iter 188 332875687841 := by
  decide +kernel
/-- Cell 14 at j = 3919: u = 11427 + 3919*32768 = 128429219, B = 73975230226, arrivals 244/190. -/
theorem cell14_arrivals :
    iter 244 73975230226 = 1 ∧ iter 190 665777072033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73975230226 ↔ P 665777072033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 73975230226 = iter 243 665777072033 := by
  decide +kernel
/-- Cell 16 at j = 3919: u = 27811 + 3919*131072 = 513698979, B = 295890611986, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 295890611986 = 1 ∧ iter 124 2663015507873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295890611986 ↔ P 2663015507873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 247132667. -/
theorem cell16_meet : iter 34 295890611986 = iter 34 2663015507873 := by
  decide +kernel
/-- Cell 17 at j = 3919: u = 224419 + 3919*262144 = 1027566755, B = 591878450962, arrivals 125/250. -/
theorem cell17_arrivals :
    iter 125 591878450962 = 1 ∧ iter 250 5326906058657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591878450962 ↔ P 5326906058657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 591878450962 ≠ iter k 5326906058657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3919: u = 93347 + 3919*524288 = 2054778019, B = 1183552139026, arrivals 248/164. -/
theorem cell18_arrivals :
    iter 248 1183552139026 = 1 ∧ iter 164 10651969251233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1183552139026 ↔ P 10651969251233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1183552139026 = iter 247 10651969251233 := by
  decide +kernel
/-- Cell 28 at j = 3919: u = 409824419 + 3919*452984832 = 1775657381027, B = 1022778651471634, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 1022778651471634 = 1 ∧ iter 169 9205007863244705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022778651471634 ↔ P 9205007863244705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 83, value 142856399. -/
theorem cell28_meet : iter 83 1022778651471634 = iter 83 9205007863244705 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3919: [3, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 36123922 ≠ iter k 325115297 ∧
    iter k 2311909138 ≠ iter k 20807182241 ∧
    iter k 591878450962 ≠ iter k 5326906058657 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3919
