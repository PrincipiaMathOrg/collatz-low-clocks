set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2585.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2585, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2585 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2585.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2585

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










/-- Cell 0 at j = 2585: u = 0 + 2585*2 = 5170, B = 2978002, arrivals 120/82. -/
theorem cell0_arrivals :
    iter 120 2978002 = 1 ∧ iter 82 26802017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2978002 ↔ P 26802017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 2978002 = iter 119 26802017 := by
  decide +kernel
/-- Cell 1 at j = 2585: u = 1 + 2585*4 = 10341, B = 5956498, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 5956498 = 1 ∧ iter 83 53608481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5956498 ↔ P 53608481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 61, value 533. -/
theorem cell1_meet : iter 61 5956498 = iter 61 53608481 := by
  decide +kernel
/-- Cell 2 at j = 2585: u = 7 + 2585*8 = 20687, B = 11915794, arrivals 141/187. -/
theorem cell2_arrivals :
    iter 141 11915794 = 1 ∧ iter 187 107242145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11915794 ↔ P 107242145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 186, value 2. -/
theorem cell2_meet : iter 186 11915794 = iter 186 107242145 := by
  decide +kernel
/-- Cell 3 at j = 2585: u = 11 + 2585*16 = 41371, B = 23829778, arrivals 253/85. -/
theorem cell3_arrivals :
    iter 253 23829778 = 1 ∧ iter 85 214468001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23829778 ↔ P 214468001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 252, value 2. -/
theorem cell3_meet : iter 252 23829778 = iter 252 214468001 := by
  decide +kernel
/-- Cell 4 at j = 2585: u = 19 + 2585*32 = 82739, B = 47657746, arrivals 116/170. -/
theorem cell4_arrivals :
    iter 116 47657746 = 1 ∧ iter 170 428919713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47657746 ↔ P 428919713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 47657746 = iter 169 428919713 := by
  decide +kernel
/-- Cell 5 at j = 2585: u = 3 + 2585*64 = 165443, B = 95295250, arrivals 144/87. -/
theorem cell5_arrivals :
    iter 144 95295250 = 1 ∧ iter 87 857657249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95295250 ↔ P 857657249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 95295250 ≠ iter k 857657249 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2585: u = 99 + 2585*128 = 330979, B = 190643986, arrivals 199/199. -/
theorem cell6_arrivals :
    iter 199 190643986 = 1 ∧ iter 199 1715795873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190643986 ↔ P 1715795873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 2866124. -/
theorem cell6_meet : iter 33 190643986 = iter 33 1715795873 := by
  decide +kernel
/-- Cell 7 at j = 2585: u = 35 + 2585*256 = 661795, B = 381194002, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 381194002 = 1 ∧ iter 89 3430746017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 381194002 ↔ P 3430746017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 57243665. -/
theorem cell7_meet : iter 17 381194002 = iter 17 3430746017 := by
  decide +kernel
/-- Cell 8 at j = 2585: u = 419 + 2585*512 = 1323939, B = 762588946, arrivals 136/90. -/
theorem cell8_arrivals :
    iter 136 762588946 = 1 ∧ iter 90 6863300513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762588946 ↔ P 6863300513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 135, value 2. -/
theorem cell8_meet : iter 135 762588946 = iter 135 6863300513 := by
  decide +kernel
/-- Cell 9 at j = 2585: u = 675 + 2585*1024 = 2647715, B = 1525083922, arrivals 91/175. -/
theorem cell9_arrivals :
    iter 91 1525083922 = 1 ∧ iter 175 13725755297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1525083922 ↔ P 13725755297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 1525083922 = iter 174 13725755297 := by
  decide +kernel
/-- Cell 10 at j = 2585: u = 163 + 2585*2048 = 5294243, B = 3049484050, arrivals 92/122. -/
theorem cell10_arrivals :
    iter 92 3049484050 = 1 ∧ iter 122 27445356449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3049484050 ↔ P 27445356449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 2. -/
theorem cell10_meet : iter 121 3049484050 = iter 121 27445356449 := by
  decide +kernel
/-- Cell 11 at j = 2585: u = 1187 + 2585*4096 = 10589347, B = 6099463954, arrivals 139/93. -/
theorem cell11_arrivals :
    iter 139 6099463954 = 1 ∧ iter 93 54895175585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6099463954 ↔ P 54895175585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 6099463954 = iter 138 54895175585 := by
  decide +kernel
/-- Cell 12 at j = 2585: u = 7331 + 2585*8192 = 21183651, B = 12201783058, arrivals 94/143. -/
theorem cell12_arrivals :
    iter 94 12201783058 = 1 ∧ iter 143 109816047521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12201783058 ↔ P 109816047521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12201783058 ≠ iter k 109816047521 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2585: u = 3235 + 2585*16384 = 42355875, B = 24396984082, arrivals 198/125. -/
theorem cell13_arrivals :
    iter 198 24396984082 = 1 ∧ iter 125 219572856737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24396984082 ↔ P 219572856737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24396984082 ≠ iter k 219572856737 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2585: u = 11427 + 2585*32768 = 84716707, B = 48796823314, arrivals 218/226. -/
theorem cell14_arrivals :
    iter 218 48796823314 = 1 ∧ iter 226 439171409825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48796823314 ↔ P 439171409825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 225, value 2. -/
theorem cell14_meet : iter 225 48796823314 = iter 225 439171409825 := by
  decide +kernel
/-- Cell 16 at j = 2585: u = 27811 + 2585*131072 = 338848931, B = 195176984338, arrivals 98/182. -/
theorem cell16_arrivals :
    iter 98 195176984338 = 1 ∧ iter 182 1756592859041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195176984338 ↔ P 1756592859041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 195176984338 = iter 181 1756592859041 := by
  decide +kernel
/-- Cell 17 at j = 2585: u = 224419 + 2585*262144 = 677866659, B = 390451195666, arrivals 183/129. -/
theorem cell17_arrivals :
    iter 183 390451195666 = 1 ∧ iter 129 3514060760993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390451195666 ↔ P 3514060760993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 390451195666 = iter 182 3514060760993 := by
  decide +kernel
/-- Cell 18 at j = 2585: u = 93347 + 2585*524288 = 1355377827, B = 780697628434, arrivals 203/184. -/
theorem cell18_arrivals :
    iter 203 780697628434 = 1 ∧ iter 184 7026278655905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780697628434 ↔ P 7026278655905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 780697628434 ≠ iter k 7026278655905 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2585: u = 409824419 + 2585*452984832 = 1171375615139, B = 674712354320146, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 674712354320146 = 1 ∧ iter 254 6072411188881313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674712354320146 ↔ P 6072411188881313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 140882691251. -/
theorem cell28_meet : iter 36 674712354320146 = iter 36 6072411188881313 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2585: [5, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 95295250 ≠ iter k 857657249 ∧
    iter k 12201783058 ≠ iter k 109816047521 ∧
    iter k 24396984082 ≠ iter k 219572856737 ∧
    iter k 780697628434 ≠ iter k 7026278655905 :=
  ⟨cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2585
