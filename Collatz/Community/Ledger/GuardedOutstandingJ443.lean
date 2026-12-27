set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 443.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 443, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 443 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 443.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ443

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










/-- Cell 0 at j = 443: u = 0 + 443*2 = 886, B = 510418, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 510418 = 1 ∧ iter 119 4593761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510418 ↔ P 4593761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 8201. -/
theorem cell0_meet : iter 44 510418 = iter 44 4593761 := by
  decide +kernel
/-- Cell 1 at j = 443: u = 1 + 443*4 = 1773, B = 1021330, arrivals 71/120. -/
theorem cell1_arrivals :
    iter 71 1021330 = 1 ∧ iter 120 9191969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021330 ↔ P 9191969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1021330 ≠ iter k 9191969 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 443: u = 7 + 443*8 = 3551, B = 2045458, arrivals 72/102. -/
theorem cell2_arrivals :
    iter 72 2045458 = 1 ∧ iter 102 18409121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2045458 ↔ P 18409121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 2045458 = iter 101 18409121 := by
  decide +kernel
/-- Cell 3 at j = 443: u = 11 + 443*16 = 7099, B = 4089106, arrivals 214/149. -/
theorem cell3_arrivals :
    iter 214 4089106 = 1 ∧ iter 149 36801953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4089106 ↔ P 36801953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4089106 ≠ iter k 36801953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 443: u = 19 + 443*32 = 14195, B = 8176402, arrivals 150/210. -/
theorem cell4_arrivals :
    iter 150 8176402 = 1 ∧ iter 210 73587617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8176402 ↔ P 73587617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 209, value 2. -/
theorem cell4_meet : iter 209 8176402 = iter 209 73587617 := by
  decide +kernel
/-- Cell 5 at j = 443: u = 3 + 443*64 = 28355, B = 16332562, arrivals 78/124. -/
theorem cell5_arrivals :
    iter 78 16332562 = 1 ∧ iter 124 146993057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16332562 ↔ P 146993057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 2. -/
theorem cell5_meet : iter 123 16332562 = iter 123 146993057 := by
  decide +kernel
/-- Cell 6 at j = 443: u = 99 + 443*128 = 56803, B = 32718610, arrivals 152/106. -/
theorem cell6_arrivals :
    iter 152 32718610 = 1 ∧ iter 106 294467489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32718610 ↔ P 294467489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 32718610 = iter 151 294467489 := by
  decide +kernel
/-- Cell 7 at j = 443: u = 35 + 443*256 = 113443, B = 65343250, arrivals 115/88. -/
theorem cell7_arrivals :
    iter 115 65343250 = 1 ∧ iter 88 588089249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65343250 ↔ P 588089249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 65343250 ≠ iter k 588089249 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 443: u = 419 + 443*512 = 227235, B = 130887442, arrivals 108/130. -/
theorem cell8_arrivals :
    iter 108 130887442 = 1 ∧ iter 130 1177986977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130887442 ↔ P 1177986977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 130887442 = iter 129 1177986977 := by
  decide +kernel
/-- Cell 9 at j = 443: u = 675 + 443*1024 = 454307, B = 261680914, arrivals 136/82. -/
theorem cell9_arrivals :
    iter 136 261680914 = 1 ∧ iter 82 2355128225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261680914 ↔ P 2355128225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 261680914 = iter 135 2355128225 := by
  decide +kernel
/-- Cell 10 at j = 443: u = 163 + 443*2048 = 907427, B = 522678034, arrivals 56/102. -/
theorem cell10_arrivals :
    iter 56 522678034 = 1 ∧ iter 102 4704102305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522678034 ↔ P 4704102305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 101, value 2. -/
theorem cell10_meet : iter 101 522678034 = iter 101 4704102305 := by
  decide +kernel
/-- Cell 11 at j = 443: u = 1187 + 443*4096 = 1815715, B = 1045851922, arrivals 138/279. -/
theorem cell11_arrivals :
    iter 138 1045851922 = 1 ∧ iter 279 9412667297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1045851922 ↔ P 9412667297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1045851922 ≠ iter k 9412667297 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 443: u = 7331 + 443*8192 = 3636387, B = 2094558994, arrivals 150/150. -/
theorem cell12_arrivals :
    iter 150 2094558994 = 1 ∧ iter 150 18851030945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2094558994 ↔ P 18851030945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 46, value 8406650. -/
theorem cell12_meet : iter 46 2094558994 = iter 46 18851030945 := by
  decide +kernel
/-- Cell 13 at j = 443: u = 3235 + 443*16384 = 7261347, B = 4182535954, arrivals 140/140. -/
theorem cell13_arrivals :
    iter 140 4182535954 = 1 ∧ iter 140 37642823585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4182535954 ↔ P 37642823585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 2797814. -/
theorem cell13_meet : iter 47 4182535954 = iter 47 37642823585 := by
  decide +kernel
/-- Cell 14 at j = 443: u = 11427 + 443*32768 = 14527651, B = 8367927058, arrivals 206/225. -/
theorem cell14_arrivals :
    iter 206 8367927058 = 1 ∧ iter 225 75311343521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8367927058 ↔ P 75311343521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8367927058 ≠ iter k 75311343521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 443: u = 27811 + 443*131072 = 58092707, B = 33461399314, arrivals 97/97. -/
theorem cell16_arrivals :
    iter 97 33461399314 = 1 ∧ iter 97 301152593825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33461399314 ↔ P 301152593825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 66245942. -/
theorem cell16_meet : iter 28 33461399314 = iter 28 301152593825 := by
  decide +kernel
/-- Cell 17 at j = 443: u = 224419 + 443*262144 = 116354211, B = 67020025618, arrivals 239/201. -/
theorem cell17_arrivals :
    iter 239 67020025618 = 1 ∧ iter 201 603180230561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67020025618 ↔ P 603180230561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 67020025618 = iter 238 603180230561 := by
  decide +kernel
/-- Cell 18 at j = 443: u = 93347 + 443*524288 = 232352931, B = 133835288338, arrivals 137/126. -/
theorem cell18_arrivals :
    iter 137 133835288338 = 1 ∧ iter 126 1204517595041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133835288338 ↔ P 1204517595041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 133835288338 ≠ iter k 1204517595041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 443: u = 409824419 + 443*452984832 = 201082104995, B = 115823292477202, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 115823292477202 = 1 ∧ iter 226 1042409632294817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115823292477202 ↔ P 1042409632294817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 154954775216. -/
theorem cell28_meet : iter 46 115823292477202 = iter 46 1042409632294817 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 443: [1, 3, 7, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1021330 ≠ iter k 9191969 ∧
    iter k 4089106 ≠ iter k 36801953 ∧
    iter k 65343250 ≠ iter k 588089249 ∧
    iter k 1045851922 ≠ iter k 9412667297 ∧
    iter k 8367927058 ≠ iter k 75311343521 ∧
    iter k 133835288338 ≠ iter k 1204517595041 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ443
