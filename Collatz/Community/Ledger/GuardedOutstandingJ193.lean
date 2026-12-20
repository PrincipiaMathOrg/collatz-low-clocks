set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 193.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 193, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 193 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 193.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ193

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










/-- Cell 0 at j = 193: u = 0 + 193*2 = 386, B = 222418, arrivals 64/67. -/
theorem cell0_arrivals :
    iter 64 222418 = 1 ∧ iter 67 2001761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222418 ↔ P 2001761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 222418 ≠ iter k 2001761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 193: u = 1 + 193*4 = 773, B = 445330, arrivals 103/103. -/
theorem cell1_arrivals :
    iter 103 445330 = 1 ∧ iter 103 4007969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445330 ↔ P 4007969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 47. -/
theorem cell1_meet : iter 37 445330 = iter 37 4007969 := by
  decide +kernel
/-- Cell 2 at j = 193: u = 7 + 193*8 = 1551, B = 893458, arrivals 169/123. -/
theorem cell2_arrivals :
    iter 169 893458 = 1 ∧ iter 123 8041121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893458 ↔ P 8041121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 893458 = iter 168 8041121 := by
  decide +kernel
/-- Cell 3 at j = 193: u = 11 + 193*16 = 3099, B = 1785106, arrivals 151/113. -/
theorem cell3_arrivals :
    iter 151 1785106 = 1 ∧ iter 113 16065953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1785106 ↔ P 16065953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 150, value 2. -/
theorem cell3_meet : iter 150 1785106 = iter 150 16065953 := by
  decide +kernel
/-- Cell 4 at j = 193: u = 19 + 193*32 = 6195, B = 3568402, arrivals 144/95. -/
theorem cell4_arrivals :
    iter 144 3568402 = 1 ∧ iter 95 32115617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3568402 ↔ P 32115617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3568402 ≠ iter k 32115617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 193: u = 3 + 193*64 = 12355, B = 7116562, arrivals 107/115. -/
theorem cell5_arrivals :
    iter 107 7116562 = 1 ∧ iter 115 64049057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7116562 ↔ P 64049057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 114, value 2. -/
theorem cell5_meet : iter 114 7116562 = iter 114 64049057 := by
  decide +kernel
/-- Cell 6 at j = 193: u = 99 + 193*128 = 24803, B = 14286610, arrivals 127/97. -/
theorem cell6_arrivals :
    iter 127 14286610 = 1 ∧ iter 97 128579489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14286610 ↔ P 128579489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 14286610 = iter 126 128579489 := by
  decide +kernel
/-- Cell 7 at j = 193: u = 35 + 193*256 = 49443, B = 28479250, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 28479250 = 1 ∧ iter 174 256313249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28479250 ↔ P 256313249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 4276712. -/
theorem cell7_meet : iter 17 28479250 = iter 17 256313249 := by
  decide +kernel
/-- Cell 8 at j = 193: u = 419 + 193*512 = 99235, B = 57159442, arrivals 102/102. -/
theorem cell8_arrivals :
    iter 102 57159442 = 1 ∧ iter 102 514434977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57159442 ↔ P 514434977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 203924. -/
theorem cell8_meet : iter 43 57159442 = iter 43 514434977 := by
  decide +kernel
/-- Cell 9 at j = 193: u = 675 + 193*1024 = 198307, B = 114224914, arrivals 195/138. -/
theorem cell9_arrivals :
    iter 195 114224914 = 1 ∧ iter 138 1028024225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114224914 ↔ P 1028024225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 114224914 ≠ iter k 1028024225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 193: u = 163 + 193*2048 = 395427, B = 227766034, arrivals 139/196. -/
theorem cell10_arrivals :
    iter 139 227766034 = 1 ∧ iter 196 2049894305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227766034 ↔ P 2049894305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 227766034 ≠ iter k 2049894305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 193: u = 1187 + 193*4096 = 791715, B = 456027922, arrivals 89/89. -/
theorem cell11_arrivals :
    iter 89 456027922 = 1 ∧ iter 89 4104251297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456027922 ↔ P 4104251297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 361541. -/
theorem cell11_meet : iter 42 456027922 = iter 42 4104251297 := by
  decide +kernel
/-- Cell 12 at j = 193: u = 7331 + 193*8192 = 1588387, B = 914910994, arrivals 179/171. -/
theorem cell12_arrivals :
    iter 179 914910994 = 1 ∧ iter 171 8234198945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914910994 ↔ P 8234198945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 914910994 = iter 178 8234198945 := by
  decide +kernel
/-- Cell 13 at j = 193: u = 3235 + 193*16384 = 3165347, B = 1823239954, arrivals 107/180. -/
theorem cell13_arrivals :
    iter 107 1823239954 = 1 ∧ iter 180 16409159585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1823239954 ↔ P 16409159585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1823239954 ≠ iter k 16409159585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 193: u = 11427 + 193*32768 = 6335651, B = 3649335058, arrivals 181/181. -/
theorem cell14_arrivals :
    iter 181 3649335058 = 1 ∧ iter 181 32844015521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3649335058 ↔ P 32844015521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 1084952. -/
theorem cell14_meet : iter 45 3649335058 = iter 45 32844015521 := by
  decide +kernel
/-- Cell 16 at j = 193: u = 27811 + 193*131072 = 25324707, B = 14587031314, arrivals 183/229. -/
theorem cell16_arrivals :
    iter 183 14587031314 = 1 ∧ iter 229 131283281825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14587031314 ↔ P 131283281825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 228, value 2. -/
theorem cell16_meet : iter 228 14587031314 = iter 228 131283281825 := by
  decide +kernel
/-- Cell 17 at j = 193: u = 224419 + 193*262144 = 50818211, B = 29271289618, arrivals 184/165. -/
theorem cell17_arrivals :
    iter 184 29271289618 = 1 ∧ iter 165 263441606561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29271289618 ↔ P 263441606561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 29271289618 ≠ iter k 263441606561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 193: u = 93347 + 193*524288 = 101280931, B = 58337816338, arrivals 120/166. -/
theorem cell18_arrivals :
    iter 120 58337816338 = 1 ∧ iter 166 525040347041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58337816338 ↔ P 525040347041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 2. -/
theorem cell18_meet : iter 165 58337816338 = iter 165 525040347041 := by
  decide +kernel
/-- Cell 28 at j = 193: u = 409824419 + 193*452984832 = 87835896995, B = 50593476669202, arrivals 136/136. -/
theorem cell28_arrivals :
    iter 136 50593476669202 = 1 ∧ iter 136 455341290022817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50593476669202 ↔ P 455341290022817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 105, value 99488. -/
theorem cell28_meet : iter 105 50593476669202 = iter 105 455341290022817 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 193: [0, 4, 9, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 222418 ≠ iter k 2001761 ∧
    iter k 3568402 ≠ iter k 32115617 ∧
    iter k 114224914 ≠ iter k 1028024225 ∧
    iter k 227766034 ≠ iter k 2049894305 ∧
    iter k 1823239954 ≠ iter k 16409159585 ∧
    iter k 29271289618 ≠ iter k 263441606561 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ193
