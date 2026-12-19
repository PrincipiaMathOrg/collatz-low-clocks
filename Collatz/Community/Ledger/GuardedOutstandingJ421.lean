set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 421.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 421, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 421 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 421.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ421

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










/-- Cell 0 at j = 421: u = 0 + 421*2 = 842, B = 485074, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 485074 = 1 ∧ iter 138 4365665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485074 ↔ P 4365665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 51860. -/
theorem cell0_meet : iter 27 485074 = iter 27 4365665 := by
  decide +kernel
/-- Cell 1 at j = 421: u = 1 + 421*4 = 1685, B = 970642, arrivals 66/120. -/
theorem cell1_arrivals :
    iter 66 970642 = 1 ∧ iter 120 8735777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970642 ↔ P 8735777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 970642 = iter 119 8735777 := by
  decide +kernel
/-- Cell 2 at j = 421: u = 7 + 421*8 = 3375, B = 1944082, arrivals 159/140. -/
theorem cell2_arrivals :
    iter 159 1944082 = 1 ∧ iter 140 17496737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1944082 ↔ P 17496737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1944082 ≠ iter k 17496737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 421: u = 11 + 421*16 = 6747, B = 3886354, arrivals 179/103. -/
theorem cell3_arrivals :
    iter 179 3886354 = 1 ∧ iter 103 34977185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3886354 ↔ P 34977185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 3886354 = iter 178 34977185 := by
  decide +kernel
/-- Cell 4 at j = 421: u = 19 + 421*32 = 13491, B = 7770898, arrivals 180/142. -/
theorem cell4_arrivals :
    iter 180 7770898 = 1 ∧ iter 142 69938081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7770898 ↔ P 69938081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 179, value 2. -/
theorem cell4_meet : iter 179 7770898 = iter 179 69938081 := by
  decide +kernel
/-- Cell 5 at j = 421: u = 3 + 421*64 = 26947, B = 15521554, arrivals 78/143. -/
theorem cell5_arrivals :
    iter 78 15521554 = 1 ∧ iter 143 139693985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15521554 ↔ P 139693985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 15521554 ≠ iter k 139693985 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 421: u = 99 + 421*128 = 53987, B = 31096594, arrivals 152/144. -/
theorem cell6_arrivals :
    iter 152 31096594 = 1 ∧ iter 144 279869345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31096594 ↔ P 279869345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 31096594 = iter 151 279869345 := by
  decide +kernel
/-- Cell 7 at j = 421: u = 35 + 421*256 = 107811, B = 62099218, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 62099218 = 1 ∧ iter 191 558892961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62099218 ↔ P 558892961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 553241. -/
theorem cell7_meet : iter 29 62099218 = iter 29 558892961 := by
  decide +kernel
/-- Cell 8 at j = 421: u = 419 + 421*512 = 215971, B = 124399378, arrivals 222/222. -/
theorem cell8_arrivals :
    iter 222 124399378 = 1 ∧ iter 222 1119594401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124399378 ↔ P 1119594401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 5910779. -/
theorem cell8_meet : iter 25 124399378 = iter 25 1119594401 := by
  decide +kernel
/-- Cell 9 at j = 421: u = 675 + 421*1024 = 431779, B = 248704786, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 248704786 = 1 ∧ iter 185 2238343073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248704786 ↔ P 2238343073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 3323558. -/
theorem cell9_meet : iter 30 248704786 = iter 30 2238343073 := by
  decide +kernel
/-- Cell 10 at j = 421: u = 163 + 421*2048 = 862371, B = 496725778, arrivals 194/124. -/
theorem cell10_arrivals :
    iter 194 496725778 = 1 ∧ iter 124 4470532001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496725778 ↔ P 4470532001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 496725778 = iter 193 4470532001 := by
  decide +kernel
/-- Cell 11 at j = 421: u = 1187 + 421*4096 = 1725603, B = 993947410, arrivals 122/130. -/
theorem cell11_arrivals :
    iter 122 993947410 = 1 ∧ iter 130 8945526689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993947410 ↔ P 8945526689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 993947410 = iter 129 8945526689 := by
  decide +kernel
/-- Cell 12 at j = 421: u = 7331 + 421*8192 = 3456163, B = 1990749970, arrivals 169/299. -/
theorem cell12_arrivals :
    iter 169 1990749970 = 1 ∧ iter 299 17916749729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1990749970 ↔ P 17916749729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 298, value 2. -/
theorem cell12_meet : iter 298 1990749970 = iter 298 17916749729 := by
  decide +kernel
/-- Cell 13 at j = 421: u = 3235 + 421*16384 = 6900899, B = 3974917906, arrivals 132/113. -/
theorem cell13_arrivals :
    iter 132 3974917906 = 1 ∧ iter 113 35774261153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3974917906 ↔ P 35774261153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3974917906 ≠ iter k 35774261153 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 421: u = 11427 + 421*32768 = 13806755, B = 7952690962, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 7952690962 = 1 ∧ iter 190 71574218657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7952690962 ↔ P 71574218657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 79, value 479864. -/
theorem cell14_meet : iter 79 7952690962 = iter 79 71574218657 := by
  decide +kernel
/-- Cell 16 at j = 421: u = 27811 + 421*131072 = 55209123, B = 31800454930, arrivals 200/135. -/
theorem cell16_arrivals :
    iter 200 31800454930 = 1 ∧ iter 135 286204094369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31800454930 ↔ P 286204094369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 31800454930 ≠ iter k 286204094369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 421: u = 224419 + 421*262144 = 110587043, B = 63698136850, arrivals 155/231. -/
theorem cell17_arrivals :
    iter 155 63698136850 = 1 ∧ iter 231 573283231649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63698136850 ↔ P 573283231649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 63698136850 = iter 230 573283231649 := by
  decide +kernel
/-- Cell 18 at j = 421: u = 93347 + 421*524288 = 220818595, B = 127191510802, arrivals 221/221. -/
theorem cell18_arrivals :
    iter 221 127191510802 = 1 ∧ iter 221 1144723597217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127191510802 ↔ P 1144723597217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 146, value 290. -/
theorem cell18_meet : iter 146 127191510802 = iter 146 1144723597217 := by
  decide +kernel
/-- Cell 28 at j = 421: u = 409824419 + 421*452984832 = 191116438691, B = 110083068686098, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 110083068686098 = 1 ∧ iter 207 990747618174881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110083068686098 ↔ P 990747618174881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 122, value 877682. -/
theorem cell28_meet : iter 122 110083068686098 = iter 122 990747618174881 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 421: [2, 5, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1944082 ≠ iter k 17496737 ∧
    iter k 15521554 ≠ iter k 139693985 ∧
    iter k 3974917906 ≠ iter k 35774261153 ∧
    iter k 31800454930 ≠ iter k 286204094369 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ421
