set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2536.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2536, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2536 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2536.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2536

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










/-- Cell 0 at j = 2536: u = 0 + 2536*2 = 5072, B = 2921554, arrivals 66/231. -/
theorem cell0_arrivals :
    iter 66 2921554 = 1 ∧ iter 231 26293985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2921554 ↔ P 26293985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2921554 ≠ iter k 26293985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2536: u = 1 + 2536*4 = 10145, B = 5843602, arrivals 113/132. -/
theorem cell1_arrivals :
    iter 113 5843602 = 1 ∧ iter 132 52592417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5843602 ↔ P 52592417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5843602 ≠ iter k 52592417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2536: u = 7 + 2536*8 = 20295, B = 11690002, arrivals 117/103. -/
theorem cell2_arrivals :
    iter 117 11690002 = 1 ∧ iter 103 105210017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11690002 ↔ P 105210017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 116, value 2. -/
theorem cell2_meet : iter 116 11690002 = iter 116 105210017 := by
  decide +kernel
/-- Cell 3 at j = 2536: u = 11 + 2536*16 = 40587, B = 23378194, arrivals 234/150. -/
theorem cell3_arrivals :
    iter 234 23378194 = 1 ∧ iter 150 210403745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23378194 ↔ P 210403745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 233, value 2. -/
theorem cell3_meet : iter 233 23378194 = iter 233 210403745 := by
  decide +kernel
/-- Cell 4 at j = 2536: u = 19 + 2536*32 = 81171, B = 46754578, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 46754578 = 1 ∧ iter 135 420791201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46754578 ↔ P 420791201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 750611. -/
theorem cell4_meet : iter 44 46754578 = iter 44 420791201 := by
  decide +kernel
/-- Cell 5 at j = 2536: u = 3 + 2536*64 = 162307, B = 93488914, arrivals 136/136. -/
theorem cell5_arrivals :
    iter 136 93488914 = 1 ∧ iter 136 841400225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93488914 ↔ P 841400225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 71, value 1982. -/
theorem cell5_meet : iter 71 93488914 = iter 71 841400225 := by
  decide +kernel
/-- Cell 6 at j = 2536: u = 99 + 2536*128 = 324707, B = 187031314, arrivals 88/107. -/
theorem cell6_arrivals :
    iter 88 187031314 = 1 ∧ iter 107 1683281825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187031314 ↔ P 1683281825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 187031314 ≠ iter k 1683281825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2536: u = 35 + 2536*256 = 649251, B = 373968658, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 373968658 = 1 ∧ iter 146 3365717921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373968658 ↔ P 3365717921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37439093. -/
theorem cell7_meet : iter 16 373968658 = iter 16 3365717921 := by
  decide +kernel
/-- Cell 8 at j = 2536: u = 419 + 2536*512 = 1298851, B = 748138258, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 748138258 = 1 ∧ iter 139 6733244321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748138258 ↔ P 6733244321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 56173727. -/
theorem cell8_meet : iter 18 748138258 = iter 18 6733244321 := by
  decide +kernel
/-- Cell 9 at j = 2536: u = 675 + 2536*1024 = 2597539, B = 1496182546, arrivals 213/213. -/
theorem cell9_arrivals :
    iter 213 1496182546 = 1 ∧ iter 213 13465642913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1496182546 ↔ P 13465642913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 47393606. -/
theorem cell9_meet : iter 24 1496182546 = iter 24 13465642913 := by
  decide +kernel
/-- Cell 10 at j = 2536: u = 163 + 2536*2048 = 5193891, B = 2991681298, arrivals 76/225. -/
theorem cell10_arrivals :
    iter 76 2991681298 = 1 ∧ iter 225 26925131681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2991681298 ↔ P 26925131681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2991681298 ≠ iter k 26925131681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2536: u = 1187 + 2536*4096 = 10388643, B = 5983858450, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 5983858450 = 1 ∧ iter 115 53854726049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5983858450 ↔ P 53854726049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 59973797. -/
theorem cell11_meet : iter 32 5983858450 = iter 32 53854726049 := by
  decide +kernel
/-- Cell 12 at j = 2536: u = 7331 + 2536*8192 = 20782243, B = 11970572050, arrivals 243/86. -/
theorem cell12_arrivals :
    iter 243 11970572050 = 1 ∧ iter 86 107735148449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11970572050 ↔ P 107735148449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11970572050 ≠ iter k 107735148449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2536: u = 3235 + 2536*16384 = 41553059, B = 23934562066, arrivals 160/144. -/
theorem cell13_arrivals :
    iter 160 23934562066 = 1 ∧ iter 144 215411058593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23934562066 ↔ P 215411058593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 23934562066 = iter 159 215411058593 := by
  decide +kernel
/-- Cell 14 at j = 2536: u = 11427 + 2536*32768 = 83111075, B = 47871979282, arrivals 118/118. -/
theorem cell14_arrivals :
    iter 118 47871979282 = 1 ∧ iter 118 430847813537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47871979282 ↔ P 430847813537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 179925563. -/
theorem cell14_meet : iter 35 47871979282 = iter 35 430847813537 := by
  decide +kernel
/-- Cell 16 at j = 2536: u = 27811 + 2536*131072 = 332426403, B = 191477608210, arrivals 117/231. -/
theorem cell16_arrivals :
    iter 117 191477608210 = 1 ∧ iter 231 1723298473889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191477608210 ↔ P 1723298473889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 230, value 2. -/
theorem cell16_meet : iter 230 191477608210 = iter 230 1723298473889 := by
  decide +kernel
/-- Cell 17 at j = 2536: u = 224419 + 2536*262144 = 665021603, B = 383052443410, arrivals 164/164. -/
theorem cell17_arrivals :
    iter 164 383052443410 = 1 ∧ iter 164 3447471990689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383052443410 ↔ P 3447471990689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 1014572. -/
theorem cell17_meet : iter 74 383052443410 = iter 74 3447471990689 := by
  decide +kernel
/-- Cell 18 at j = 2536: u = 93347 + 2536*524288 = 1329687715, B = 765900123922, arrivals 119/149. -/
theorem cell18_arrivals :
    iter 119 765900123922 = 1 ∧ iter 149 6893101115297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765900123922 ↔ P 6893101115297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 148, value 2. -/
theorem cell18_meet : iter 148 765900123922 = iter 148 6893101115297 := by
  decide +kernel
/-- Cell 28 at j = 2536: u = 409824419 + 2536*452984832 = 1149179358371, B = 661927310421778, arrivals 265/265. -/
theorem cell28_arrivals :
    iter 265 661927310421778 = 1 ∧ iter 265 5957345793796001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661927310421778 ↔ P 5957345793796001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 1049555894762. -/
theorem cell28_meet : iter 41 661927310421778 = iter 41 5957345793796001 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2536: [0, 1, 6, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2921554 ≠ iter k 26293985 ∧
    iter k 5843602 ≠ iter k 52592417 ∧
    iter k 187031314 ≠ iter k 1683281825 ∧
    iter k 2991681298 ≠ iter k 26925131681 ∧
    iter k 11970572050 ≠ iter k 107735148449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2536
