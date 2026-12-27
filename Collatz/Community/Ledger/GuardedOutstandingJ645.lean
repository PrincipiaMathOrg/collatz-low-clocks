set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 645.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 645, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 645 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 645.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ645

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










/-- Cell 0 at j = 645: u = 0 + 645*2 = 1290, B = 743122, arrivals 137/126. -/
theorem cell0_arrivals :
    iter 137 743122 = 1 ∧ iter 126 6688097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743122 ↔ P 6688097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 743122 ≠ iter k 6688097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 645: u = 1 + 645*4 = 2581, B = 1486738, arrivals 46/111. -/
theorem cell1_arrivals :
    iter 46 1486738 = 1 ∧ iter 111 13380641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1486738 ↔ P 13380641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1486738 ≠ iter k 13380641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 645: u = 7 + 645*8 = 5167, B = 2976274, arrivals 96/82. -/
theorem cell2_arrivals :
    iter 96 2976274 = 1 ∧ iter 82 26786465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2976274 ↔ P 26786465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 95, value 2. -/
theorem cell2_meet : iter 95 2976274 = iter 95 26786465 := by
  decide +kernel
/-- Cell 3 at j = 645: u = 11 + 645*16 = 10331, B = 5950738, arrivals 113/167. -/
theorem cell3_arrivals :
    iter 113 5950738 = 1 ∧ iter 167 53556641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5950738 ↔ P 53556641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 166, value 2. -/
theorem cell3_meet : iter 166 5950738 = iter 166 53556641 := by
  decide +kernel
/-- Cell 4 at j = 645: u = 19 + 645*32 = 20659, B = 11899666, arrivals 187/114. -/
theorem cell4_arrivals :
    iter 187 11899666 = 1 ∧ iter 114 107096993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11899666 ↔ P 107096993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11899666 ≠ iter k 107096993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 645: u = 3 + 645*64 = 41283, B = 23779090, arrivals 131/112. -/
theorem cell5_arrivals :
    iter 131 23779090 = 1 ∧ iter 112 214011809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23779090 ↔ P 214011809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 23779090 ≠ iter k 214011809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 645: u = 99 + 645*128 = 82659, B = 47611666, arrivals 70/86. -/
theorem cell6_arrivals :
    iter 70 47611666 = 1 ∧ iter 86 428504993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47611666 ↔ P 428504993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 85, value 2. -/
theorem cell6_meet : iter 85 47611666 = iter 85 428504993 := by
  decide +kernel
/-- Cell 7 at j = 645: u = 35 + 645*256 = 165155, B = 95129362, arrivals 190/190. -/
theorem cell7_arrivals :
    iter 190 95129362 = 1 ∧ iter 190 856164257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95129362 ↔ P 856164257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 94, value 3449. -/
theorem cell7_meet : iter 94 95129362 = iter 94 856164257 := by
  decide +kernel
/-- Cell 8 at j = 645: u = 419 + 645*512 = 330659, B = 190459666, arrivals 118/145. -/
theorem cell8_arrivals :
    iter 118 190459666 = 1 ∧ iter 145 1714136993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190459666 ↔ P 1714136993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 190459666 ≠ iter k 1714136993 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 645: u = 675 + 645*1024 = 661155, B = 380825362, arrivals 192/192. -/
theorem cell9_arrivals :
    iter 192 380825362 = 1 ∧ iter 192 3427428257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380825362 ↔ P 3427428257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 62, value 153020. -/
theorem cell9_meet : iter 62 380825362 = iter 62 3427428257 := by
  decide +kernel
/-- Cell 10 at j = 645: u = 163 + 645*2048 = 1321123, B = 760966930, arrivals 147/174. -/
theorem cell10_arrivals :
    iter 147 760966930 = 1 ∧ iter 174 6848702369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760966930 ↔ P 6848702369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 760966930 ≠ iter k 6848702369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 645: u = 1187 + 645*4096 = 2643107, B = 1522429714, arrivals 121/178. -/
theorem cell11_arrivals :
    iter 121 1522429714 = 1 ∧ iter 178 13701867425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1522429714 ↔ P 13701867425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1522429714 ≠ iter k 13701867425 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 645: u = 7331 + 645*8192 = 5291171, B = 3047714578, arrivals 195/214. -/
theorem cell12_arrivals :
    iter 195 3047714578 = 1 ∧ iter 214 27429431201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3047714578 ↔ P 27429431201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3047714578 ≠ iter k 27429431201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 645: u = 3235 + 645*16384 = 10570915, B = 6088847122, arrivals 177/215. -/
theorem cell13_arrivals :
    iter 177 6088847122 = 1 ∧ iter 215 54799624097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6088847122 ↔ P 54799624097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 214, value 2. -/
theorem cell13_meet : iter 214 6088847122 = iter 214 54799624097 := by
  decide +kernel
/-- Cell 14 at j = 645: u = 11427 + 645*32768 = 21146787, B = 12180549394, arrivals 124/124. -/
theorem cell14_arrivals :
    iter 124 12180549394 = 1 ∧ iter 124 109624944545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12180549394 ↔ P 109624944545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 95, value 911. -/
theorem cell14_meet : iter 95 12180549394 = iter 95 109624944545 := by
  decide +kernel
/-- Cell 16 at j = 645: u = 27811 + 645*131072 = 84569251, B = 48711888658, arrivals 199/199. -/
theorem cell16_arrivals :
    iter 199 48711888658 = 1 ∧ iter 199 438406997921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48711888658 ↔ P 438406997921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 89, value 77501. -/
theorem cell16_meet : iter 89 48711888658 = iter 89 438406997921 := by
  decide +kernel
/-- Cell 17 at j = 645: u = 224419 + 645*262144 = 169307299, B = 97521004306, arrivals 181/146. -/
theorem cell17_arrivals :
    iter 181 97521004306 = 1 ∧ iter 146 877689038753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97521004306 ↔ P 877689038753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 97521004306 ≠ iter k 877689038753 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 645: u = 93347 + 645*524288 = 338259107, B = 194837245714, arrivals 239/258. -/
theorem cell18_arrivals :
    iter 239 194837245714 = 1 ∧ iter 258 1753535211425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194837245714 ↔ P 1753535211425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 194837245714 ≠ iter k 1753535211425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 645: u = 409824419 + 645*452984832 = 292585041059, B = 168528983650066, arrivals 206/187. -/
theorem cell28_arrivals :
    iter 206 168528983650066 = 1 ∧ iter 187 1516760852850593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168528983650066 ↔ P 1516760852850593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 168528983650066 ≠ iter k 1516760852850593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 645: [0, 1, 4, 5, 8, 10, 11, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 743122 ≠ iter k 6688097 ∧
    iter k 1486738 ≠ iter k 13380641 ∧
    iter k 11899666 ≠ iter k 107096993 ∧
    iter k 23779090 ≠ iter k 214011809 ∧
    iter k 190459666 ≠ iter k 1714136993 ∧
    iter k 760966930 ≠ iter k 6848702369 ∧
    iter k 1522429714 ≠ iter k 13701867425 ∧
    iter k 3047714578 ≠ iter k 27429431201 ∧
    iter k 97521004306 ≠ iter k 877689038753 ∧
    iter k 194837245714 ≠ iter k 1753535211425 ∧
    iter k 168528983650066 ≠ iter k 1516760852850593 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ645
