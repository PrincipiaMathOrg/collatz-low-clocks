set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2851.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2851, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2851 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2851.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2851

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










/-- Cell 0 at j = 2851: u = 0 + 2851*2 = 5702, B = 3284434, arrivals 112/201. -/
theorem cell0_arrivals :
    iter 112 3284434 = 1 ∧ iter 201 29559905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3284434 ↔ P 29559905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3284434 ≠ iter k 29559905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2851: u = 1 + 2851*4 = 11405, B = 6569362, arrivals 137/72. -/
theorem cell1_arrivals :
    iter 137 6569362 = 1 ∧ iter 72 59124257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6569362 ↔ P 59124257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6569362 ≠ iter k 59124257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2851: u = 7 + 2851*8 = 22815, B = 13141522, arrivals 119/111. -/
theorem cell2_arrivals :
    iter 119 13141522 = 1 ∧ iter 111 118273697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13141522 ↔ P 118273697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 13141522 = iter 118 118273697 := by
  decide +kernel
/-- Cell 3 at j = 2851: u = 11 + 2851*16 = 45627, B = 26281234, arrivals 131/139. -/
theorem cell3_arrivals :
    iter 131 26281234 = 1 ∧ iter 139 236531105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26281234 ↔ P 236531105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 26281234 = iter 138 236531105 := by
  decide +kernel
/-- Cell 4 at j = 2851: u = 19 + 2851*32 = 91251, B = 52560658, arrivals 75/132. -/
theorem cell4_arrivals :
    iter 75 52560658 = 1 ∧ iter 132 473045921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52560658 ↔ P 473045921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52560658 ≠ iter k 473045921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2851: u = 3 + 2851*64 = 182467, B = 105101074, arrivals 160/206. -/
theorem cell5_arrivals :
    iter 160 105101074 = 1 ∧ iter 206 945909665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105101074 ↔ P 945909665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 205, value 2. -/
theorem cell5_meet : iter 205 105101074 = iter 205 945909665 := by
  decide +kernel
/-- Cell 6 at j = 2851: u = 99 + 2851*128 = 365027, B = 210255634, arrivals 123/104. -/
theorem cell6_arrivals :
    iter 123 210255634 = 1 ∧ iter 104 1892300705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210255634 ↔ P 1892300705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 210255634 ≠ iter k 1892300705 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2851: u = 35 + 2851*256 = 729891, B = 420417298, arrivals 135/208. -/
theorem cell7_arrivals :
    iter 135 420417298 = 1 ∧ iter 208 3783755681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420417298 ↔ P 3783755681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 420417298 ≠ iter k 3783755681 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2851: u = 419 + 2851*512 = 1460131, B = 841035538, arrivals 136/209. -/
theorem cell8_arrivals :
    iter 136 841035538 = 1 ∧ iter 209 7569319841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841035538 ↔ P 7569319841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 841035538 ≠ iter k 7569319841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2851: u = 675 + 2851*1024 = 2920099, B = 1681977106, arrivals 80/210. -/
theorem cell9_arrivals :
    iter 80 1681977106 = 1 ∧ iter 210 15137793953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1681977106 ↔ P 15137793953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 209, value 2. -/
theorem cell9_meet : iter 209 1681977106 = iter 209 15137793953 := by
  decide +kernel
/-- Cell 10 at j = 2851: u = 163 + 2851*2048 = 5839011, B = 3363270418, arrivals 122/138. -/
theorem cell10_arrivals :
    iter 122 3363270418 = 1 ∧ iter 138 30269433761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3363270418 ↔ P 30269433761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3363270418 = iter 137 30269433761 := by
  decide +kernel
/-- Cell 11 at j = 2851: u = 1187 + 2851*4096 = 11678883, B = 6727036690, arrivals 139/212. -/
theorem cell11_arrivals :
    iter 139 6727036690 = 1 ∧ iter 212 60543330209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6727036690 ↔ P 60543330209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6727036690 ≠ iter k 60543330209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2851: u = 7331 + 2851*8192 = 23362723, B = 13456928530, arrivals 83/129. -/
theorem cell12_arrivals :
    iter 83 13456928530 = 1 ∧ iter 129 121112356769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13456928530 ↔ P 121112356769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 2. -/
theorem cell12_meet : iter 128 13456928530 = iter 128 121112356769 := by
  decide +kernel
/-- Cell 13 at j = 2851: u = 3235 + 2851*16384 = 46714019, B = 26907275026, arrivals 125/214. -/
theorem cell13_arrivals :
    iter 125 26907275026 = 1 ∧ iter 214 242165475233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26907275026 ↔ P 242165475233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26907275026 ≠ iter k 242165475233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2851: u = 11427 + 2851*32768 = 93432995, B = 53817405202, arrivals 169/161. -/
theorem cell14_arrivals :
    iter 169 53817405202 = 1 ∧ iter 161 484356646817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53817405202 ↔ P 484356646817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 53817405202 = iter 168 484356646817 := by
  decide +kernel
/-- Cell 16 at j = 2851: u = 27811 + 2851*131072 = 373714083, B = 215259311890, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 215259311890 = 1 ∧ iter 128 1937333807009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215259311890 ↔ P 1937333807009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 639246539. -/
theorem cell16_meet : iter 29 215259311890 = iter 29 1937333807009 := by
  decide +kernel
/-- Cell 17 at j = 2851: u = 224419 + 2851*262144 = 747596963, B = 430615850770, arrivals 134/283. -/
theorem cell17_arrivals :
    iter 134 430615850770 = 1 ∧ iter 283 3875542656929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430615850770 ↔ P 3875542656929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 430615850770 ≠ iter k 3875542656929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2851: u = 93347 + 2851*524288 = 1494838435, B = 861026938642, arrivals 219/200. -/
theorem cell18_arrivals :
    iter 219 861026938642 = 1 ∧ iter 200 7749242447777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861026938642 ↔ P 7749242447777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 861026938642 ≠ iter k 7749242447777 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2851: u = 409824419 + 2851*452984832 = 1291869580451, B = 744116878339858, arrivals 251/235. -/
theorem cell28_arrivals :
    iter 251 744116878339858 = 1 ∧ iter 235 6697051905058721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 744116878339858 ↔ P 6697051905058721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 744116878339858 = iter 250 6697051905058721 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2851: [0, 1, 4, 6, 7, 8, 11, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3284434 ≠ iter k 29559905 ∧
    iter k 6569362 ≠ iter k 59124257 ∧
    iter k 52560658 ≠ iter k 473045921 ∧
    iter k 210255634 ≠ iter k 1892300705 ∧
    iter k 420417298 ≠ iter k 3783755681 ∧
    iter k 841035538 ≠ iter k 7569319841 ∧
    iter k 6727036690 ≠ iter k 60543330209 ∧
    iter k 26907275026 ≠ iter k 242165475233 ∧
    iter k 430615850770 ≠ iter k 3875542656929 ∧
    iter k 861026938642 ≠ iter k 7749242447777 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2851
