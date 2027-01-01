set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2918.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2918, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2918 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2918.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2918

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










/-- Cell 0 at j = 2918: u = 0 + 2918*2 = 5836, B = 3361618, arrivals 136/109. -/
theorem cell0_arrivals :
    iter 136 3361618 = 1 ∧ iter 109 30254561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3361618 ↔ P 30254561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3361618 ≠ iter k 30254561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2918: u = 1 + 2918*4 = 11673, B = 6723730, arrivals 221/221. -/
theorem cell1_arrivals :
    iter 221 6723730 = 1 ∧ iter 221 60513569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6723730 ↔ P 60513569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 567956. -/
theorem cell1_meet : iter 21 6723730 = iter 21 60513569 := by
  decide +kernel
/-- Cell 2 at j = 2918: u = 7 + 2918*8 = 23351, B = 13450258, arrivals 165/184. -/
theorem cell2_arrivals :
    iter 165 13450258 = 1 ∧ iter 184 121052321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13450258 ↔ P 121052321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13450258 ≠ iter k 121052321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2918: u = 11 + 2918*16 = 46699, B = 26898706, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 26898706 = 1 ∧ iter 147 242088353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26898706 ↔ P 242088353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 85, value 166394. -/
theorem cell3_meet : iter 85 26898706 = iter 85 242088353 := by
  decide +kernel
/-- Cell 4 at j = 2918: u = 19 + 2918*32 = 93395, B = 53795602, arrivals 167/162. -/
theorem cell4_arrivals :
    iter 167 53795602 = 1 ∧ iter 162 484160417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53795602 ↔ P 484160417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53795602 ≠ iter k 484160417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2918: u = 3 + 2918*64 = 186755, B = 107570962, arrivals 84/84. -/
theorem cell5_arrivals :
    iter 84 107570962 = 1 ∧ iter 84 968138657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107570962 ↔ P 968138657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 59, value 1424. -/
theorem cell5_meet : iter 59 107570962 = iter 59 968138657 := by
  decide +kernel
/-- Cell 6 at j = 2918: u = 99 + 2918*128 = 373603, B = 215195410, arrivals 150/169. -/
theorem cell6_arrivals :
    iter 150 215195410 = 1 ∧ iter 169 1936758689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215195410 ↔ P 1936758689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 215195410 ≠ iter k 1936758689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2918: u = 35 + 2918*256 = 747043, B = 430296850, arrivals 170/116. -/
theorem cell7_arrivals :
    iter 170 430296850 = 1 ∧ iter 116 3872671649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430296850 ↔ P 3872671649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 169, value 2. -/
theorem cell7_meet : iter 169 430296850 = iter 169 3872671649 := by
  decide +kernel
/-- Cell 8 at j = 2918: u = 419 + 2918*512 = 1494435, B = 860794642, arrivals 117/171. -/
theorem cell8_arrivals :
    iter 117 860794642 = 1 ∧ iter 171 7747151777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860794642 ↔ P 7747151777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 860794642 = iter 170 7747151777 := by
  decide +kernel
/-- Cell 9 at j = 2918: u = 675 + 2918*1024 = 2988707, B = 1721495314, arrivals 191/237. -/
theorem cell9_arrivals :
    iter 191 1721495314 = 1 ∧ iter 237 15493457825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1721495314 ↔ P 15493457825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 236, value 2. -/
theorem cell9_meet : iter 236 1721495314 = iter 236 15493457825 := by
  decide +kernel
/-- Cell 10 at j = 2918: u = 163 + 2918*2048 = 5976227, B = 3442306834, arrivals 127/238. -/
theorem cell10_arrivals :
    iter 127 3442306834 = 1 ∧ iter 238 30980761505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3442306834 ↔ P 30980761505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3442306834 ≠ iter k 30980761505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2918: u = 1187 + 2918*4096 = 11953315, B = 6885109522, arrivals 231/231. -/
theorem cell11_arrivals :
    iter 231 6885109522 = 1 ∧ iter 231 61965985697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6885109522 ↔ P 61965985697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 46004447. -/
theorem cell11_meet : iter 31 6885109522 = iter 31 61965985697 := by
  decide +kernel
/-- Cell 12 at j = 2918: u = 7331 + 2918*8192 = 23911587, B = 13773074194, arrivals 91/194. -/
theorem cell12_arrivals :
    iter 91 13773074194 = 1 ∧ iter 194 123957667745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13773074194 ↔ P 123957667745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13773074194 ≠ iter k 123957667745 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2918: u = 3235 + 2918*16384 = 47811747, B = 27539566354, arrivals 122/122. -/
theorem cell13_arrivals :
    iter 122 27539566354 = 1 ∧ iter 122 247856097185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27539566354 ↔ P 247856097185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 87, value 58421. -/
theorem cell13_meet : iter 87 27539566354 = iter 87 247856097185 := by
  decide +kernel
/-- Cell 14 at j = 2918: u = 11427 + 2918*32768 = 95628451, B = 55081987858, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 55081987858 = 1 ∧ iter 158 495737890721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55081987858 ↔ P 495737890721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 5829131. -/
theorem cell14_meet : iter 56 55081987858 = iter 56 495737890721 := by
  decide +kernel
/-- Cell 16 at j = 2918: u = 27811 + 2918*131072 = 382495907, B = 220317642514, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 220317642514 = 1 ∧ iter 114 1982858782625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220317642514 ↔ P 1982858782625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 51, value 9211034. -/
theorem cell16_meet : iter 51 220317642514 = iter 51 1982858782625 := by
  decide +kernel
/-- Cell 17 at j = 2918: u = 224419 + 2918*262144 = 765160611, B = 440732512018, arrivals 134/199. -/
theorem cell17_arrivals :
    iter 134 440732512018 = 1 ∧ iter 199 3966592608161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 440732512018 ↔ P 3966592608161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 440732512018 ≠ iter k 3966592608161 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2918: u = 93347 + 2918*524288 = 1529965731, B = 881260261138, arrivals 127/200. -/
theorem cell18_arrivals :
    iter 127 881260261138 = 1 ∧ iter 200 7931342350241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881260261138 ↔ P 7931342350241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 881260261138 ≠ iter k 7931342350241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2918: u = 409824419 + 2918*452984832 = 1322219564195, B = 761598468976402, arrivals 197/251. -/
theorem cell28_arrivals :
    iter 197 761598468976402 = 1 ∧ iter 251 6854386220787617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761598468976402 ↔ P 6854386220787617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 761598468976402 = iter 250 6854386220787617 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2918: [0, 2, 4, 6, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3361618 ≠ iter k 30254561 ∧
    iter k 13450258 ≠ iter k 121052321 ∧
    iter k 53795602 ≠ iter k 484160417 ∧
    iter k 215195410 ≠ iter k 1936758689 ∧
    iter k 3442306834 ≠ iter k 30980761505 ∧
    iter k 13773074194 ≠ iter k 123957667745 ∧
    iter k 440732512018 ≠ iter k 3966592608161 ∧
    iter k 881260261138 ≠ iter k 7931342350241 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2918
