set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1582.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1582, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1582 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1582.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1582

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










/-- Cell 0 at j = 1582: u = 0 + 1582*2 = 3164, B = 1822546, arrivals 124/59. -/
theorem cell0_arrivals :
    iter 124 1822546 = 1 ∧ iter 59 16402913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1822546 ↔ P 16402913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1822546 ≠ iter k 16402913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1582: u = 1 + 1582*4 = 6329, B = 3645586, arrivals 133/87. -/
theorem cell1_arrivals :
    iter 133 3645586 = 1 ∧ iter 87 32810273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3645586 ↔ P 32810273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 132, value 2. -/
theorem cell1_meet : iter 132 3645586 = iter 132 32810273 := by
  decide +kernel
/-- Cell 2 at j = 1582: u = 7 + 1582*8 = 12663, B = 7293970, arrivals 153/115. -/
theorem cell2_arrivals :
    iter 153 7293970 = 1 ∧ iter 115 65645729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7293970 ↔ P 65645729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 152, value 2. -/
theorem cell2_meet : iter 152 7293970 = iter 152 65645729 := by
  decide +kernel
/-- Cell 3 at j = 1582: u = 11 + 1582*16 = 25323, B = 14586130, arrivals 78/146. -/
theorem cell3_arrivals :
    iter 78 14586130 = 1 ∧ iter 146 131275169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14586130 ↔ P 131275169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 145, value 2. -/
theorem cell3_meet : iter 145 14586130 = iter 145 131275169 := by
  decide +kernel
/-- Cell 4 at j = 1582: u = 19 + 1582*32 = 50643, B = 29170450, arrivals 63/128. -/
theorem cell4_arrivals :
    iter 63 29170450 = 1 ∧ iter 128 262534049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29170450 ↔ P 262534049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29170450 ≠ iter k 262534049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1582: u = 3 + 1582*64 = 101251, B = 58320658, arrivals 80/80. -/
theorem cell5_arrivals :
    iter 80 58320658 = 1 ∧ iter 80 524885921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58320658 ↔ P 524885921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 3694772. -/
theorem cell5_meet : iter 23 58320658 = iter 23 524885921 := by
  decide +kernel
/-- Cell 6 at j = 1582: u = 99 + 1582*128 = 202595, B = 116694802, arrivals 149/195. -/
theorem cell6_arrivals :
    iter 149 116694802 = 1 ∧ iter 195 1050253217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116694802 ↔ P 1050253217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 194, value 2. -/
theorem cell6_meet : iter 194 116694802 = iter 194 1050253217 := by
  decide +kernel
/-- Cell 7 at j = 1582: u = 35 + 1582*256 = 405027, B = 233295634, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 233295634 = 1 ∧ iter 134 2099660705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233295634 ↔ P 2099660705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 2078426. -/
theorem cell7_meet : iter 29 233295634 = iter 29 2099660705 := by
  decide +kernel
/-- Cell 8 at j = 1582: u = 419 + 1582*512 = 810403, B = 466792210, arrivals 67/67. -/
theorem cell8_arrivals :
    iter 67 466792210 = 1 ∧ iter 67 4201129889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466792210 ↔ P 4201129889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 52573421. -/
theorem cell8_meet : iter 19 466792210 = iter 19 4201129889 := by
  decide +kernel
/-- Cell 9 at j = 1582: u = 675 + 1582*1024 = 1620643, B = 933490450, arrivals 152/152. -/
theorem cell9_arrivals :
    iter 152 933490450 = 1 ∧ iter 152 8401414049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933490450 ↔ P 8401414049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 95, value 1883. -/
theorem cell9_meet : iter 95 933490450 = iter 95 8401414049 := by
  decide +kernel
/-- Cell 10 at j = 1582: u = 163 + 1582*2048 = 3240099, B = 1866297106, arrivals 134/172. -/
theorem cell10_arrivals :
    iter 134 1866297106 = 1 ∧ iter 172 16796673953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1866297106 ↔ P 16796673953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 171, value 2. -/
theorem cell10_meet : iter 171 1866297106 = iter 171 16796673953 := by
  decide +kernel
/-- Cell 11 at j = 1582: u = 1187 + 1582*4096 = 6481059, B = 3733090066, arrivals 97/138. -/
theorem cell11_arrivals :
    iter 97 3733090066 = 1 ∧ iter 138 33597810593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3733090066 ↔ P 33597810593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3733090066 ≠ iter k 33597810593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1582: u = 7331 + 1582*8192 = 12967075, B = 7469035282, arrivals 163/163. -/
theorem cell12_arrivals :
    iter 163 7469035282 = 1 ∧ iter 163 67221317537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7469035282 ↔ P 67221317537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 57, value 43913. -/
theorem cell12_meet : iter 57 7469035282 = iter 57 67221317537 := by
  decide +kernel
/-- Cell 13 at j = 1582: u = 3235 + 1582*16384 = 25922723, B = 14931488530, arrivals 164/164. -/
theorem cell13_arrivals :
    iter 164 14931488530 = 1 ∧ iter 164 134383396769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14931488530 ↔ P 134383396769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 3745532. -/
theorem cell13_meet : iter 50 14931488530 = iter 50 134383396769 := by
  decide +kernel
/-- Cell 14 at j = 1582: u = 11427 + 1582*32768 = 51850403, B = 29865832210, arrivals 100/230. -/
theorem cell14_arrivals :
    iter 100 29865832210 = 1 ∧ iter 230 268792489889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29865832210 ↔ P 268792489889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 229, value 2. -/
theorem cell14_meet : iter 229 29865832210 = iter 229 268792489889 := by
  decide +kernel
/-- Cell 16 at j = 1582: u = 27811 + 1582*131072 = 207383715, B = 119453019922, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 119453019922 = 1 ∧ iter 143 1075077179297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119453019922 ↔ P 1075077179297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 149653667. -/
theorem cell16_meet : iter 35 119453019922 = iter 35 1075077179297 := by
  decide +kernel
/-- Cell 17 at j = 1582: u = 224419 + 1582*262144 = 414936227, B = 239003266834, arrivals 149/271. -/
theorem cell17_arrivals :
    iter 149 239003266834 = 1 ∧ iter 271 2151029401505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239003266834 ↔ P 2151029401505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 270, value 2. -/
theorem cell17_meet : iter 270 239003266834 = iter 270 2151029401505 := by
  decide +kernel
/-- Cell 18 at j = 1582: u = 93347 + 1582*524288 = 829516963, B = 477801770770, arrivals 234/229. -/
theorem cell18_arrivals :
    iter 234 477801770770 = 1 ∧ iter 229 4300215936929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477801770770 ↔ P 4300215936929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 477801770770 ≠ iter k 4300215936929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1582: u = 409824419 + 1582*452984832 = 717031828643, B = 413010333298450, arrivals 185/185. -/
theorem cell28_arrivals :
    iter 185 413010333298450 = 1 ∧ iter 185 3717092999686049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413010333298450 ↔ P 3717092999686049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 102, value 19491392. -/
theorem cell28_meet : iter 102 413010333298450 = iter 102 3717092999686049 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1582: [0, 4, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1822546 ≠ iter k 16402913 ∧
    iter k 29170450 ≠ iter k 262534049 ∧
    iter k 3733090066 ≠ iter k 33597810593 ∧
    iter k 477801770770 ≠ iter k 4300215936929 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1582
