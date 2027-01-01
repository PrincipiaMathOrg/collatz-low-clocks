set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4015.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4015, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4015 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4015.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4015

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










/-- Cell 0 at j = 4015: u = 0 + 4015*2 = 8030, B = 4625362, arrivals 165/165. -/
theorem cell0_arrivals :
    iter 165 4625362 = 1 ∧ iter 165 41628257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4625362 ↔ P 41628257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 219773. -/
theorem cell0_meet : iter 25 4625362 = iter 25 41628257 := by
  decide +kernel
/-- Cell 1 at j = 4015: u = 1 + 4015*4 = 16061, B = 9251218, arrivals 166/109. -/
theorem cell1_arrivals :
    iter 166 9251218 = 1 ∧ iter 109 83260961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9251218 ↔ P 83260961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9251218 ≠ iter k 83260961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4015: u = 7 + 4015*8 = 32127, B = 18505234, arrivals 148/94. -/
theorem cell2_arrivals :
    iter 148 18505234 = 1 ∧ iter 94 166547105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18505234 ↔ P 166547105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 18505234 = iter 147 166547105 := by
  decide +kernel
/-- Cell 3 at j = 4015: u = 11 + 4015*16 = 64251, B = 37008658, arrivals 95/149. -/
theorem cell3_arrivals :
    iter 95 37008658 = 1 ∧ iter 149 333077921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37008658 ↔ P 333077921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 37008658 = iter 148 333077921 := by
  decide +kernel
/-- Cell 4 at j = 4015: u = 19 + 4015*32 = 128499, B = 74015506, arrivals 96/169. -/
theorem cell4_arrivals :
    iter 96 74015506 = 1 ∧ iter 169 666139553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74015506 ↔ P 666139553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74015506 ≠ iter k 666139553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4015: u = 3 + 4015*64 = 256963, B = 148010770, arrivals 170/170. -/
theorem cell5_arrivals :
    iter 170 148010770 = 1 ∧ iter 170 1332096929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148010770 ↔ P 1332096929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 3168272. -/
theorem cell5_meet : iter 42 148010770 = iter 42 1332096929 := by
  decide +kernel
/-- Cell 6 at j = 4015: u = 99 + 4015*128 = 514019, B = 296075026, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 296075026 = 1 ∧ iter 98 2664675233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296075026 ↔ P 2664675233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 938918. -/
theorem cell6_meet : iter 40 296075026 = iter 40 2664675233 := by
  decide +kernel
/-- Cell 7 at j = 4015: u = 35 + 4015*256 = 1027875, B = 592056082, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 592056082 = 1 ∧ iter 172 5328504737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592056082 ↔ P 5328504737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 133363037. -/
theorem cell7_meet : iter 18 592056082 = iter 18 5328504737 := by
  decide +kernel
/-- Cell 8 at j = 4015: u = 419 + 4015*512 = 2056099, B = 1184313106, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1184313106 = 1 ∧ iter 100 10658817953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184313106 ↔ P 10658817953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 83, value 497. -/
theorem cell8_meet : iter 83 1184313106 = iter 83 10658817953 := by
  decide +kernel
/-- Cell 9 at j = 4015: u = 675 + 4015*1024 = 4112035, B = 2368532242, arrivals 82/131. -/
theorem cell9_arrivals :
    iter 82 2368532242 = 1 ∧ iter 131 21316790177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2368532242 ↔ P 21316790177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2368532242 ≠ iter k 21316790177 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4015: u = 163 + 4015*2048 = 8222883, B = 4736380690, arrivals 118/99. -/
theorem cell10_arrivals :
    iter 118 4736380690 = 1 ∧ iter 99 42627426209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4736380690 ↔ P 42627426209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4736380690 ≠ iter k 42627426209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4015: u = 1187 + 4015*4096 = 16446627, B = 9473257234, arrivals 157/195. -/
theorem cell11_arrivals :
    iter 157 9473257234 = 1 ∧ iter 195 85259315105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9473257234 ↔ P 85259315105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 9473257234 = iter 194 85259315105 := by
  decide +kernel
/-- Cell 12 at j = 4015: u = 7331 + 4015*8192 = 32898211, B = 18949369618, arrivals 150/150. -/
theorem cell12_arrivals :
    iter 150 18949369618 = 1 ∧ iter 150 170544326561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18949369618 ↔ P 170544326561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 68, value 3212174. -/
theorem cell12_meet : iter 68 18949369618 = iter 68 170544326561 := by
  decide +kernel
/-- Cell 13 at j = 4015: u = 3235 + 4015*16384 = 65784995, B = 37892157202, arrivals 121/186. -/
theorem cell13_arrivals :
    iter 121 37892157202 = 1 ∧ iter 186 341029414817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37892157202 ↔ P 341029414817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37892157202 ≠ iter k 341029414817 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4015: u = 11427 + 4015*32768 = 131574947, B = 75787169554, arrivals 103/136. -/
theorem cell14_arrivals :
    iter 103 75787169554 = 1 ∧ iter 136 682084525985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75787169554 ↔ P 682084525985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75787169554 ≠ iter k 682084525985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4015: u = 27811 + 4015*131072 = 526281891, B = 303138369298, arrivals 105/200. -/
theorem cell16_arrivals :
    iter 105 303138369298 = 1 ∧ iter 200 2728245323681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303138369298 ↔ P 2728245323681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 303138369298 ≠ iter k 2728245323681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4015: u = 224419 + 4015*262144 = 1052732579, B = 606373965586, arrivals 209/209. -/
theorem cell17_arrivals :
    iter 209 606373965586 = 1 ∧ iter 209 5457365690273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606373965586 ↔ P 5457365690273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 37, value 189920036. -/
theorem cell17_meet : iter 37 606373965586 = iter 37 5457365690273 := by
  decide +kernel
/-- Cell 18 at j = 4015: u = 93347 + 4015*524288 = 2105109667, B = 1212543168274, arrivals 140/240. -/
theorem cell18_arrivals :
    iter 140 1212543168274 = 1 ∧ iter 240 10912888514465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212543168274 ↔ P 10912888514465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 239, value 2. -/
theorem cell18_meet : iter 239 1212543168274 = iter 239 10912888514465 := by
  decide +kernel
/-- Cell 28 at j = 4015: u = 409824419 + 4015*452984832 = 1819143924899, B = 1047826900741906, arrivals 242/215. -/
theorem cell28_arrivals :
    iter 242 1047826900741906 = 1 ∧ iter 215 9430442106677153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047826900741906 ↔ P 9430442106677153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1047826900741906 ≠ iter k 9430442106677153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4015: [1, 4, 9, 10, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9251218 ≠ iter k 83260961 ∧
    iter k 74015506 ≠ iter k 666139553 ∧
    iter k 2368532242 ≠ iter k 21316790177 ∧
    iter k 4736380690 ≠ iter k 42627426209 ∧
    iter k 37892157202 ≠ iter k 341029414817 ∧
    iter k 75787169554 ≠ iter k 682084525985 ∧
    iter k 303138369298 ≠ iter k 2728245323681 ∧
    iter k 1047826900741906 ≠ iter k 9430442106677153 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4015
