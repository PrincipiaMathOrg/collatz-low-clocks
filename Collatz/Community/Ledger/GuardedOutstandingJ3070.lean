set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3070.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3070, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3070 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3070.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3070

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










/-- Cell 0 at j = 3070: u = 0 + 3070*2 = 6140, B = 3536722, arrivals 171/87. -/
theorem cell0_arrivals :
    iter 171 3536722 = 1 ∧ iter 87 31830497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3536722 ↔ P 31830497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3536722 = iter 170 31830497 := by
  decide +kernel
/-- Cell 1 at j = 3070: u = 1 + 3070*4 = 12281, B = 7073938, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 7073938 = 1 ∧ iter 115 63665441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7073938 ↔ P 63665441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 336116. -/
theorem cell1_meet : iter 25 7073938 = iter 25 63665441 := by
  decide +kernel
/-- Cell 2 at j = 3070: u = 7 + 3070*8 = 24567, B = 14150674, arrivals 116/146. -/
theorem cell2_arrivals :
    iter 116 14150674 = 1 ∧ iter 146 127356065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14150674 ↔ P 127356065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 14150674 = iter 145 127356065 := by
  decide +kernel
/-- Cell 3 at j = 3070: u = 11 + 3070*16 = 49131, B = 28299538, arrivals 174/193. -/
theorem cell3_arrivals :
    iter 174 28299538 = 1 ∧ iter 193 254695841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28299538 ↔ P 254695841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28299538 ≠ iter k 254695841 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3070: u = 19 + 3070*32 = 98259, B = 56597266, arrivals 118/91. -/
theorem cell4_arrivals :
    iter 118 56597266 = 1 ∧ iter 91 509375393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56597266 ↔ P 509375393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56597266 ≠ iter k 509375393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3070: u = 3 + 3070*64 = 196483, B = 113174290, arrivals 176/176. -/
theorem cell5_arrivals :
    iter 176 113174290 = 1 ∧ iter 176 1018568609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113174290 ↔ P 1018568609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 239267. -/
theorem cell5_meet : iter 39 113174290 = iter 39 1018568609 := by
  decide +kernel
/-- Cell 6 at j = 3070: u = 99 + 3070*128 = 393059, B = 226402066, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 226402066 = 1 ∧ iter 93 2037618593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226402066 ↔ P 2037618593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 60, value 4493. -/
theorem cell6_meet : iter 60 226402066 = iter 60 2037618593 := by
  decide +kernel
/-- Cell 7 at j = 3070: u = 35 + 3070*256 = 785955, B = 452710162, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 452710162 = 1 ∧ iter 151 4074391457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452710162 ↔ P 4074391457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 1344395. -/
theorem cell7_meet : iter 29 452710162 = iter 29 4074391457 := by
  decide +kernel
/-- Cell 8 at j = 3070: u = 419 + 3070*512 = 1572259, B = 905621266, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 905621266 = 1 ∧ iter 152 8150591393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905621266 ↔ P 8150591393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 101997434. -/
theorem cell8_meet : iter 19 905621266 = iter 19 8150591393 := by
  decide +kernel
/-- Cell 9 at j = 3070: u = 675 + 3070*1024 = 3144355, B = 1811148562, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1811148562 = 1 ∧ iter 153 16300337057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1811148562 ↔ P 16300337057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 938. -/
theorem cell9_meet : iter 135 1811148562 = iter 135 16300337057 := by
  decide +kernel
/-- Cell 10 at j = 3070: u = 163 + 3070*2048 = 6287523, B = 3621613330, arrivals 108/181. -/
theorem cell10_arrivals :
    iter 108 3621613330 = 1 ∧ iter 181 32594519969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3621613330 ↔ P 32594519969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3621613330 ≠ iter k 32594519969 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3070: u = 1187 + 3070*4096 = 12575907, B = 7243722514, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 7243722514 = 1 ∧ iter 182 65193502625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7243722514 ↔ P 65193502625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 12100151. -/
theorem cell11_meet : iter 33 7243722514 = iter 33 65193502625 := by
  decide +kernel
/-- Cell 12 at j = 3070: u = 7331 + 3070*8192 = 25156771, B = 14490300178, arrivals 118/126. -/
theorem cell12_arrivals :
    iter 118 14490300178 = 1 ∧ iter 126 130412701601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14490300178 ↔ P 130412701601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 2. -/
theorem cell12_meet : iter 125 14490300178 = iter 125 130412701601 := by
  decide +kernel
/-- Cell 13 at j = 3070: u = 3235 + 3070*16384 = 50302115, B = 28974018322, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 28974018322 = 1 ∧ iter 157 260766164897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28974018322 ↔ P 260766164897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 24529736. -/
theorem cell13_meet : iter 53 28974018322 = iter 53 260766164897 := by
  decide +kernel
/-- Cell 14 at j = 3070: u = 11427 + 3070*32768 = 100609187, B = 57950891794, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 57950891794 = 1 ∧ iter 204 521558026145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57950891794 ↔ P 521558026145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 2725661. -/
theorem cell14_meet : iter 54 57950891794 = iter 54 521558026145 := by
  decide +kernel
/-- Cell 16 at j = 3070: u = 27811 + 3070*131072 = 402418851, B = 231793258258, arrivals 439/168. -/
theorem cell16_arrivals :
    iter 439 231793258258 = 1 ∧ iter 168 2086139324321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231793258258 ↔ P 2086139324321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 231793258258 ≠ iter k 2086139324321 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3070: u = 224419 + 3070*262144 = 805006499, B = 463683743506, arrivals 150/207. -/
theorem cell17_arrivals :
    iter 150 463683743506 = 1 ∧ iter 207 4173153691553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463683743506 ↔ P 4173153691553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 463683743506 ≠ iter k 4173153691553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3070: u = 93347 + 3070*524288 = 1609657507, B = 927162724114, arrivals 162/170. -/
theorem cell18_arrivals :
    iter 162 927162724114 = 1 ∧ iter 170 8344464517025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927162724114 ↔ P 8344464517025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 927162724114 = iter 169 8344464517025 := by
  decide +kernel
/-- Cell 28 at j = 3070: u = 409824419 + 3070*452984832 = 1391073258659, B = 801258196987666, arrivals 140/140. -/
theorem cell28_arrivals :
    iter 140 801258196987666 = 1 ∧ iter 140 7211323772888993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801258196987666 ↔ P 7211323772888993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 99, value 3734732. -/
theorem cell28_meet : iter 99 801258196987666 = iter 99 7211323772888993 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3070: [3, 4, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28299538 ≠ iter k 254695841 ∧
    iter k 56597266 ≠ iter k 509375393 ∧
    iter k 3621613330 ≠ iter k 32594519969 ∧
    iter k 231793258258 ≠ iter k 2086139324321 ∧
    iter k 463683743506 ≠ iter k 4173153691553 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3070
