set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1711.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1711, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1711 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1711.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1711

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










/-- Cell 0 at j = 1711: u = 0 + 1711*2 = 3422, B = 1971154, arrivals 97/113. -/
theorem cell0_arrivals :
    iter 97 1971154 = 1 ∧ iter 113 17740385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1971154 ↔ P 17740385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 1971154 = iter 112 17740385 := by
  decide +kernel
/-- Cell 1 at j = 1711: u = 1 + 1711*4 = 6845, B = 3942802, arrivals 141/122. -/
theorem cell1_arrivals :
    iter 141 3942802 = 1 ∧ iter 122 35485217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3942802 ↔ P 35485217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3942802 ≠ iter k 35485217 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1711: u = 7 + 1711*8 = 13695, B = 7888402, arrivals 115/115. -/
theorem cell2_arrivals :
    iter 115 7888402 = 1 ∧ iter 115 70995617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7888402 ↔ P 70995617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 70, value 335. -/
theorem cell2_meet : iter 70 7888402 = iter 70 70995617 := by
  decide +kernel
/-- Cell 3 at j = 1711: u = 11 + 1711*16 = 27387, B = 15774994, arrivals 100/116. -/
theorem cell3_arrivals :
    iter 100 15774994 = 1 ∧ iter 116 141974945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15774994 ↔ P 141974945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 115, value 2. -/
theorem cell3_meet : iter 115 15774994 = iter 115 141974945 := by
  decide +kernel
/-- Cell 4 at j = 1711: u = 19 + 1711*32 = 54771, B = 31548178, arrivals 144/144. -/
theorem cell4_arrivals :
    iter 144 31548178 = 1 ∧ iter 144 283933601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31548178 ↔ P 283933601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 50024. -/
theorem cell4_meet : iter 41 31548178 = iter 41 283933601 := by
  decide +kernel
/-- Cell 5 at j = 1711: u = 3 + 1711*64 = 109507, B = 63076114, arrivals 134/164. -/
theorem cell5_arrivals :
    iter 134 63076114 = 1 ∧ iter 164 567685025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63076114 ↔ P 567685025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 63076114 = iter 163 567685025 := by
  decide +kernel
/-- Cell 6 at j = 1711: u = 99 + 1711*128 = 219107, B = 126205714, arrivals 154/119. -/
theorem cell6_arrivals :
    iter 154 126205714 = 1 ∧ iter 119 1135851425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126205714 ↔ P 1135851425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 126205714 ≠ iter k 1135851425 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1711: u = 35 + 1711*256 = 438051, B = 252317458, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 252317458 = 1 ∧ iter 104 2270857121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252317458 ↔ P 2270857121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 56835533. -/
theorem cell7_meet : iter 18 252317458 = iter 18 2270857121 := by
  decide +kernel
/-- Cell 8 at j = 1711: u = 419 + 1711*512 = 876451, B = 504835858, arrivals 121/137. -/
theorem cell8_arrivals :
    iter 121 504835858 = 1 ∧ iter 137 4543522721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504835858 ↔ P 4543522721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 136, value 2. -/
theorem cell8_meet : iter 136 504835858 = iter 136 4543522721 := by
  decide +kernel
/-- Cell 9 at j = 1711: u = 675 + 1711*1024 = 1752739, B = 1009577746, arrivals 111/325. -/
theorem cell9_arrivals :
    iter 111 1009577746 = 1 ∧ iter 325 9086199713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009577746 ↔ P 9086199713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 324, value 2. -/
theorem cell9_meet : iter 324 1009577746 = iter 324 9086199713 := by
  decide +kernel
/-- Cell 10 at j = 1711: u = 163 + 1711*2048 = 3504291, B = 2018471698, arrivals 123/177. -/
theorem cell10_arrivals :
    iter 123 2018471698 = 1 ∧ iter 177 18166245281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2018471698 ↔ P 18166245281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 2018471698 = iter 176 18166245281 := by
  decide +kernel
/-- Cell 11 at j = 1711: u = 1187 + 1711*4096 = 7009443, B = 4037439250, arrivals 143/178. -/
theorem cell11_arrivals :
    iter 143 4037439250 = 1 ∧ iter 178 36336953249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4037439250 ↔ P 36336953249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4037439250 ≠ iter k 36336953249 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1711: u = 7331 + 1711*8192 = 14023843, B = 8077733650, arrivals 114/109. -/
theorem cell12_arrivals :
    iter 114 8077733650 = 1 ∧ iter 109 72699602849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8077733650 ↔ P 72699602849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8077733650 ≠ iter k 72699602849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1711: u = 3235 + 1711*16384 = 28036259, B = 16148885266, arrivals 126/180. -/
theorem cell13_arrivals :
    iter 126 16148885266 = 1 ∧ iter 180 145339967393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16148885266 ↔ P 145339967393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 16148885266 = iter 179 145339967393 := by
  decide +kernel
/-- Cell 14 at j = 1711: u = 11427 + 1711*32768 = 56077475, B = 32300625682, arrivals 127/162. -/
theorem cell14_arrivals :
    iter 127 32300625682 = 1 ∧ iter 162 290705631137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32300625682 ↔ P 290705631137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32300625682 ≠ iter k 290705631137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1711: u = 27811 + 1711*131072 = 224292003, B = 129192193810, arrivals 113/113. -/
theorem cell16_arrivals :
    iter 113 129192193810 = 1 ∧ iter 113 1162729744289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129192193810 ↔ P 1162729744289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 40463786. -/
theorem cell16_meet : iter 37 129192193810 = iter 37 1162729744289 := by
  decide +kernel
/-- Cell 17 at j = 1711: u = 224419 + 1711*262144 = 448752803, B = 258481614610, arrivals 130/130. -/
theorem cell17_arrivals :
    iter 130 258481614610 = 1 ∧ iter 130 2326334531489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258481614610 ↔ P 2326334531489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 47, value 57635156. -/
theorem cell17_meet : iter 47 258481614610 = iter 47 2326334531489 := by
  decide +kernel
/-- Cell 18 at j = 1711: u = 93347 + 1711*524288 = 897150115, B = 516758466322, arrivals 131/215. -/
theorem cell18_arrivals :
    iter 131 516758466322 = 1 ∧ iter 215 4650826196897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516758466322 ↔ P 4650826196897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 214, value 2. -/
theorem cell18_meet : iter 214 516758466322 = iter 214 4650826196897 := by
  decide +kernel
/-- Cell 28 at j = 1711: u = 409824419 + 1711*452984832 = 775466871971, B = 446668918255378, arrivals 228/136. -/
theorem cell28_arrivals :
    iter 228 446668918255378 = 1 ∧ iter 136 4020020264298401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446668918255378 ↔ P 4020020264298401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 227, value 2. -/
theorem cell28_meet : iter 227 446668918255378 = iter 227 4020020264298401 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1711: [1, 6, 11, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3942802 ≠ iter k 35485217 ∧
    iter k 126205714 ≠ iter k 1135851425 ∧
    iter k 4037439250 ≠ iter k 36336953249 ∧
    iter k 8077733650 ≠ iter k 72699602849 ∧
    iter k 32300625682 ≠ iter k 290705631137 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1711
