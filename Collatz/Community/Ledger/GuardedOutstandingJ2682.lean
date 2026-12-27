set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2682.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2682, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2682 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2682.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2682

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










/-- Cell 0 at j = 2682: u = 0 + 2682*2 = 5364, B = 3089746, arrivals 212/155. -/
theorem cell0_arrivals :
    iter 212 3089746 = 1 ∧ iter 155 27807713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3089746 ↔ P 27807713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3089746 ≠ iter k 27807713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2682: u = 1 + 2682*4 = 10729, B = 6179986, arrivals 102/102. -/
theorem cell1_arrivals :
    iter 102 6179986 = 1 ∧ iter 102 55619873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6179986 ↔ P 55619873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 391520. -/
theorem cell1_meet : iter 23 6179986 = iter 23 55619873 := by
  decide +kernel
/-- Cell 2 at j = 2682: u = 7 + 2682*8 = 21463, B = 12362770, arrivals 130/168. -/
theorem cell2_arrivals :
    iter 130 12362770 = 1 ∧ iter 168 111264929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12362770 ↔ P 111264929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 12362770 = iter 167 111264929 := by
  decide +kernel
/-- Cell 3 at j = 2682: u = 11 + 2682*16 = 42923, B = 24723730, arrivals 150/150. -/
theorem cell3_arrivals :
    iter 150 24723730 = 1 ∧ iter 150 222513569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24723730 ↔ P 222513569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 2643158. -/
theorem cell3_meet : iter 27 24723730 = iter 27 222513569 := by
  decide +kernel
/-- Cell 4 at j = 2682: u = 19 + 2682*32 = 85843, B = 49445650, arrivals 105/97. -/
theorem cell4_arrivals :
    iter 105 49445650 = 1 ∧ iter 97 445010849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49445650 ↔ P 445010849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 104, value 2. -/
theorem cell4_meet : iter 104 49445650 = iter 104 445010849 := by
  decide +kernel
/-- Cell 5 at j = 2682: u = 3 + 2682*64 = 171651, B = 98871058, arrivals 141/198. -/
theorem cell5_arrivals :
    iter 141 98871058 = 1 ∧ iter 198 889839521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98871058 ↔ P 889839521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 98871058 ≠ iter k 889839521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2682: u = 99 + 2682*128 = 343395, B = 197795602, arrivals 145/142. -/
theorem cell6_arrivals :
    iter 145 197795602 = 1 ∧ iter 142 1780160417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197795602 ↔ P 1780160417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 197795602 ≠ iter k 1780160417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2682: u = 35 + 2682*256 = 686627, B = 395497234, arrivals 143/135. -/
theorem cell7_arrivals :
    iter 143 395497234 = 1 ∧ iter 135 3559475105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395497234 ↔ P 3559475105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 142, value 2. -/
theorem cell7_meet : iter 142 395497234 = iter 142 3559475105 := by
  decide +kernel
/-- Cell 8 at j = 2682: u = 419 + 2682*512 = 1373603, B = 791195410, arrivals 82/82. -/
theorem cell8_arrivals :
    iter 82 791195410 = 1 ∧ iter 82 7120758689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791195410 ↔ P 7120758689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 300746216. -/
theorem cell8_meet : iter 22 791195410 = iter 22 7120758689 := by
  decide +kernel
/-- Cell 9 at j = 2682: u = 675 + 2682*1024 = 2747043, B = 1582296850, arrivals 148/194. -/
theorem cell9_arrivals :
    iter 148 1582296850 = 1 ∧ iter 194 14240671649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1582296850 ↔ P 14240671649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 193, value 2. -/
theorem cell9_meet : iter 193 1582296850 = iter 193 14240671649 := by
  decide +kernel
/-- Cell 10 at j = 2682: u = 163 + 2682*2048 = 5492899, B = 3163909906, arrivals 146/138. -/
theorem cell10_arrivals :
    iter 146 3163909906 = 1 ∧ iter 138 28475189153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3163909906 ↔ P 28475189153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 3163909906 = iter 145 28475189153 := by
  decide +kernel
/-- Cell 11 at j = 2682: u = 1187 + 2682*4096 = 10986659, B = 6328315666, arrivals 150/177. -/
theorem cell11_arrivals :
    iter 150 6328315666 = 1 ∧ iter 177 56954840993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6328315666 ↔ P 56954840993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6328315666 ≠ iter k 56954840993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2682: u = 7331 + 2682*8192 = 21978275, B = 12659486482, arrivals 148/151. -/
theorem cell12_arrivals :
    iter 148 12659486482 = 1 ∧ iter 151 113935378337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12659486482 ↔ P 113935378337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12659486482 ≠ iter k 113935378337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2682: u = 3235 + 2682*16384 = 43945123, B = 25312390930, arrivals 301/187. -/
theorem cell13_arrivals :
    iter 301 25312390930 = 1 ∧ iter 187 227811518369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25312390930 ↔ P 227811518369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 300, value 2. -/
theorem cell13_meet : iter 300 25312390930 = iter 300 227811518369 := by
  decide +kernel
/-- Cell 14 at j = 2682: u = 11427 + 2682*32768 = 87895203, B = 50627637010, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 50627637010 = 1 ∧ iter 153 455648733089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50627637010 ↔ P 455648733089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 82, value 127286. -/
theorem cell14_meet : iter 82 50627637010 = iter 82 455648733089 := by
  decide +kernel
/-- Cell 16 at j = 2682: u = 27811 + 2682*131072 = 351562915, B = 202500239122, arrivals 182/209. -/
theorem cell16_arrivals :
    iter 182 202500239122 = 1 ∧ iter 209 1822502152097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202500239122 ↔ P 1822502152097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 202500239122 ≠ iter k 1822502152097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2682: u = 224419 + 2682*262144 = 703294627, B = 405097705234, arrivals 153/156. -/
theorem cell17_arrivals :
    iter 153 405097705234 = 1 ∧ iter 156 3645879347105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405097705234 ↔ P 3645879347105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 405097705234 ≠ iter k 3645879347105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2682: u = 93347 + 2682*524288 = 1406233763, B = 809990647570, arrivals 154/154. -/
theorem cell18_arrivals :
    iter 154 809990647570 = 1 ∧ iter 154 7289915828129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809990647570 ↔ P 7289915828129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 78, value 44696. -/
theorem cell18_meet : iter 78 809990647570 = iter 78 7289915828129 := by
  decide +kernel
/-- Cell 28 at j = 2682: u = 409824419 + 2682*452984832 = 1215315143843, B = 700021522853650, arrivals 178/227. -/
theorem cell28_arrivals :
    iter 178 700021522853650 = 1 ∧ iter 227 6300193705682849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700021522853650 ↔ P 6300193705682849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 700021522853650 ≠ iter k 6300193705682849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2682: [0, 5, 6, 11, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3089746 ≠ iter k 27807713 ∧
    iter k 98871058 ≠ iter k 889839521 ∧
    iter k 197795602 ≠ iter k 1780160417 ∧
    iter k 6328315666 ≠ iter k 56954840993 ∧
    iter k 12659486482 ≠ iter k 113935378337 ∧
    iter k 202500239122 ≠ iter k 1822502152097 ∧
    iter k 405097705234 ≠ iter k 3645879347105 ∧
    iter k 700021522853650 ≠ iter k 6300193705682849 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2682
