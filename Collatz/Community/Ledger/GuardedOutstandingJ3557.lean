set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3557.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3557, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3557 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3557.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3557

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










/-- Cell 0 at j = 3557: u = 0 + 3557*2 = 7114, B = 4097746, arrivals 130/76. -/
theorem cell0_arrivals :
    iter 130 4097746 = 1 ∧ iter 76 36879713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4097746 ↔ P 36879713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4097746 = iter 129 36879713 := by
  decide +kernel
/-- Cell 1 at j = 3557: u = 1 + 3557*4 = 14229, B = 8195986, arrivals 104/131. -/
theorem cell1_arrivals :
    iter 104 8195986 = 1 ∧ iter 131 73763873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8195986 ↔ P 73763873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8195986 ≠ iter k 73763873 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3557: u = 7 + 3557*8 = 28463, B = 16394770, arrivals 170/132. -/
theorem cell2_arrivals :
    iter 170 16394770 = 1 ∧ iter 132 147552929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16394770 ↔ P 147552929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 16394770 = iter 169 147552929 := by
  decide +kernel
/-- Cell 3 at j = 3557: u = 11 + 3557*16 = 56923, B = 32787730, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 32787730 = 1 ∧ iter 133 295089569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32787730 ↔ P 295089569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 5539178. -/
theorem cell3_meet : iter 20 32787730 = iter 20 295089569 := by
  decide +kernel
/-- Cell 4 at j = 3557: u = 19 + 3557*32 = 113843, B = 65573650, arrivals 172/145. -/
theorem cell4_arrivals :
    iter 172 65573650 = 1 ∧ iter 145 590162849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65573650 ↔ P 590162849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65573650 ≠ iter k 590162849 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3557: u = 3 + 3557*64 = 227651, B = 131127058, arrivals 173/130. -/
theorem cell5_arrivals :
    iter 173 131127058 = 1 ∧ iter 130 1180143521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131127058 ↔ P 1180143521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 131127058 ≠ iter k 1180143521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3557: u = 99 + 3557*128 = 455395, B = 262307602, arrivals 193/174. -/
theorem cell6_arrivals :
    iter 193 262307602 = 1 ∧ iter 174 2360768417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262307602 ↔ P 2360768417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 262307602 ≠ iter k 2360768417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3557: u = 35 + 3557*256 = 910627, B = 524521234, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 524521234 = 1 ∧ iter 175 4720691105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524521234 ↔ P 4720691105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 16614920. -/
theorem cell7_meet : iter 24 524521234 = iter 24 4720691105 := by
  decide +kernel
/-- Cell 8 at j = 3557: u = 419 + 3557*512 = 1821603, B = 1049243410, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1049243410 = 1 ∧ iter 119 9443190689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049243410 ↔ P 9443190689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 5258072. -/
theorem cell8_meet : iter 33 1049243410 = iter 33 9443190689 := by
  decide +kernel
/-- Cell 9 at j = 3557: u = 675 + 3557*1024 = 3643043, B = 2098392850, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 2098392850 = 1 ∧ iter 150 18885535649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2098392850 ↔ P 18885535649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 33234716. -/
theorem cell9_meet : iter 25 2098392850 = iter 25 18885535649 := by
  decide +kernel
/-- Cell 10 at j = 3557: u = 163 + 3557*2048 = 7284899, B = 4196101906, arrivals 135/135. -/
theorem cell10_arrivals :
    iter 135 4196101906 = 1 ∧ iter 135 37764917153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4196101906 ↔ P 37764917153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 126596. -/
theorem cell10_meet : iter 80 4196101906 = iter 80 37764917153 := by
  decide +kernel
/-- Cell 11 at j = 3557: u = 1187 + 3557*4096 = 14570659, B = 8392699666, arrivals 171/152. -/
theorem cell11_arrivals :
    iter 171 8392699666 = 1 ∧ iter 152 75534296993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8392699666 ↔ P 75534296993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8392699666 ≠ iter k 75534296993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3557: u = 7331 + 3557*8192 = 29146275, B = 16788254482, arrivals 134/180. -/
theorem cell12_arrivals :
    iter 134 16788254482 = 1 ∧ iter 180 151094290337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16788254482 ↔ P 151094290337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 16788254482 = iter 179 151094290337 := by
  decide +kernel
/-- Cell 13 at j = 3557: u = 3235 + 3557*16384 = 58281123, B = 33569926930, arrivals 181/181. -/
theorem cell13_arrivals :
    iter 181 33569926930 = 1 ∧ iter 181 302129342369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33569926930 ↔ P 302129342369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 394733. -/
theorem cell13_meet : iter 56 33569926930 = iter 56 302129342369 := by
  decide +kernel
/-- Cell 14 at j = 3557: u = 11427 + 3557*32768 = 116567203, B = 67142709010, arrivals 182/190. -/
theorem cell14_arrivals :
    iter 182 67142709010 = 1 ∧ iter 190 604284381089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67142709010 ↔ P 604284381089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 67142709010 = iter 189 604284381089 := by
  decide +kernel
/-- Cell 16 at j = 3557: u = 27811 + 3557*131072 = 466250915, B = 268560527122, arrivals 141/176. -/
theorem cell16_arrivals :
    iter 141 268560527122 = 1 ∧ iter 176 2417044744097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268560527122 ↔ P 2417044744097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 268560527122 ≠ iter k 2417044744097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3557: u = 224419 + 3557*262144 = 932670627, B = 537218281234, arrivals 185/177. -/
theorem cell17_arrivals :
    iter 185 537218281234 = 1 ∧ iter 177 4834964531105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537218281234 ↔ P 4834964531105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 537218281234 = iter 184 4834964531105 := by
  decide +kernel
/-- Cell 18 at j = 3557: u = 93347 + 3557*524288 = 1864985763, B = 1074231799570, arrivals 186/270. -/
theorem cell18_arrivals :
    iter 186 1074231799570 = 1 ∧ iter 270 9668086196129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074231799570 ↔ P 9668086196129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 269, value 2. -/
theorem cell18_meet : iter 269 1074231799570 = iter 269 9668086196129 := by
  decide +kernel
/-- Cell 28 at j = 3557: u = 409824419 + 3557*452984832 = 1611676871843, B = 928325878181650, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 928325878181650 = 1 ∧ iter 264 8354932903634849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928325878181650 ↔ P 8354932903634849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 137996161319. -/
theorem cell28_meet : iter 46 928325878181650 = iter 46 8354932903634849 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3557: [1, 4, 5, 6, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8195986 ≠ iter k 73763873 ∧
    iter k 65573650 ≠ iter k 590162849 ∧
    iter k 131127058 ≠ iter k 1180143521 ∧
    iter k 262307602 ≠ iter k 2360768417 ∧
    iter k 8392699666 ≠ iter k 75534296993 ∧
    iter k 268560527122 ≠ iter k 2417044744097 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3557
