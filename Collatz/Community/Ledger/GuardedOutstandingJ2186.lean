set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2186.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2186, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2186 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2186.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2186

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










/-- Cell 0 at j = 2186: u = 0 + 2186*2 = 4372, B = 2518354, arrivals 104/104. -/
theorem cell0_arrivals :
    iter 104 2518354 = 1 ∧ iter 104 22665185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2518354 ↔ P 22665185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 25, value 358976. -/
theorem cell0_meet : iter 25 2518354 = iter 25 22665185 := by
  decide +kernel
/-- Cell 1 at j = 2186: u = 1 + 2186*4 = 8745, B = 5037202, arrivals 116/143. -/
theorem cell1_arrivals :
    iter 116 5037202 = 1 ∧ iter 143 45334817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5037202 ↔ P 45334817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5037202 ≠ iter k 45334817 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2186: u = 7 + 2186*8 = 17495, B = 10077202, arrivals 79/182. -/
theorem cell2_arrivals :
    iter 79 10077202 = 1 ∧ iter 182 90694817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10077202 ↔ P 90694817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10077202 ≠ iter k 90694817 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2186: u = 11 + 2186*16 = 34987, B = 20152594, arrivals 137/107. -/
theorem cell3_arrivals :
    iter 137 20152594 = 1 ∧ iter 107 181373345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20152594 ↔ P 181373345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 136, value 2. -/
theorem cell3_meet : iter 136 20152594 = iter 136 181373345 := by
  decide +kernel
/-- Cell 4 at j = 2186: u = 19 + 2186*32 = 69971, B = 40303378, arrivals 119/108. -/
theorem cell4_arrivals :
    iter 119 40303378 = 1 ∧ iter 108 362730401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40303378 ↔ P 362730401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40303378 ≠ iter k 362730401 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2186: u = 3 + 2186*64 = 139907, B = 80586514, arrivals 139/147. -/
theorem cell5_arrivals :
    iter 139 80586514 = 1 ∧ iter 147 725278625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80586514 ↔ P 725278625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 80586514 = iter 146 725278625 := by
  decide +kernel
/-- Cell 6 at j = 2186: u = 99 + 2186*128 = 279907, B = 161226514, arrivals 83/140. -/
theorem cell6_arrivals :
    iter 83 161226514 = 1 ∧ iter 140 1451038625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161226514 ↔ P 1451038625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 161226514 ≠ iter k 1451038625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2186: u = 35 + 2186*256 = 559651, B = 322359058, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 322359058 = 1 ∧ iter 84 2901231521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322359058 ↔ P 2901231521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 6807440. -/
theorem cell7_meet : iter 23 322359058 = iter 23 2901231521 := by
  decide +kernel
/-- Cell 8 at j = 2186: u = 419 + 2186*512 = 1119651, B = 644919058, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 644919058 = 1 ∧ iter 161 5804271521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644919058 ↔ P 5804271521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 1725617. -/
theorem cell8_meet : iter 45 644919058 = iter 45 5804271521 := by
  decide +kernel
/-- Cell 9 at j = 2186: u = 675 + 2186*1024 = 2239139, B = 1289744146, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 1289744146 = 1 ∧ iter 116 11607697313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1289744146 ↔ P 11607697313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 2183825. -/
theorem cell9_meet : iter 52 1289744146 = iter 52 11607697313 := by
  decide +kernel
/-- Cell 10 at j = 2186: u = 163 + 2186*2048 = 4477091, B = 2578804498, arrivals 152/144. -/
theorem cell10_arrivals :
    iter 152 2578804498 = 1 ∧ iter 144 23209240481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2578804498 ↔ P 23209240481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 2578804498 = iter 151 23209240481 := by
  decide +kernel
/-- Cell 11 at j = 2186: u = 1187 + 2186*4096 = 8955043, B = 5158104850, arrivals 145/115. -/
theorem cell11_arrivals :
    iter 145 5158104850 = 1 ∧ iter 115 46422943649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5158104850 ↔ P 46422943649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 5158104850 = iter 144 46422943649 := by
  decide +kernel
/-- Cell 12 at j = 2186: u = 7331 + 2186*8192 = 17915043, B = 10319064850, arrivals 168/203. -/
theorem cell12_arrivals :
    iter 168 10319064850 = 1 ∧ iter 203 92871583649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10319064850 ↔ P 92871583649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10319064850 ≠ iter k 92871583649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2186: u = 3235 + 2186*16384 = 35818659, B = 20631547666, arrivals 147/136. -/
theorem cell13_arrivals :
    iter 147 20631547666 = 1 ∧ iter 136 185683928993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20631547666 ↔ P 185683928993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20631547666 ≠ iter k 185683928993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2186: u = 11427 + 2186*32768 = 71642275, B = 41265950482, arrivals 156/148. -/
theorem cell14_arrivals :
    iter 156 41265950482 = 1 ∧ iter 148 371393554337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41265950482 ↔ P 371393554337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 41265950482 = iter 155 371393554337 := by
  decide +kernel
/-- Cell 16 at j = 2186: u = 27811 + 2186*131072 = 286551203, B = 165053493010, arrivals 196/120. -/
theorem cell16_arrivals :
    iter 196 165053493010 = 1 ∧ iter 120 1485481437089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165053493010 ↔ P 1485481437089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 195, value 2. -/
theorem cell16_meet : iter 195 165053493010 = iter 195 1485481437089 := by
  decide +kernel
/-- Cell 17 at j = 2186: u = 224419 + 2186*262144 = 573271203, B = 330204213010, arrivals 124/151. -/
theorem cell17_arrivals :
    iter 124 330204213010 = 1 ∧ iter 151 2971837917089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330204213010 ↔ P 2971837917089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 330204213010 ≠ iter k 2971837917089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2186: u = 93347 + 2186*524288 = 1146186915, B = 660203663122, arrivals 141/263. -/
theorem cell18_arrivals :
    iter 141 660203663122 = 1 ∧ iter 263 5941832968097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660203663122 ↔ P 5941832968097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 262, value 2. -/
theorem cell18_meet : iter 262 660203663122 = iter 262 5941832968097 := by
  decide +kernel
/-- Cell 28 at j = 2186: u = 409824419 + 2186*452984832 = 990634667171, B = 570605568290578, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 570605568290578 = 1 ∧ iter 195 5135450114615201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570605568290578 ↔ P 5135450114615201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 118, value 8087780. -/
theorem cell28_meet : iter 118 570605568290578 = iter 118 5135450114615201 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2186: [1, 2, 4, 6, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5037202 ≠ iter k 45334817 ∧
    iter k 10077202 ≠ iter k 90694817 ∧
    iter k 40303378 ≠ iter k 362730401 ∧
    iter k 161226514 ≠ iter k 1451038625 ∧
    iter k 10319064850 ≠ iter k 92871583649 ∧
    iter k 20631547666 ≠ iter k 185683928993 ∧
    iter k 330204213010 ≠ iter k 2971837917089 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2186
