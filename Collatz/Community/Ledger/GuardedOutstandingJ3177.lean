set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3177.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3177, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3177 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3177.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3177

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










/-- Cell 0 at j = 3177: u = 0 + 3177*2 = 6354, B = 3659986, arrivals 133/114. -/
theorem cell0_arrivals :
    iter 133 3659986 = 1 ∧ iter 114 32939873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3659986 ↔ P 32939873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3659986 ≠ iter k 32939873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3177: u = 1 + 3177*4 = 12709, B = 7320466, arrivals 153/153. -/
theorem cell1_arrivals :
    iter 153 7320466 = 1 ∧ iter 153 65884193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7320466 ↔ P 65884193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 884. -/
theorem cell1_meet : iter 78 7320466 = iter 78 65884193 := by
  decide +kernel
/-- Cell 2 at j = 3177: u = 7 + 3177*8 = 25423, B = 14643730, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 14643730 = 1 ∧ iter 97 131793569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14643730 ↔ P 131793569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 52, value 223157. -/
theorem cell2_meet : iter 52 14643730 = iter 52 131793569 := by
  decide +kernel
/-- Cell 3 at j = 3177: u = 11 + 3177*16 = 50843, B = 29285650, arrivals 117/174. -/
theorem cell3_arrivals :
    iter 117 29285650 = 1 ∧ iter 174 263570849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29285650 ↔ P 263570849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29285650 ≠ iter k 263570849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3177: u = 19 + 3177*32 = 101683, B = 58569490, arrivals 137/175. -/
theorem cell4_arrivals :
    iter 137 58569490 = 1 ∧ iter 175 527125409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58569490 ↔ P 527125409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 58569490 = iter 174 527125409 := by
  decide +kernel
/-- Cell 5 at j = 3177: u = 3 + 3177*64 = 203331, B = 117118738, arrivals 157/100. -/
theorem cell5_arrivals :
    iter 157 117118738 = 1 ∧ iter 100 1054068641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117118738 ↔ P 1054068641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117118738 ≠ iter k 1054068641 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3177: u = 99 + 3177*128 = 406755, B = 234290962, arrivals 166/166. -/
theorem cell6_arrivals :
    iter 166 234290962 = 1 ∧ iter 166 2108618657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234290962 ↔ P 2108618657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2045. -/
theorem cell6_meet : iter 123 234290962 = iter 123 2108618657 := by
  decide +kernel
/-- Cell 7 at j = 3177: u = 35 + 3177*256 = 813347, B = 468487954, arrivals 186/186. -/
theorem cell7_arrivals :
    iter 186 468487954 = 1 ∧ iter 186 4216391585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468487954 ↔ P 4216391585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 70352543. -/
theorem cell7_meet : iter 17 468487954 = iter 17 4216391585 := by
  decide +kernel
/-- Cell 8 at j = 3177: u = 419 + 3177*512 = 1627043, B = 937176850, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 937176850 = 1 ∧ iter 141 8434591649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937176850 ↔ P 8434591649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 52775723. -/
theorem cell8_meet : iter 20 937176850 = iter 20 8434591649 := by
  decide +kernel
/-- Cell 9 at j = 3177: u = 675 + 3177*1024 = 3253923, B = 1874259730, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 1874259730 = 1 ∧ iter 180 16868337569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1874259730 ↔ P 16868337569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 52773077. -/
theorem cell9_meet : iter 21 1874259730 = iter 21 16868337569 := by
  decide +kernel
/-- Cell 10 at j = 3177: u = 163 + 3177*2048 = 6506659, B = 3747835666, arrivals 124/246. -/
theorem cell10_arrivals :
    iter 124 3747835666 = 1 ∧ iter 246 33730520993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3747835666 ↔ P 33730520993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 245, value 2. -/
theorem cell10_meet : iter 245 3747835666 = iter 245 33730520993 := by
  decide +kernel
/-- Cell 11 at j = 3177: u = 1187 + 3177*4096 = 13014179, B = 7496167186, arrivals 171/171. -/
theorem cell11_arrivals :
    iter 171 7496167186 = 1 ∧ iter 171 67465504673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7496167186 ↔ P 67465504673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 147, value 692. -/
theorem cell11_meet : iter 147 7496167186 = iter 147 67465504673 := by
  decide +kernel
/-- Cell 12 at j = 3177: u = 7331 + 3177*8192 = 26033315, B = 14995189522, arrivals 153/172. -/
theorem cell12_arrivals :
    iter 153 14995189522 = 1 ∧ iter 172 134956705697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14995189522 ↔ P 134956705697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14995189522 ≠ iter k 134956705697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3177: u = 3235 + 3177*16384 = 52055203, B = 29983797010, arrivals 165/249. -/
theorem cell13_arrivals :
    iter 165 29983797010 = 1 ∧ iter 249 269854173089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29983797010 ↔ P 269854173089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 248, value 2. -/
theorem cell13_meet : iter 248 29983797010 = iter 248 269854173089 := by
  decide +kernel
/-- Cell 14 at j = 3177: u = 11427 + 3177*32768 = 104115363, B = 59970449170, arrivals 147/128. -/
theorem cell14_arrivals :
    iter 147 59970449170 = 1 ∧ iter 128 539734042529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59970449170 ↔ P 539734042529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59970449170 ≠ iter k 539734042529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3177: u = 27811 + 3177*131072 = 416443555, B = 239871487762, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 239871487762 = 1 ∧ iter 168 2158843389857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239871487762 ↔ P 2158843389857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 5014271. -/
theorem cell16_meet : iter 52 239871487762 = iter 52 2158843389857 := by
  decide +kernel
/-- Cell 17 at j = 3177: u = 224419 + 3177*262144 = 833055907, B = 479840202514, arrivals 158/234. -/
theorem cell17_arrivals :
    iter 158 479840202514 = 1 ∧ iter 234 4318561822625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479840202514 ↔ P 4318561822625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 479840202514 = iter 233 4318561822625 := by
  decide +kernel
/-- Cell 18 at j = 3177: u = 93347 + 3177*524288 = 1665756323, B = 959475642130, arrivals 170/197. -/
theorem cell18_arrivals :
    iter 170 959475642130 = 1 ∧ iter 197 8635280779169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959475642130 ↔ P 8635280779169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 959475642130 ≠ iter k 8635280779169 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3177: u = 409824419 + 3177*452984832 = 1439542635683, B = 829176558153490, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 829176558153490 = 1 ∧ iter 183 7462589023381409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829176558153490 ↔ P 7462589023381409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 95, value 20612594. -/
theorem cell28_meet : iter 95 829176558153490 = iter 95 7462589023381409 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3177: [0, 3, 5, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3659986 ≠ iter k 32939873 ∧
    iter k 29285650 ≠ iter k 263570849 ∧
    iter k 117118738 ≠ iter k 1054068641 ∧
    iter k 14995189522 ≠ iter k 134956705697 ∧
    iter k 59970449170 ≠ iter k 539734042529 ∧
    iter k 959475642130 ≠ iter k 8635280779169 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3177
