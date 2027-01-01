set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3284.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3284, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3284 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3284.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3284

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










/-- Cell 0 at j = 3284: u = 0 + 3284*2 = 6568, B = 3783250, arrivals 160/187. -/
theorem cell0_arrivals :
    iter 160 3783250 = 1 ∧ iter 187 34049249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3783250 ↔ P 34049249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3783250 ≠ iter k 34049249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3284: u = 1 + 3284*4 = 13137, B = 7566994, arrivals 134/161. -/
theorem cell1_arrivals :
    iter 134 7566994 = 1 ∧ iter 161 68102945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7566994 ↔ P 68102945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7566994 ≠ iter k 68102945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3284: u = 7 + 3284*8 = 26279, B = 15136786, arrivals 135/181. -/
theorem cell2_arrivals :
    iter 135 15136786 = 1 ∧ iter 181 136231073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15136786 ↔ P 136231073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 15136786 = iter 180 136231073 := by
  decide +kernel
/-- Cell 3 at j = 3284: u = 11 + 3284*16 = 52555, B = 30271762, arrivals 106/117. -/
theorem cell3_arrivals :
    iter 106 30271762 = 1 ∧ iter 117 272445857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30271762 ↔ P 272445857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30271762 ≠ iter k 272445857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3284: u = 19 + 3284*32 = 105107, B = 60541714, arrivals 164/164. -/
theorem cell4_arrivals :
    iter 164 60541714 = 1 ∧ iter 164 544875425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60541714 ↔ P 544875425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 16220. -/
theorem cell4_meet : iter 61 60541714 = iter 61 544875425 := by
  decide +kernel
/-- Cell 5 at j = 3284: u = 3 + 3284*64 = 210179, B = 121063186, arrivals 184/165. -/
theorem cell5_arrivals :
    iter 184 121063186 = 1 ∧ iter 165 1089568673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121063186 ↔ P 1089568673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 121063186 ≠ iter k 1089568673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3284: u = 99 + 3284*128 = 420451, B = 242179858, arrivals 139/109. -/
theorem cell6_arrivals :
    iter 139 242179858 = 1 ∧ iter 109 2179618721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242179858 ↔ P 2179618721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 242179858 = iter 138 2179618721 := by
  decide +kernel
/-- Cell 7 at j = 3284: u = 35 + 3284*256 = 840739, B = 484265746, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 484265746 = 1 ∧ iter 167 4358391713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484265746 ↔ P 4358391713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48481256. -/
theorem cell7_meet : iter 16 484265746 = iter 16 4358391713 := by
  decide +kernel
/-- Cell 8 at j = 3284: u = 419 + 3284*512 = 1681827, B = 968732434, arrivals 84/114. -/
theorem cell8_arrivals :
    iter 84 968732434 = 1 ∧ iter 114 8718591905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968732434 ↔ P 8718591905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 2. -/
theorem cell8_meet : iter 113 968732434 = iter 113 8718591905 := by
  decide +kernel
/-- Cell 9 at j = 3284: u = 675 + 3284*1024 = 3363491, B = 1937370898, arrivals 169/188. -/
theorem cell9_arrivals :
    iter 169 1937370898 = 1 ∧ iter 188 17436338081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1937370898 ↔ P 17436338081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1937370898 ≠ iter k 17436338081 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3284: u = 163 + 3284*2048 = 6725795, B = 3874058002, arrivals 143/189. -/
theorem cell10_arrivals :
    iter 143 3874058002 = 1 ∧ iter 189 34866522017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3874058002 ↔ P 34866522017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3874058002 = iter 188 34866522017 := by
  decide +kernel
/-- Cell 11 at j = 3284: u = 1187 + 3284*4096 = 13452451, B = 7748611858, arrivals 114/171. -/
theorem cell11_arrivals :
    iter 114 7748611858 = 1 ∧ iter 171 69737506721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7748611858 ↔ P 69737506721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7748611858 ≠ iter k 69737506721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3284: u = 7331 + 3284*8192 = 26909859, B = 15500078866, arrivals 145/118. -/
theorem cell12_arrivals :
    iter 145 15500078866 = 1 ∧ iter 118 139500709793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15500078866 ↔ P 139500709793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15500078866 ≠ iter k 139500709793 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3284: u = 3235 + 3284*16384 = 53808291, B = 30993575698, arrivals 168/192. -/
theorem cell13_arrivals :
    iter 168 30993575698 = 1 ∧ iter 192 278942181281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30993575698 ↔ P 278942181281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 30993575698 = iter 191 278942181281 := by
  decide +kernel
/-- Cell 14 at j = 3284: u = 11427 + 3284*32768 = 107621539, B = 61990006546, arrivals 117/155. -/
theorem cell14_arrivals :
    iter 117 61990006546 = 1 ∧ iter 155 557910058913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61990006546 ↔ P 557910058913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 61990006546 = iter 154 557910058913 := by
  decide +kernel
/-- Cell 16 at j = 3284: u = 27811 + 3284*131072 = 430468259, B = 247949717266, arrivals 122/195. -/
theorem cell16_arrivals :
    iter 122 247949717266 = 1 ∧ iter 195 2231547455393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247949717266 ↔ P 2231547455393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 247949717266 ≠ iter k 2231547455393 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3284: u = 224419 + 3284*262144 = 861105315, B = 495996661522, arrivals 196/245. -/
theorem cell17_arrivals :
    iter 196 495996661522 = 1 ∧ iter 245 4463969953697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495996661522 ↔ P 4463969953697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 495996661522 ≠ iter k 4463969953697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3284: u = 93347 + 3284*524288 = 1721855139, B = 991788560146, arrivals 121/197. -/
theorem cell18_arrivals :
    iter 121 991788560146 = 1 ∧ iter 197 8926097041313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991788560146 ↔ P 8926097041313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 991788560146 = iter 196 8926097041313 := by
  decide +kernel
/-- Cell 28 at j = 3284: u = 409824419 + 3284*452984832 = 1488012012707, B = 857094919319314, arrivals 262/262. -/
theorem cell28_arrivals :
    iter 262 857094919319314 = 1 ∧ iter 262 7713854273873825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857094919319314 ↔ P 7713854273873825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 129145895579. -/
theorem cell28_meet : iter 65 857094919319314 = iter 65 7713854273873825 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3284: [0, 1, 3, 5, 9, 11, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3783250 ≠ iter k 34049249 ∧
    iter k 7566994 ≠ iter k 68102945 ∧
    iter k 30271762 ≠ iter k 272445857 ∧
    iter k 121063186 ≠ iter k 1089568673 ∧
    iter k 1937370898 ≠ iter k 17436338081 ∧
    iter k 7748611858 ≠ iter k 69737506721 ∧
    iter k 15500078866 ≠ iter k 139500709793 ∧
    iter k 247949717266 ≠ iter k 2231547455393 ∧
    iter k 495996661522 ≠ iter k 4463969953697 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3284
