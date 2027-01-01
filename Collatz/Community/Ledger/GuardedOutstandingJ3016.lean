set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3016.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3016, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3016 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3016.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3016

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










/-- Cell 0 at j = 3016: u = 0 + 3016*2 = 6032, B = 3474514, arrivals 152/152. -/
theorem cell0_arrivals :
    iter 152 3474514 = 1 ∧ iter 152 31270625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3474514 ↔ P 31270625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2045. -/
theorem cell0_meet : iter 109 3474514 = iter 109 31270625 := by
  decide +kernel
/-- Cell 1 at j = 3016: u = 1 + 3016*4 = 12065, B = 6949522, arrivals 126/126. -/
theorem cell1_arrivals :
    iter 126 6949522 = 1 ∧ iter 126 62545697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6949522 ↔ P 62545697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 41276. -/
theorem cell1_meet : iter 28 6949522 = iter 28 62545697 := by
  decide +kernel
/-- Cell 2 at j = 3016: u = 7 + 3016*8 = 24135, B = 13901842, arrivals 127/154. -/
theorem cell2_arrivals :
    iter 127 13901842 = 1 ∧ iter 154 125116577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13901842 ↔ P 125116577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13901842 ≠ iter k 125116577 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3016: u = 11 + 3016*16 = 48267, B = 27801874, arrivals 155/155. -/
theorem cell3_arrivals :
    iter 155 27801874 = 1 ∧ iter 155 250216865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27801874 ↔ P 250216865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 100, value 34445. -/
theorem cell3_meet : iter 100 27801874 = iter 100 250216865 := by
  decide +kernel
/-- Cell 4 at j = 3016: u = 19 + 3016*32 = 96531, B = 55601938, arrivals 140/110. -/
theorem cell4_arrivals :
    iter 140 55601938 = 1 ∧ iter 110 500417441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55601938 ↔ P 500417441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 55601938 = iter 139 500417441 := by
  decide +kernel
/-- Cell 5 at j = 3016: u = 3 + 3016*64 = 193027, B = 111183634, arrivals 149/92. -/
theorem cell5_arrivals :
    iter 149 111183634 = 1 ∧ iter 92 1000652705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111183634 ↔ P 1000652705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111183634 ≠ iter k 1000652705 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3016: u = 99 + 3016*128 = 386147, B = 222420754, arrivals 158/139. -/
theorem cell6_arrivals :
    iter 158 222420754 = 1 ∧ iter 139 2001786785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222420754 ↔ P 2001786785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 222420754 ≠ iter k 2001786785 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3016: u = 35 + 3016*256 = 772131, B = 444747538, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 444747538 = 1 ∧ iter 151 4002727841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444747538 ↔ P 4002727841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44524973. -/
theorem cell7_meet : iter 16 444747538 = iter 16 4002727841 := by
  decide +kernel
/-- Cell 8 at j = 3016: u = 419 + 3016*512 = 1544611, B = 889696018, arrivals 217/217. -/
theorem cell8_arrivals :
    iter 217 889696018 = 1 ∧ iter 217 8007264161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889696018 ↔ P 8007264161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 66802547. -/
theorem cell8_meet : iter 18 889696018 = iter 18 8007264161 := by
  decide +kernel
/-- Cell 9 at j = 3016: u = 675 + 3016*1024 = 3089059, B = 1779298066, arrivals 142/153. -/
theorem cell9_arrivals :
    iter 142 1779298066 = 1 ∧ iter 153 16013682593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1779298066 ↔ P 16013682593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1779298066 ≠ iter k 16013682593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3016: u = 163 + 3016*2048 = 6176931, B = 3557912338, arrivals 135/162. -/
theorem cell10_arrivals :
    iter 135 3557912338 = 1 ∧ iter 162 32021211041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3557912338 ↔ P 32021211041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3557912338 ≠ iter k 32021211041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3016: u = 1187 + 3016*4096 = 12354723, B = 7116320530, arrivals 101/174. -/
theorem cell11_arrivals :
    iter 101 7116320530 = 1 ∧ iter 174 64046884769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7116320530 ↔ P 64046884769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7116320530 ≠ iter k 64046884769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3016: u = 7331 + 3016*8192 = 24714403, B = 14235496210, arrivals 137/164. -/
theorem cell12_arrivals :
    iter 137 14235496210 = 1 ∧ iter 164 128119465889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14235496210 ↔ P 128119465889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14235496210 ≠ iter k 128119465889 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3016: u = 3235 + 3016*16384 = 49417379, B = 28464410386, arrivals 176/241. -/
theorem cell13_arrivals :
    iter 176 28464410386 = 1 ∧ iter 241 256179693473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28464410386 ↔ P 256179693473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28464410386 ≠ iter k 256179693473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3016: u = 11427 + 3016*32768 = 98839715, B = 56931675922, arrivals 177/104. -/
theorem cell14_arrivals :
    iter 177 56931675922 = 1 ∧ iter 104 512385083297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56931675922 ↔ P 512385083297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 56931675922 ≠ iter k 512385083297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3016: u = 27811 + 3016*131072 = 395340963, B = 227716394770, arrivals 244/206. -/
theorem cell16_arrivals :
    iter 244 227716394770 = 1 ∧ iter 206 2049447552929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227716394770 ↔ P 2049447552929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 243, value 2. -/
theorem cell16_meet : iter 243 227716394770 = iter 243 2049447552929 := by
  decide +kernel
/-- Cell 17 at j = 3016: u = 224419 + 3016*262144 = 790850723, B = 455530016530, arrivals 169/150. -/
theorem cell17_arrivals :
    iter 169 455530016530 = 1 ∧ iter 150 4099770148769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455530016530 ↔ P 4099770148769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 455530016530 ≠ iter k 4099770148769 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3016: u = 93347 + 3016*524288 = 1581345955, B = 910855270162, arrivals 170/227. -/
theorem cell18_arrivals :
    iter 170 910855270162 = 1 ∧ iter 227 8197697431457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910855270162 ↔ P 8197697431457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 910855270162 ≠ iter k 8197697431457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3016: u = 409824419 + 3016*452984832 = 1366612077731, B = 787168556773138, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 787168556773138 = 1 ∧ iter 175 7084517010958241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787168556773138 ↔ P 7084517010958241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 246546007427. -/
theorem cell28_meet : iter 37 787168556773138 = iter 37 7084517010958241 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3016: [2, 5, 6, 9, 10, 11, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13901842 ≠ iter k 125116577 ∧
    iter k 111183634 ≠ iter k 1000652705 ∧
    iter k 222420754 ≠ iter k 2001786785 ∧
    iter k 1779298066 ≠ iter k 16013682593 ∧
    iter k 3557912338 ≠ iter k 32021211041 ∧
    iter k 7116320530 ≠ iter k 64046884769 ∧
    iter k 14235496210 ≠ iter k 128119465889 ∧
    iter k 28464410386 ≠ iter k 256179693473 ∧
    iter k 56931675922 ≠ iter k 512385083297 ∧
    iter k 455530016530 ≠ iter k 4099770148769 ∧
    iter k 910855270162 ≠ iter k 8197697431457 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3016
