set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1345.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1345, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1345 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1345.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1345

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










/-- Cell 0 at j = 1345: u = 0 + 1345*2 = 2690, B = 1549522, arrivals 108/108. -/
theorem cell0_arrivals :
    iter 108 1549522 = 1 ∧ iter 108 13945697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1549522 ↔ P 13945697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 60, value 67250. -/
theorem cell0_meet : iter 60 1549522 = iter 60 13945697 := by
  decide +kernel
/-- Cell 1 at j = 1345: u = 1 + 1345*4 = 5381, B = 3099538, arrivals 109/136. -/
theorem cell1_arrivals :
    iter 109 3099538 = 1 ∧ iter 136 27895841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3099538 ↔ P 27895841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3099538 ≠ iter k 27895841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1345: u = 7 + 1345*8 = 10767, B = 6201874, arrivals 64/75. -/
theorem cell2_arrivals :
    iter 64 6201874 = 1 ∧ iter 75 55816865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6201874 ↔ P 55816865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6201874 ≠ iter k 55816865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1345: u = 11 + 1345*16 = 21531, B = 12401938, arrivals 214/111. -/
theorem cell3_arrivals :
    iter 214 12401938 = 1 ∧ iter 111 111617441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12401938 ↔ P 111617441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12401938 ≠ iter k 111617441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1345: u = 19 + 1345*32 = 43059, B = 24802066, arrivals 139/177. -/
theorem cell4_arrivals :
    iter 139 24802066 = 1 ∧ iter 177 223218593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24802066 ↔ P 223218593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 24802066 = iter 176 223218593 := by
  decide +kernel
/-- Cell 5 at j = 1345: u = 3 + 1345*64 = 86083, B = 49583890, arrivals 113/140. -/
theorem cell5_arrivals :
    iter 113 49583890 = 1 ∧ iter 140 446255009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49583890 ↔ P 446255009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 49583890 ≠ iter k 446255009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1345: u = 99 + 1345*128 = 172259, B = 99221266, arrivals 141/217. -/
theorem cell6_arrivals :
    iter 141 99221266 = 1 ∧ iter 217 892991393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99221266 ↔ P 892991393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 216, value 2. -/
theorem cell6_meet : iter 216 99221266 = iter 216 892991393 := by
  decide +kernel
/-- Cell 7 at j = 1345: u = 35 + 1345*256 = 344355, B = 198348562, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 198348562 = 1 ∧ iter 80 1785137057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198348562 ↔ P 1785137057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 29785880. -/
theorem cell7_meet : iter 17 198348562 = iter 17 1785137057 := by
  decide +kernel
/-- Cell 8 at j = 1345: u = 419 + 1345*512 = 689059, B = 396898066, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 396898066 = 1 ∧ iter 143 3572082593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396898066 ↔ P 3572082593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 75433700. -/
theorem cell8_meet : iter 23 396898066 = iter 23 3572082593 := by
  decide +kernel
/-- Cell 9 at j = 1345: u = 675 + 1345*1024 = 1377955, B = 793702162, arrivals 147/193. -/
theorem cell9_arrivals :
    iter 147 793702162 = 1 ∧ iter 193 7143319457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793702162 ↔ P 7143319457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 793702162 = iter 192 7143319457 := by
  decide +kernel
/-- Cell 10 at j = 1345: u = 163 + 1345*2048 = 2754723, B = 1586720530, arrivals 118/118. -/
theorem cell10_arrivals :
    iter 118 1586720530 = 1 ∧ iter 118 14280484769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1586720530 ↔ P 14280484769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 39, value 3354554. -/
theorem cell10_meet : iter 39 1586720530 = iter 39 14280484769 := by
  decide +kernel
/-- Cell 11 at j = 1345: u = 1187 + 1345*4096 = 5510307, B = 3173936914, arrivals 138/146. -/
theorem cell11_arrivals :
    iter 138 3173936914 = 1 ∧ iter 146 28565432225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3173936914 ↔ P 28565432225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 145, value 2. -/
theorem cell11_meet : iter 145 3173936914 = iter 145 28565432225 := by
  decide +kernel
/-- Cell 12 at j = 1345: u = 7331 + 1345*8192 = 11025571, B = 6350728978, arrivals 74/185. -/
theorem cell12_arrivals :
    iter 74 6350728978 = 1 ∧ iter 185 57156560801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6350728978 ↔ P 57156560801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6350728978 ≠ iter k 57156560801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1345: u = 3235 + 1345*16384 = 22039715, B = 12694875922, arrivals 148/224. -/
theorem cell13_arrivals :
    iter 148 12694875922 = 1 ∧ iter 224 114253883297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12694875922 ↔ P 114253883297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 12694875922 = iter 223 114253883297 := by
  decide +kernel
/-- Cell 14 at j = 1345: u = 11427 + 1345*32768 = 44084387, B = 25392606994, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 25392606994 = 1 ∧ iter 187 228533462945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25392606994 ↔ P 228533462945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 7362758. -/
theorem cell14_meet : iter 91 25392606994 = iter 91 228533462945 := by
  decide +kernel
/-- Cell 16 at j = 1345: u = 27811 + 1345*131072 = 176319651, B = 101560119058, arrivals 124/124. -/
theorem cell16_arrivals :
    iter 124 101560119058 = 1 ∧ iter 124 914041071521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101560119058 ↔ P 914041071521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 17892704. -/
theorem cell16_meet : iter 41 101560119058 = iter 41 914041071521 := by
  decide +kernel
/-- Cell 17 at j = 1345: u = 224419 + 1345*262144 = 352808099, B = 203217465106, arrivals 125/125. -/
theorem cell17_arrivals :
    iter 125 203217465106 = 1 ∧ iter 125 1828957185953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203217465106 ↔ P 1828957185953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 110, value 38. -/
theorem cell17_meet : iter 110 203217465106 = iter 110 1828957185953 := by
  decide +kernel
/-- Cell 18 at j = 1345: u = 93347 + 1345*524288 = 705260707, B = 406230167314, arrivals 164/202. -/
theorem cell18_arrivals :
    iter 164 406230167314 = 1 ∧ iter 202 3656071505825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406230167314 ↔ P 3656071505825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 406230167314 = iter 201 3656071505825 := by
  decide +kernel
/-- Cell 28 at j = 1345: u = 409824419 + 1345*452984832 = 609674423459, B = 351172467912466, arrivals 318/158. -/
theorem cell28_arrivals :
    iter 318 351172467912466 = 1 ∧ iter 158 3160552211212193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351172467912466 ↔ P 3160552211212193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 317, value 2. -/
theorem cell28_meet : iter 317 351172467912466 = iter 317 3160552211212193 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1345: [1, 2, 3, 5, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3099538 ≠ iter k 27895841 ∧
    iter k 6201874 ≠ iter k 55816865 ∧
    iter k 12401938 ≠ iter k 111617441 ∧
    iter k 49583890 ≠ iter k 446255009 ∧
    iter k 6350728978 ≠ iter k 57156560801 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1345
