set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1153.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1153, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1153 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1153.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1153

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










/-- Cell 0 at j = 1153: u = 0 + 1153*2 = 2306, B = 1328338, arrivals 187/187. -/
theorem cell0_arrivals :
    iter 187 1328338 = 1 ∧ iter 187 11955041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1328338 ↔ P 11955041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 47, value 71975. -/
theorem cell0_meet : iter 47 1328338 = iter 47 11955041 := by
  decide +kernel
/-- Cell 1 at j = 1153: u = 1 + 1153*4 = 4613, B = 2657170, arrivals 142/96. -/
theorem cell1_arrivals :
    iter 142 2657170 = 1 ∧ iter 96 23914529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2657170 ↔ P 23914529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 2657170 = iter 141 23914529 := by
  decide +kernel
/-- Cell 2 at j = 1153: u = 7 + 1153*8 = 9231, B = 5317138, arrivals 151/165. -/
theorem cell2_arrivals :
    iter 151 5317138 = 1 ∧ iter 165 47854241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5317138 ↔ P 47854241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 5317138 = iter 164 47854241 := by
  decide +kernel
/-- Cell 3 at j = 1153: u = 11 + 1153*16 = 18459, B = 10632466, arrivals 106/87. -/
theorem cell3_arrivals :
    iter 106 10632466 = 1 ∧ iter 87 95692193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10632466 ↔ P 95692193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10632466 ≠ iter k 95692193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1153: u = 19 + 1153*32 = 36915, B = 21263122, arrivals 191/145. -/
theorem cell4_arrivals :
    iter 191 21263122 = 1 ∧ iter 145 191368097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21263122 ↔ P 191368097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 21263122 = iter 190 191368097 := by
  decide +kernel
/-- Cell 5 at j = 1153: u = 3 + 1153*64 = 73795, B = 42506002, arrivals 192/192. -/
theorem cell5_arrivals :
    iter 192 42506002 = 1 ∧ iter 192 382554017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42506002 ↔ P 382554017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 958547. -/
theorem cell5_meet : iter 34 42506002 = iter 34 382554017 := by
  decide +kernel
/-- Cell 6 at j = 1153: u = 99 + 1153*128 = 147683, B = 85065490, arrivals 147/169. -/
theorem cell6_arrivals :
    iter 147 85065490 = 1 ∧ iter 169 765589409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85065490 ↔ P 765589409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 85065490 = iter 168 765589409 := by
  decide +kernel
/-- Cell 7 at j = 1153: u = 35 + 1153*256 = 295203, B = 170037010, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 170037010 = 1 ∧ iter 91 1530333089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170037010 ↔ P 1530333089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 25534352. -/
theorem cell7_meet : iter 17 170037010 = iter 17 1530333089 := by
  decide +kernel
/-- Cell 8 at j = 1153: u = 419 + 1153*512 = 590755, B = 340274962, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 340274962 = 1 ∧ iter 111 3062474657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340274962 ↔ P 3062474657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 327402101. -/
theorem cell8_meet : iter 27 340274962 = iter 27 3062474657 := by
  decide +kernel
/-- Cell 9 at j = 1153: u = 675 + 1153*1024 = 1181347, B = 680455954, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 680455954 = 1 ∧ iter 172 6124103585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680455954 ↔ P 6124103585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 13639871. -/
theorem cell9_meet : iter 31 680455954 = iter 31 6124103585 := by
  decide +kernel
/-- Cell 10 at j = 1153: u = 163 + 1153*2048 = 2361507, B = 1360228114, arrivals 197/178. -/
theorem cell10_arrivals :
    iter 197 1360228114 = 1 ∧ iter 178 12242053025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1360228114 ↔ P 12242053025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1360228114 ≠ iter k 12242053025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1153: u = 1187 + 1153*4096 = 4723875, B = 2720952082, arrivals 122/209. -/
theorem cell11_arrivals :
    iter 122 2720952082 = 1 ∧ iter 209 24488568737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2720952082 ↔ P 24488568737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2720952082 ≠ iter k 24488568737 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1153: u = 7331 + 1153*8192 = 9452707, B = 5444759314, arrivals 107/175. -/
theorem cell12_arrivals :
    iter 107 5444759314 = 1 ∧ iter 175 49002833825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5444759314 ↔ P 49002833825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 5444759314 = iter 174 49002833825 := by
  decide +kernel
/-- Cell 13 at j = 1153: u = 3235 + 1153*16384 = 18893987, B = 10882936594, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 10882936594 = 1 ∧ iter 124 97946429345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10882936594 ↔ P 97946429345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 27362. -/
theorem cell13_meet : iter 82 10882936594 = iter 82 97946429345 := by
  decide +kernel
/-- Cell 14 at j = 1153: u = 11427 + 1153*32768 = 37792931, B = 21768728338, arrivals 125/125. -/
theorem cell14_arrivals :
    iter 125 21768728338 = 1 ∧ iter 125 195918555041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21768728338 ↔ P 195918555041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 102, value 344. -/
theorem cell14_meet : iter 102 21768728338 = iter 102 195918555041 := by
  decide +kernel
/-- Cell 16 at j = 1153: u = 27811 + 1153*131072 = 151153827, B = 87064604434, arrivals 165/127. -/
theorem cell16_arrivals :
    iter 165 87064604434 = 1 ∧ iter 127 783581439905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87064604434 ↔ P 783581439905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 87064604434 = iter 164 783581439905 := by
  decide +kernel
/-- Cell 17 at j = 1153: u = 224419 + 1153*262144 = 302476451, B = 174226435858, arrivals 185/120. -/
theorem cell17_arrivals :
    iter 185 174226435858 = 1 ∧ iter 120 1568037922721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174226435858 ↔ P 1568037922721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 174226435858 ≠ iter k 1568037922721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1153: u = 93347 + 1153*524288 = 604597411, B = 348248108818, arrivals 186/186. -/
theorem cell18_arrivals :
    iter 186 348248108818 = 1 ∧ iter 186 3134232979361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348248108818 ↔ P 3134232979361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 43678640. -/
theorem cell18_meet : iter 51 348248108818 = iter 51 3134232979361 := by
  decide +kernel
/-- Cell 28 at j = 1153: u = 409824419 + 1153*452984832 = 522701335715, B = 301075969371922, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 301075969371922 = 1 ∧ iter 202 2709683724347297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301075969371922 ↔ P 2709683724347297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 59069945. -/
theorem cell28_meet : iter 73 301075969371922 = iter 73 2709683724347297 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1153: [3, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10632466 ≠ iter k 95692193 ∧
    iter k 1360228114 ≠ iter k 12242053025 ∧
    iter k 2720952082 ≠ iter k 24488568737 ∧
    iter k 174226435858 ≠ iter k 1568037922721 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1153
