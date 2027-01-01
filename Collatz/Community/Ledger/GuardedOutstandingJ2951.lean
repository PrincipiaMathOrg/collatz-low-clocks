set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2951.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2951, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2951 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2951.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2951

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










/-- Cell 0 at j = 2951: u = 0 + 2951*2 = 5902, B = 3399634, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 3399634 = 1 ∧ iter 98 30596705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3399634 ↔ P 30596705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 574337. -/
theorem cell0_meet : iter 20 3399634 = iter 20 30596705 := by
  decide +kernel
/-- Cell 1 at j = 2951: u = 1 + 2951*4 = 11805, B = 6799762, arrivals 118/137. -/
theorem cell1_arrivals :
    iter 118 6799762 = 1 ∧ iter 137 61197857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6799762 ↔ P 61197857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6799762 ≠ iter k 61197857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2951: u = 7 + 2951*8 = 23615, B = 13602322, arrivals 127/89. -/
theorem cell2_arrivals :
    iter 127 13602322 = 1 ∧ iter 89 122420897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13602322 ↔ P 122420897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13602322 = iter 126 122420897 := by
  decide +kernel
/-- Cell 3 at j = 2951: u = 11 + 2951*16 = 47227, B = 27202834, arrivals 93/112. -/
theorem cell3_arrivals :
    iter 93 27202834 = 1 ∧ iter 112 244825505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27202834 ↔ P 244825505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27202834 ≠ iter k 244825505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2951: u = 19 + 2951*32 = 94451, B = 54403858, arrivals 129/167. -/
theorem cell4_arrivals :
    iter 129 54403858 = 1 ∧ iter 167 489634721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54403858 ↔ P 489634721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 54403858 = iter 166 489634721 := by
  decide +kernel
/-- Cell 5 at j = 2951: u = 3 + 2951*64 = 188867, B = 108787474, arrivals 187/95. -/
theorem cell5_arrivals :
    iter 187 108787474 = 1 ∧ iter 95 979087265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108787474 ↔ P 979087265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 108787474 = iter 186 979087265 := by
  decide +kernel
/-- Cell 6 at j = 2951: u = 99 + 2951*128 = 377827, B = 217628434, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 217628434 = 1 ∧ iter 104 1958655905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217628434 ↔ P 1958655905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 1473977. -/
theorem cell6_meet : iter 50 217628434 = iter 50 1958655905 := by
  decide +kernel
/-- Cell 7 at j = 2951: u = 35 + 2951*256 = 755491, B = 435162898, arrivals 170/143. -/
theorem cell7_arrivals :
    iter 170 435162898 = 1 ∧ iter 143 3916466081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435162898 ↔ P 3916466081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 435162898 ≠ iter k 3916466081 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2951: u = 419 + 2951*512 = 1511331, B = 870526738, arrivals 106/144. -/
theorem cell8_arrivals :
    iter 106 870526738 = 1 ∧ iter 144 7834740641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870526738 ↔ P 7834740641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 143, value 2. -/
theorem cell8_meet : iter 143 870526738 = iter 143 7834740641 := by
  decide +kernel
/-- Cell 9 at j = 2951: u = 675 + 2951*1024 = 3022499, B = 1740959506, arrivals 145/118. -/
theorem cell9_arrivals :
    iter 145 1740959506 = 1 ∧ iter 118 15668635553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1740959506 ↔ P 15668635553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1740959506 ≠ iter k 15668635553 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2951: u = 163 + 2951*2048 = 6043811, B = 3481235218, arrivals 173/135. -/
theorem cell10_arrivals :
    iter 173 3481235218 = 1 ∧ iter 135 31331116961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3481235218 ↔ P 31331116961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3481235218 = iter 172 31331116961 := by
  decide +kernel
/-- Cell 11 at j = 2951: u = 1187 + 2951*4096 = 12088483, B = 6962966290, arrivals 258/193. -/
theorem cell11_arrivals :
    iter 258 6962966290 = 1 ∧ iter 193 62666696609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6962966290 ↔ P 62666696609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6962966290 ≠ iter k 62666696609 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2951: u = 7331 + 2951*8192 = 24181923, B = 13928787730, arrivals 137/110. -/
theorem cell12_arrivals :
    iter 137 13928787730 = 1 ∧ iter 110 125359089569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13928787730 ↔ P 125359089569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13928787730 ≠ iter k 125359089569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2951: u = 3235 + 2951*16384 = 48352419, B = 27850993426, arrivals 241/222. -/
theorem cell13_arrivals :
    iter 241 27850993426 = 1 ∧ iter 222 250658940833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27850993426 ↔ P 250658940833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27850993426 ≠ iter k 250658940833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2951: u = 11427 + 2951*32768 = 96709795, B = 55704842002, arrivals 410/196. -/
theorem cell14_arrivals :
    iter 410 55704842002 = 1 ∧ iter 196 501343578017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55704842002 ↔ P 501343578017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 409, value 2. -/
theorem cell14_meet : iter 409 55704842002 = iter 409 501343578017 := by
  decide +kernel
/-- Cell 16 at j = 2951: u = 27811 + 2951*131072 = 386821283, B = 222809059090, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 222809059090 = 1 ∧ iter 160 2005281531809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222809059090 ↔ P 2005281531809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 496250030. -/
theorem cell16_meet : iter 31 222809059090 = iter 31 2005281531809 := by
  decide +kernel
/-- Cell 17 at j = 2951: u = 224419 + 2951*262144 = 773811363, B = 445715345170, arrivals 302/180. -/
theorem cell17_arrivals :
    iter 302 445715345170 = 1 ∧ iter 180 4011438106529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445715345170 ↔ P 4011438106529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 301, value 2. -/
theorem cell17_meet : iter 301 445715345170 = iter 301 4011438106529 := by
  decide +kernel
/-- Cell 18 at j = 2951: u = 93347 + 2951*524288 = 1547267235, B = 891225927442, arrivals 116/162. -/
theorem cell18_arrivals :
    iter 116 891225927442 = 1 ∧ iter 162 8021033346977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891225927442 ↔ P 8021033346977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 891225927442 = iter 161 8021033346977 := by
  decide +kernel
/-- Cell 28 at j = 2951: u = 409824419 + 2951*452984832 = 1337168063651, B = 770208804663058, arrivals 148/148. -/
theorem cell28_arrivals :
    iter 148 770208804663058 = 1 ∧ iter 148 6931879241967521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770208804663058 ↔ P 6931879241967521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 121, value 209. -/
theorem cell28_meet : iter 121 770208804663058 = iter 121 6931879241967521 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2951: [1, 3, 7, 9, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6799762 ≠ iter k 61197857 ∧
    iter k 27202834 ≠ iter k 244825505 ∧
    iter k 435162898 ≠ iter k 3916466081 ∧
    iter k 1740959506 ≠ iter k 15668635553 ∧
    iter k 6962966290 ≠ iter k 62666696609 ∧
    iter k 13928787730 ≠ iter k 125359089569 ∧
    iter k 27850993426 ≠ iter k 250658940833 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2951
