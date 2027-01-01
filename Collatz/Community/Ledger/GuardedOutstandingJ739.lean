set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 739.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 739, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 739 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 739.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ739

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










/-- Cell 0 at j = 739: u = 0 + 739*2 = 1478, B = 851410, arrivals 77/142. -/
theorem cell0_arrivals :
    iter 77 851410 = 1 ∧ iter 142 7662689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851410 ↔ P 7662689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 851410 ≠ iter k 7662689 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 739: u = 1 + 739*4 = 2957, B = 1703314, arrivals 78/78. -/
theorem cell1_arrivals :
    iter 78 1703314 = 1 ∧ iter 78 15329825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1703314 ↔ P 15329825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 63947. -/
theorem cell1_meet : iter 19 1703314 = iter 19 15329825 := by
  decide +kernel
/-- Cell 2 at j = 739: u = 7 + 739*8 = 5919, B = 3409426, arrivals 117/144. -/
theorem cell2_arrivals :
    iter 117 3409426 = 1 ∧ iter 144 30684833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3409426 ↔ P 30684833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3409426 ≠ iter k 30684833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 739: u = 11 + 739*16 = 11835, B = 6817042, arrivals 91/164. -/
theorem cell3_arrivals :
    iter 91 6817042 = 1 ∧ iter 164 61353377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6817042 ↔ P 61353377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6817042 ≠ iter k 61353377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 739: u = 19 + 739*32 = 23667, B = 13632274, arrivals 89/89. -/
theorem cell4_arrivals :
    iter 89 13632274 = 1 ∧ iter 89 122690465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13632274 ↔ P 122690465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 69248. -/
theorem cell4_meet : iter 52 13632274 = iter 52 122690465 := by
  decide +kernel
/-- Cell 5 at j = 739: u = 3 + 739*64 = 47299, B = 27244306, arrivals 128/166. -/
theorem cell5_arrivals :
    iter 128 27244306 = 1 ∧ iter 166 245198753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27244306 ↔ P 245198753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 27244306 = iter 165 245198753 := by
  decide +kernel
/-- Cell 6 at j = 739: u = 99 + 739*128 = 94691, B = 54542098, arrivals 186/186. -/
theorem cell6_arrivals :
    iter 186 54542098 = 1 ∧ iter 186 490878881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54542098 ↔ P 490878881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 1844957. -/
theorem cell6_meet : iter 35 54542098 = iter 35 490878881 := by
  decide +kernel
/-- Cell 7 at j = 739: u = 35 + 739*256 = 189219, B = 108990226, arrivals 225/225. -/
theorem cell7_arrivals :
    iter 225 108990226 = 1 ∧ iter 225 980912033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108990226 ↔ P 980912033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 5178620. -/
theorem cell7_meet : iter 25 108990226 = iter 25 980912033 := by
  decide +kernel
/-- Cell 8 at j = 739: u = 419 + 739*512 = 378787, B = 218181394, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 218181394 = 1 ∧ iter 169 1963632545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218181394 ↔ P 1963632545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 103, value 47. -/
theorem cell8_meet : iter 103 218181394 = iter 103 1963632545 := by
  decide +kernel
/-- Cell 9 at j = 739: u = 675 + 739*1024 = 757411, B = 436268818, arrivals 97/216. -/
theorem cell9_arrivals :
    iter 97 436268818 = 1 ∧ iter 216 3926419361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436268818 ↔ P 3926419361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 436268818 ≠ iter k 3926419361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 739: u = 163 + 739*2048 = 1513635, B = 871853842, arrivals 95/209. -/
theorem cell10_arrivals :
    iter 95 871853842 = 1 ∧ iter 209 7846684577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871853842 ↔ P 7846684577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 208, value 2. -/
theorem cell10_meet : iter 208 871853842 = iter 208 7846684577 := by
  decide +kernel
/-- Cell 11 at j = 739: u = 1187 + 739*4096 = 3028131, B = 1744203538, arrivals 148/153. -/
theorem cell11_arrivals :
    iter 148 1744203538 = 1 ∧ iter 153 15697831841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1744203538 ↔ P 15697831841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1744203538 ≠ iter k 15697831841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 739: u = 7331 + 739*8192 = 6061219, B = 3491262226, arrivals 173/219. -/
theorem cell12_arrivals :
    iter 173 3491262226 = 1 ∧ iter 219 31421360033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3491262226 ↔ P 31421360033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 218, value 2. -/
theorem cell12_meet : iter 218 3491262226 = iter 218 31421360033 := by
  decide +kernel
/-- Cell 13 at j = 739: u = 3235 + 739*16384 = 12111011, B = 6975942418, arrivals 150/150. -/
theorem cell13_arrivals :
    iter 150 6975942418 = 1 ∧ iter 150 62783481761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6975942418 ↔ P 62783481761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 66, value 42570584. -/
theorem cell13_meet : iter 66 6975942418 = iter 66 62783481761 := by
  decide +kernel
/-- Cell 14 at j = 739: u = 11427 + 739*32768 = 24226979, B = 13954739986, arrivals 137/151. -/
theorem cell14_arrivals :
    iter 137 13954739986 = 1 ∧ iter 151 125592659873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13954739986 ↔ P 125592659873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 13954739986 = iter 150 125592659873 := by
  decide +kernel
/-- Cell 16 at j = 739: u = 27811 + 739*131072 = 96890019, B = 55808651026, arrivals 177/177. -/
theorem cell16_arrivals :
    iter 177 55808651026 = 1 ∧ iter 177 502277859233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55808651026 ↔ P 502277859233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 165732608. -/
theorem cell16_meet : iter 29 55808651026 = iter 29 502277859233 := by
  decide +kernel
/-- Cell 17 at j = 739: u = 224419 + 739*262144 = 193948835, B = 111714529042, arrivals 102/132. -/
theorem cell17_arrivals :
    iter 102 111714529042 = 1 ∧ iter 132 1005430761377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111714529042 ↔ P 1005430761377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 131, value 2. -/
theorem cell17_meet : iter 131 111714529042 = iter 131 1005430761377 := by
  decide +kernel
/-- Cell 18 at j = 739: u = 93347 + 739*524288 = 387542179, B = 223224295186, arrivals 179/106. -/
theorem cell18_arrivals :
    iter 179 223224295186 = 1 ∧ iter 106 2009018656673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223224295186 ↔ P 2009018656673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 223224295186 ≠ iter k 2009018656673 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 739: u = 409824419 + 739*452984832 = 335165615267, B = 193055394393874, arrivals 203/241. -/
theorem cell28_arrivals :
    iter 203 193055394393874 = 1 ∧ iter 241 1737498549544865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193055394393874 ↔ P 1737498549544865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 240, value 2. -/
theorem cell28_meet : iter 240 193055394393874 = iter 240 1737498549544865 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 739: [0, 2, 3, 9, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 851410 ≠ iter k 7662689 ∧
    iter k 3409426 ≠ iter k 30684833 ∧
    iter k 6817042 ≠ iter k 61353377 ∧
    iter k 436268818 ≠ iter k 3926419361 ∧
    iter k 1744203538 ≠ iter k 15697831841 ∧
    iter k 223224295186 ≠ iter k 2009018656673 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ739
