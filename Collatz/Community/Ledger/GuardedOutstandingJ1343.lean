set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1343.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1343, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1343 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1343.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1343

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










/-- Cell 0 at j = 1343: u = 0 + 1343*2 = 2686, B = 1547218, arrivals 127/70. -/
theorem cell0_arrivals :
    iter 127 1547218 = 1 ∧ iter 70 13924961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1547218 ↔ P 13924961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1547218 ≠ iter k 13924961 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1343: u = 1 + 1343*4 = 5373, B = 3094930, arrivals 90/147. -/
theorem cell1_arrivals :
    iter 90 3094930 = 1 ∧ iter 147 27854369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3094930 ↔ P 27854369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3094930 ≠ iter k 27854369 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1343: u = 7 + 1343*8 = 10751, B = 6192658, arrivals 91/167. -/
theorem cell2_arrivals :
    iter 91 6192658 = 1 ∧ iter 167 55733921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6192658 ↔ P 55733921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 6192658 = iter 166 55733921 := by
  decide +kernel
/-- Cell 3 at j = 1343: u = 11 + 1343*16 = 21499, B = 12383506, arrivals 130/111. -/
theorem cell3_arrivals :
    iter 130 12383506 = 1 ∧ iter 111 111451553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12383506 ↔ P 111451553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12383506 ≠ iter k 111451553 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1343: u = 19 + 1343*32 = 42995, B = 24765202, arrivals 131/112. -/
theorem cell4_arrivals :
    iter 131 24765202 = 1 ∧ iter 112 222886817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24765202 ↔ P 222886817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24765202 ≠ iter k 222886817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1343: u = 3 + 1343*64 = 85955, B = 49510162, arrivals 124/159. -/
theorem cell5_arrivals :
    iter 124 49510162 = 1 ∧ iter 159 445591457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49510162 ↔ P 445591457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 49510162 ≠ iter k 445591457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1343: u = 99 + 1343*128 = 172003, B = 99073810, arrivals 171/152. -/
theorem cell6_arrivals :
    iter 171 99073810 = 1 ∧ iter 152 891664289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99073810 ↔ P 891664289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 99073810 ≠ iter k 891664289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1343: u = 35 + 1343*256 = 343843, B = 198053650, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 198053650 = 1 ∧ iter 161 1782482849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198053650 ↔ P 1782482849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 44612390. -/
theorem cell7_meet : iter 18 198053650 = iter 18 1782482849 := by
  decide +kernel
/-- Cell 8 at j = 1343: u = 419 + 1343*512 = 688035, B = 396308242, arrivals 143/173. -/
theorem cell8_arrivals :
    iter 143 396308242 = 1 ∧ iter 173 3566774177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396308242 ↔ P 3566774177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 396308242 = iter 172 3566774177 := by
  decide +kernel
/-- Cell 9 at j = 1343: u = 675 + 1343*1024 = 1375907, B = 792522514, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 792522514 = 1 ∧ iter 117 7132702625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792522514 ↔ P 7132702625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 87, value 1682. -/
theorem cell9_meet : iter 87 792522514 = iter 87 7132702625 := by
  decide +kernel
/-- Cell 10 at j = 1343: u = 163 + 1343*2048 = 2750627, B = 1584361234, arrivals 118/164. -/
theorem cell10_arrivals :
    iter 118 1584361234 = 1 ∧ iter 164 14259251105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1584361234 ↔ P 14259251105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 1584361234 = iter 163 14259251105 := by
  decide +kernel
/-- Cell 11 at j = 1343: u = 1187 + 1343*4096 = 5502115, B = 3169218322, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 3169218322 = 1 ∧ iter 149 28522964897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3169218322 ↔ P 28522964897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 119, value 1820. -/
theorem cell11_meet : iter 119 3169218322 = iter 119 28522964897 := by
  decide +kernel
/-- Cell 12 at j = 1343: u = 7331 + 1343*8192 = 11009187, B = 6341291794, arrivals 196/215. -/
theorem cell12_arrivals :
    iter 196 6341291794 = 1 ∧ iter 215 57071626145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6341291794 ↔ P 57071626145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6341291794 ≠ iter k 57071626145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1343: u = 3235 + 1343*16384 = 22006947, B = 12676001554, arrivals 148/151. -/
theorem cell13_arrivals :
    iter 148 12676001554 = 1 ∧ iter 151 114084013985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12676001554 ↔ P 114084013985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12676001554 ≠ iter k 114084013985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1343: u = 11427 + 1343*32768 = 44018851, B = 25354858258, arrivals 160/225. -/
theorem cell14_arrivals :
    iter 160 25354858258 = 1 ∧ iter 225 228193724321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25354858258 ↔ P 228193724321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25354858258 ≠ iter k 228193724321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1343: u = 27811 + 1343*131072 = 176057507, B = 101409124114, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 101409124114 = 1 ∧ iter 162 912682117025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101409124114 ↔ P 912682117025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 93, value 125. -/
theorem cell16_meet : iter 93 101409124114 = iter 93 912682117025 := by
  decide +kernel
/-- Cell 17 at j = 1343: u = 224419 + 1343*262144 = 352283811, B = 202915475218, arrivals 125/209. -/
theorem cell17_arrivals :
    iter 125 202915475218 = 1 ∧ iter 209 1826239276961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202915475218 ↔ P 1826239276961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 202915475218 = iter 208 1826239276961 := by
  decide +kernel
/-- Cell 18 at j = 1343: u = 93347 + 1343*524288 = 704212131, B = 405626187538, arrivals 126/172. -/
theorem cell18_arrivals :
    iter 126 405626187538 = 1 ∧ iter 172 3650635687841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405626187538 ↔ P 3650635687841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 405626187538 = iter 171 3650635687841 := by
  decide +kernel
/-- Cell 28 at j = 1343: u = 409824419 + 1343*452984832 = 608768453795, B = 350650629386002, arrivals 207/242. -/
theorem cell28_arrivals :
    iter 207 350650629386002 = 1 ∧ iter 242 3155855664474017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350650629386002 ↔ P 3155855664474017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 350650629386002 ≠ iter k 3155855664474017 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1343: [0, 1, 3, 4, 5, 6, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1547218 ≠ iter k 13924961 ∧
    iter k 3094930 ≠ iter k 27854369 ∧
    iter k 12383506 ≠ iter k 111451553 ∧
    iter k 24765202 ≠ iter k 222886817 ∧
    iter k 49510162 ≠ iter k 445591457 ∧
    iter k 99073810 ≠ iter k 891664289 ∧
    iter k 6341291794 ≠ iter k 57071626145 ∧
    iter k 12676001554 ≠ iter k 114084013985 ∧
    iter k 25354858258 ≠ iter k 228193724321 ∧
    iter k 350650629386002 ≠ iter k 3155855664474017 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1343
