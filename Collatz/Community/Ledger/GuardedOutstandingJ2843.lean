set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2843.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2843, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2843 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2843.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2843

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










/-- Cell 0 at j = 2843: u = 0 + 2843*2 = 5686, B = 3275218, arrivals 98/112. -/
theorem cell0_arrivals :
    iter 98 3275218 = 1 ∧ iter 112 29476961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3275218 ↔ P 29476961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 3275218 = iter 111 29476961 := by
  decide +kernel
/-- Cell 1 at j = 2843: u = 1 + 2843*4 = 11373, B = 6550930, arrivals 53/91. -/
theorem cell1_arrivals :
    iter 53 6550930 = 1 ∧ iter 91 58958369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6550930 ↔ P 58958369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 6550930 = iter 90 58958369 := by
  decide +kernel
/-- Cell 2 at j = 2843: u = 7 + 2843*8 = 22751, B = 13104658, arrivals 138/100. -/
theorem cell2_arrivals :
    iter 138 13104658 = 1 ∧ iter 100 117941921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13104658 ↔ P 117941921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 13104658 = iter 137 117941921 := by
  decide +kernel
/-- Cell 3 at j = 2843: u = 11 + 2843*16 = 45499, B = 26207506, arrivals 93/112. -/
theorem cell3_arrivals :
    iter 93 26207506 = 1 ∧ iter 112 235867553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26207506 ↔ P 235867553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26207506 ≠ iter k 235867553 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2843: u = 19 + 2843*32 = 90995, B = 52413202, arrivals 94/116. -/
theorem cell4_arrivals :
    iter 94 52413202 = 1 ∧ iter 116 471718817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52413202 ↔ P 471718817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 52413202 = iter 115 471718817 := by
  decide +kernel
/-- Cell 5 at j = 2843: u = 3 + 2843*64 = 181955, B = 104806162, arrivals 206/84. -/
theorem cell5_arrivals :
    iter 206 104806162 = 1 ∧ iter 84 943255457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104806162 ↔ P 943255457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 205, value 2. -/
theorem cell5_meet : iter 205 104806162 = iter 205 943255457 := by
  decide +kernel
/-- Cell 6 at j = 2843: u = 99 + 2843*128 = 364003, B = 209665810, arrivals 153/142. -/
theorem cell6_arrivals :
    iter 153 209665810 = 1 ∧ iter 142 1886992289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209665810 ↔ P 1886992289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 209665810 ≠ iter k 1886992289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2843: u = 35 + 2843*256 = 727843, B = 419237650, arrivals 189/143. -/
theorem cell7_arrivals :
    iter 189 419237650 = 1 ∧ iter 143 3773138849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419237650 ↔ P 3773138849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 188, value 2. -/
theorem cell7_meet : iter 188 419237650 = iter 188 3773138849 := by
  decide +kernel
/-- Cell 8 at j = 2843: u = 419 + 2843*512 = 1456035, B = 838676242, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 838676242 = 1 ∧ iter 98 7548086177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838676242 ↔ P 7548086177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 61, value 224660. -/
theorem cell8_meet : iter 61 838676242 = iter 61 7548086177 := by
  decide +kernel
/-- Cell 9 at j = 2843: u = 675 + 2843*1024 = 2911907, B = 1677258514, arrivals 118/121. -/
theorem cell9_arrivals :
    iter 118 1677258514 = 1 ∧ iter 121 15095326625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1677258514 ↔ P 15095326625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1677258514 ≠ iter k 15095326625 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2843: u = 163 + 2843*2048 = 5822627, B = 3353833234, arrivals 100/146. -/
theorem cell10_arrivals :
    iter 100 3353833234 = 1 ∧ iter 146 30184499105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3353833234 ↔ P 30184499105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 3353833234 = iter 145 30184499105 := by
  decide +kernel
/-- Cell 11 at j = 2843: u = 1187 + 2843*4096 = 11646115, B = 6708162322, arrivals 250/185. -/
theorem cell11_arrivals :
    iter 250 6708162322 = 1 ∧ iter 185 60373460897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6708162322 ↔ P 60373460897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6708162322 ≠ iter k 60373460897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2843: u = 7331 + 2843*8192 = 23297187, B = 13419179794, arrivals 140/205. -/
theorem cell12_arrivals :
    iter 140 13419179794 = 1 ∧ iter 205 120772618145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13419179794 ↔ P 120772618145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13419179794 ≠ iter k 120772618145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2843: u = 3235 + 2843*16384 = 46582947, B = 26831777554, arrivals 130/195. -/
theorem cell13_arrivals :
    iter 130 26831777554 = 1 ∧ iter 195 241485997985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26831777554 ↔ P 241485997985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26831777554 ≠ iter k 241485997985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2843: u = 11427 + 2843*32768 = 93170851, B = 53666410258, arrivals 188/253. -/
theorem cell14_arrivals :
    iter 188 53666410258 = 1 ∧ iter 253 482997692321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53666410258 ↔ P 482997692321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53666410258 ≠ iter k 482997692321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2843: u = 27811 + 2843*131072 = 372665507, B = 214655332114, arrivals 190/190. -/
theorem cell16_arrivals :
    iter 190 214655332114 = 1 ∧ iter 190 1931897989025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214655332114 ↔ P 1931897989025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 424968617. -/
theorem cell16_meet : iter 28 214655332114 = iter 28 1931897989025 := by
  decide +kernel
/-- Cell 17 at j = 2843: u = 224419 + 2843*262144 = 745499811, B = 429407891218, arrivals 237/145. -/
theorem cell17_arrivals :
    iter 237 429407891218 = 1 ∧ iter 145 3864671020961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429407891218 ↔ P 3864671020961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 236, value 2. -/
theorem cell17_meet : iter 236 429407891218 = iter 236 3864671020961 := by
  decide +kernel
/-- Cell 18 at j = 2843: u = 93347 + 2843*524288 = 1490644131, B = 858611019538, arrivals 219/238. -/
theorem cell18_arrivals :
    iter 219 858611019538 = 1 ∧ iter 238 7727499175841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858611019538 ↔ P 7727499175841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 858611019538 ≠ iter k 7727499175841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2843: u = 409824419 + 2843*452984832 = 1288245701795, B = 742029524234002, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 742029524234002 = 1 ∧ iter 243 6678265718106017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 742029524234002 ↔ P 6678265718106017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 132513183407. -/
theorem cell28_meet : iter 60 742029524234002 = iter 60 6678265718106017 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2843: [3, 6, 9, 11, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26207506 ≠ iter k 235867553 ∧
    iter k 209665810 ≠ iter k 1886992289 ∧
    iter k 1677258514 ≠ iter k 15095326625 ∧
    iter k 6708162322 ≠ iter k 60373460897 ∧
    iter k 13419179794 ≠ iter k 120772618145 ∧
    iter k 26831777554 ≠ iter k 241485997985 ∧
    iter k 53666410258 ≠ iter k 482997692321 ∧
    iter k 858611019538 ≠ iter k 7727499175841 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2843
