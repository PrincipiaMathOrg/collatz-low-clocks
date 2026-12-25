set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 682.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 682, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 682 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 682.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ682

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










/-- Cell 0 at j = 682: u = 0 + 682*2 = 1364, B = 785746, arrivals 115/191. -/
theorem cell0_arrivals :
    iter 115 785746 = 1 ∧ iter 191 7071713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 785746 ↔ P 7071713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 190, value 2. -/
theorem cell0_meet : iter 190 785746 = iter 190 7071713 := by
  decide +kernel
/-- Cell 1 at j = 682: u = 1 + 682*4 = 2729, B = 1571986, arrivals 54/116. -/
theorem cell1_arrivals :
    iter 54 1571986 = 1 ∧ iter 116 14147873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1571986 ↔ P 14147873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 1571986 = iter 115 14147873 := by
  decide +kernel
/-- Cell 2 at j = 682: u = 7 + 682*8 = 5463, B = 3146770, arrivals 155/55. -/
theorem cell2_arrivals :
    iter 155 3146770 = 1 ∧ iter 55 28320929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3146770 ↔ P 28320929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 3146770 = iter 154 28320929 := by
  decide +kernel
/-- Cell 3 at j = 682: u = 11 + 682*16 = 10923, B = 6291730, arrivals 148/110. -/
theorem cell3_arrivals :
    iter 148 6291730 = 1 ∧ iter 110 56625569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6291730 ↔ P 56625569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 147, value 2. -/
theorem cell3_meet : iter 147 6291730 = iter 147 56625569 := by
  decide +kernel
/-- Cell 4 at j = 682: u = 19 + 682*32 = 21843, B = 12581650, arrivals 111/171. -/
theorem cell4_arrivals :
    iter 111 12581650 = 1 ∧ iter 171 113234849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12581650 ↔ P 113234849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 170, value 2. -/
theorem cell4_meet : iter 170 12581650 = iter 170 113234849 := by
  decide +kernel
/-- Cell 5 at j = 682: u = 3 + 682*64 = 43651, B = 25143058, arrivals 196/177. -/
theorem cell5_arrivals :
    iter 196 25143058 = 1 ∧ iter 177 226287521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25143058 ↔ P 226287521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 25143058 ≠ iter k 226287521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 682: u = 99 + 682*128 = 87395, B = 50339602, arrivals 113/75. -/
theorem cell6_arrivals :
    iter 113 50339602 = 1 ∧ iter 75 453056417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50339602 ↔ P 453056417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 112, value 2. -/
theorem cell6_meet : iter 112 50339602 = iter 112 453056417 := by
  decide +kernel
/-- Cell 7 at j = 682: u = 35 + 682*256 = 174627, B = 100585234, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 100585234 = 1 ∧ iter 160 905267105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100585234 ↔ P 905267105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 59, value 107777. -/
theorem cell7_meet : iter 59 100585234 = iter 59 905267105 := by
  decide +kernel
/-- Cell 8 at j = 682: u = 419 + 682*512 = 349603, B = 201371410, arrivals 199/199. -/
theorem cell8_arrivals :
    iter 199 201371410 = 1 ∧ iter 199 1812342689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201371410 ↔ P 1812342689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 51029696. -/
theorem cell8_meet : iter 21 201371410 = iter 21 1812342689 := by
  decide +kernel
/-- Cell 9 at j = 682: u = 675 + 682*1024 = 699043, B = 402648850, arrivals 124/181. -/
theorem cell9_arrivals :
    iter 124 402648850 = 1 ∧ iter 181 3623839649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402648850 ↔ P 3623839649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 402648850 ≠ iter k 3623839649 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 682: u = 163 + 682*2048 = 1396899, B = 804613906, arrivals 128/125. -/
theorem cell10_arrivals :
    iter 128 804613906 = 1 ∧ iter 125 7241525153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804613906 ↔ P 7241525153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 804613906 ≠ iter k 7241525153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 682: u = 1187 + 682*4096 = 2794659, B = 1609723666, arrivals 118/183. -/
theorem cell11_arrivals :
    iter 118 1609723666 = 1 ∧ iter 183 14487512993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1609723666 ↔ P 14487512993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1609723666 ≠ iter k 14487512993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 682: u = 7331 + 682*8192 = 5594275, B = 3222302482, arrivals 157/179. -/
theorem cell12_arrivals :
    iter 157 3222302482 = 1 ∧ iter 179 29000722337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3222302482 ↔ P 29000722337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 178, value 2. -/
theorem cell12_meet : iter 178 3222302482 = iter 178 29000722337 := by
  decide +kernel
/-- Cell 13 at j = 682: u = 3235 + 682*16384 = 11177123, B = 6438022930, arrivals 101/204. -/
theorem cell13_arrivals :
    iter 101 6438022930 = 1 ∧ iter 204 57942206369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6438022930 ↔ P 57942206369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6438022930 ≠ iter k 57942206369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 682: u = 11427 + 682*32768 = 22359203, B = 12878901010, arrivals 148/167. -/
theorem cell14_arrivals :
    iter 148 12878901010 = 1 ∧ iter 167 115910109089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12878901010 ↔ P 115910109089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12878901010 ≠ iter k 115910109089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 682: u = 27811 + 682*131072 = 89418915, B = 51505295122, arrivals 104/104. -/
theorem cell16_arrivals :
    iter 104 51505295122 = 1 ∧ iter 104 463547656097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51505295122 ↔ P 463547656097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 28678709. -/
theorem cell16_meet : iter 33 51505295122 = iter 33 463547656097 := by
  decide +kernel
/-- Cell 17 at j = 682: u = 224419 + 682*262144 = 179006627, B = 103107817234, arrivals 208/135. -/
theorem cell17_arrivals :
    iter 208 103107817234 = 1 ∧ iter 135 927970355105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103107817234 ↔ P 927970355105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 103107817234 ≠ iter k 927970355105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 682: u = 93347 + 682*524288 = 357657763, B = 206010871570, arrivals 209/209. -/
theorem cell18_arrivals :
    iter 209 206010871570 = 1 ∧ iter 209 1854097844129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206010871570 ↔ P 1854097844129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 72589349. -/
theorem cell18_meet : iter 40 206010871570 = iter 40 1854097844129 := by
  decide +kernel
/-- Cell 28 at j = 682: u = 409824419 + 682*452984832 = 309345479843, B = 178182996389650, arrivals 252/260. -/
theorem cell28_arrivals :
    iter 252 178182996389650 = 1 ∧ iter 260 1603646967506849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178182996389650 ↔ P 1603646967506849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 259, value 2. -/
theorem cell28_meet : iter 259 178182996389650 = iter 259 1603646967506849 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 682: [5, 9, 10, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 25143058 ≠ iter k 226287521 ∧
    iter k 402648850 ≠ iter k 3623839649 ∧
    iter k 804613906 ≠ iter k 7241525153 ∧
    iter k 1609723666 ≠ iter k 14487512993 ∧
    iter k 6438022930 ≠ iter k 57942206369 ∧
    iter k 12878901010 ≠ iter k 115910109089 ∧
    iter k 103107817234 ≠ iter k 927970355105 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ682
